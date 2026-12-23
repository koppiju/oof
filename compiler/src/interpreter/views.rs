//! Held views and their conflicts with accesses, in the encoding of the C runtime (`oofrt.c`,
//! `oofrt_access_conflict`): the low half of a root's view state counts the views of `lock` blocks and match arms
//! (or holds [`EXCLUSIVE`]), the high half the views of running tasks or, on shared-mutable storage, its lock.

/// One exclusive lock view (`OOFRT_EXCLUSIVE`).
pub(crate) const EXCLUSIVE: i32 = -1;
/// Shared-mutable storage (`OOFRT_SMU`): its lock is in the high half.
pub(crate) const SMU: i32 = 1 << 30;
/// The lock is held for writing by the thread in the count bits (`OOFRT_SMU_WRITER`).
pub(crate) const SMU_WRITER: i32 = 1 << 29;
/// The readers hold the lock as frames of inner locks (`OOFRT_SMU_FRAME`).
pub(crate) const SMU_FRAME: i32 = 1 << 27;
/// The readers, or the writing thread (`OOFRT_SMU_COUNT`).
pub(crate) const SMU_COUNT: i32 = SMU_FRAME - 1;

/// The lock views of a view state.
pub(crate) fn lock_views(views: i64) -> i32 {
    views as u64 as u32 as i32
}

/// The views of tasks (or the lock of shared-mutable storage) of a view state.
pub(crate) fn thread_views(views: i64) -> i32 {
    ((views as u64) >> 32) as u32 as i32
}

/// The view state of the two halves.
pub(crate) fn views(lock: i32, thread: i32) -> i64 {
    ((u64::from(thread as u32) << 32) | u64::from(lock as u32)) as i64
}

/// Why an access (a write if `write`) by the thread `thread` conflicts with the view state `views`, if it does.
/// `inner_writes`: the thread holds inner write locks under a frame lock.
pub(crate) fn access_conflict(views: i64, write: bool, thread: u32, inner_writes: bool) -> Option<&'static str> {
    let (lock, task) = (lock_views(views), thread_views(views));
    if lock != 0 && (write || lock == EXCLUSIVE) {
        return Some("access conflicts with a held view");
    }
    if task >= SMU {
        if task & SMU_WRITER != 0 {
            if (task & SMU_COUNT) as u32 != thread {
                return Some("access to `sync` storage locked by another thread");
            }
        } else if task & SMU_COUNT == 0 {
            return Some("access to `sync` storage outside of a `lock` block");
        } else if write && !(task & SMU_FRAME != 0 && inner_writes) {
            return Some("write to `sync` storage that is only locked for reading");
        }
    } else if task < 0 {
        if task.unsigned_abs() != thread {
            return Some("access conflicts with the exclusive view of a running task");
        }
    } else if task > 0 && write {
        return Some("write conflicts with the shared view of a running task");
    }
    None
}

/// The view state after a lock view (`exclusive` or shared) is entered, or why it conflicts
/// (`oofrt_add_lock_view`).
pub(crate) fn add_lock_view(old: i64, exclusive: bool, thread: u32) -> Result<i64, &'static str> {
    let (lock, task) = (lock_views(old), thread_views(old));
    if let Some(why) = access_conflict(views(0, task), exclusive, thread, false) {
        return Err(why);
    }
    if exclusive {
        if lock != 0 {
            return Err("exclusive view conflicts with a held view");
        }
        Ok(views(EXCLUSIVE, task))
    } else if lock == EXCLUSIVE {
        Err("shared view conflicts with a held exclusive view")
    } else {
        Ok(views(lock + 1, task))
    }
}

/// The view state after a lock view is left (`oofrt_remove_lock_view`).
pub(crate) fn remove_lock_view(old: i64, exclusive: bool) -> i64 {
    let lock = if exclusive { 0 } else { lock_views(old) - 1 };
    views(lock, thread_views(old))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_views_allow_reads_and_exclusive_ones_nothing() {
        let shared = add_lock_view(0, false, 1).unwrap();
        assert_eq!(access_conflict(shared, false, 1, false), None);
        assert_eq!(access_conflict(shared, true, 1, false), Some("access conflicts with a held view"));
        assert_eq!(add_lock_view(shared, true, 1), Err("exclusive view conflicts with a held view"));
        assert_eq!(remove_lock_view(shared, false), 0);
        let exclusive = add_lock_view(0, true, 1).unwrap();
        assert_eq!(access_conflict(exclusive, false, 1, false), Some("access conflicts with a held view"));
        assert_eq!(add_lock_view(exclusive, false, 1), Err("shared view conflicts with a held exclusive view"));
        assert_eq!(remove_lock_view(exclusive, true), 0);
    }

    #[test]
    fn unlocked_sync_storage_cannot_be_accessed() {
        let unlocked = views(0, SMU);
        assert_eq!(access_conflict(unlocked, false, 1, false), Some("access to `sync` storage outside of a `lock` block"));
    }
}
