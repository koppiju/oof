//! Held views and their conflicts with accesses, in the encoding of the C runtime (`oofrt.c`,
//! `oofrt_access_conflict`): the low half of a root's view state counts the views of `lock` blocks and match arms
//! (or holds [`EXCLUSIVE`]), the high half the views of running tasks or, on shared-mutable storage, its lock.

use crate::datastructures::ir::mir::LockMode;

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
///
/// Shared-mutable storage that is not locked is no conflict: the type checker rejects accesses outside of `lock` blocks,
/// so the compiler has removed the lock because no other task uses the storage.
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
        } else if task & SMU_COUNT != 0 && write && !(task & SMU_FRAME != 0 && inner_writes) {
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

/// The view state after a task takes a view (`exclusive` or shared) as the thread `thread`, or why it conflicts
/// (`oofrt_add_thread_view`).
pub(crate) fn add_thread_view(old: i64, exclusive: bool, thread: u32) -> Result<i64, &'static str> {
    let (lock, task) = (lock_views(old), thread_views(old));
    if task >= SMU {
        return Err("a task cannot hold a view on `sync` storage");
    }
    if lock != 0 && (exclusive || lock == EXCLUSIVE) {
        return Err("the task's view conflicts with a held view");
    }
    if exclusive {
        if task != 0 {
            return Err("the task's exclusive view conflicts with the view of another task");
        }
        Ok(views(lock, -(thread as i32)))
    } else if task < 0 {
        Err("the task's shared view conflicts with the exclusive view of another task")
    } else {
        Ok(views(lock, task + 1))
    }
}

/// The view state after a task's view ends (`oofrt_remove_thread_view`).
pub(crate) fn remove_thread_view(old: i64, exclusive: bool) -> i64 {
    let task = if exclusive { 0 } else { thread_views(old) - 1 };
    views(lock_views(old), task)
}

/// Whether the lock of shared-mutable storage in the state `held` (its thread half) can be taken in the mode `mode`
/// (`oofrt_lock_free_for`): readers share it with readers, frames with frames, a writer is alone.
pub(crate) fn lock_free_for(held: i32, mode: LockMode) -> bool {
    let count = held & SMU_COUNT;
    if held & SMU_WRITER != 0 {
        return false;
    }
    match mode {
        LockMode::Write => count == 0,
        LockMode::Frame => count == 0 || (held & SMU_FRAME != 0 && count < SMU_COUNT),
        LockMode::Read => held & SMU_FRAME == 0 && count < SMU_COUNT,
    }
}

/// The thread half of a lock after the thread `thread` took it in the mode `mode` (`oofrt_lock_taken`).
pub(crate) fn lock_taken(held: i32, mode: LockMode, thread: u32) -> i32 {
    match mode {
        LockMode::Write => SMU | SMU_WRITER | thread as i32,
        LockMode::Frame => (held + 1) | SMU_FRAME,
        LockMode::Read => held + 1,
    }
}

/// The thread half of a lock after a holder in the mode `mode` left it (`oofrt_lock_left`).
pub(crate) fn lock_left(held: i32, mode: LockMode) -> i32 {
    if mode == LockMode::Write || held & SMU_COUNT == 1 { SMU } else { held - 1 }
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
    fn readers_share_a_lock_and_a_writer_is_alone() {
        let unlocked = SMU;
        let read = lock_taken(unlocked, LockMode::Read, 2);
        assert!(lock_free_for(read, LockMode::Read));
        assert!(!lock_free_for(read, LockMode::Write));
        assert_eq!(lock_left(read, LockMode::Read), unlocked);
        let written = lock_taken(unlocked, LockMode::Write, 2);
        assert!(!lock_free_for(written, LockMode::Read));
        assert_eq!(access_conflict(views(0, written), true, 2, false), None);
        assert_eq!(access_conflict(views(0, written), false, 3, false), Some("access to `sync` storage locked by another thread"));
    }

    #[test]
    fn a_task_view_excludes_other_writers() {
        let shared = add_thread_view(0, false, 2).unwrap();
        assert_eq!(access_conflict(shared, true, 1, false), Some("write conflicts with the shared view of a running task"));
        assert_eq!(add_thread_view(shared, true, 3), Err("the task's exclusive view conflicts with the view of another task"));
        assert_eq!(remove_thread_view(shared, false), 0);
    }

    #[test]
    fn sync_storage_whose_lock_was_removed_is_accessed_freely() {
        let unlocked = views(0, SMU);
        assert_eq!(access_conflict(unlocked, false, 1, false), None);
        assert_eq!(access_conflict(unlocked, true, 1, false), None);
        let matched = add_lock_view(unlocked, true, 1).unwrap();
        assert_eq!(access_conflict(matched, false, 1, false), Some("access conflicts with a held view"));
        assert_eq!(remove_lock_view(matched, true), unlocked);
    }
}
