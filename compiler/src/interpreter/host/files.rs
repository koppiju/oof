//! The file system an interpreted program sees: in memory, starting with the directories `/`, `/tmp` and the
//! current directory `/work`, all empty. A run never touches the host's files, and every run starts the same, so
//! programs that write and read files behave deterministically (in the playground too).
//!
//! The operations follow the helpers of the SAL port `posix` (`sal_posix.c`): POSIX semantics, and the error codes
//! of `oofrt.h` (`OOFSAL_E*`) for what fails.

use std::collections::BTreeMap;

use crate::utils::fx_hash::FxHashMap;

/// The error codes of the SAL helpers (`OOFSAL_E*`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Code {
    NotFound = 2,
    Exists = 4,
    IsDir = 5,
    NotDir = 6,
    Invalid = 9,
    NotEmpty = 11,
}

/// The result of an operation: its value or the code of its failure.
pub(crate) type FsResult<T> = Result<T, Code>;

/// The kinds of a file system entry (`OOFSAL_KIND_*`).
pub(crate) const KIND_FILE: u8 = 1;
pub(crate) const KIND_DIR: u8 = 2;

/// The flags of `oofsal_open`.
const READ: u32 = 1;
const WRITE: u32 = 2;
const CREATE: u32 = 4;
const TRUNCATE: u32 = 8;
const APPEND: u32 = 16;
const NEW: u32 = 32;

/// The numbers of the user and the group that own every file, and their name. No other number has a name.
pub(crate) const USER_ID: u32 = 1000;
pub(crate) const GROUP_ID: u32 = 1000;
pub(crate) const ACCOUNT_NAME: &str = "oof";

/// The current directory of every run.
const WORK_DIR: &str = "/work";

/// The directories that list the open descriptors (Linux, and BSD and macOS).
const OPEN_FDS: [&str; 2] = ["/proc/self/fd", "/dev/fd"];

/// A file or directory.
#[derive(Debug, Clone)]
enum Node {
    File { bytes: Vec<u8>, mode: u32, mtime: i64 },
    Dir { mode: u32, mtime: i64 },
}

/// An open file: the file (by path), the position and what it is open for.
#[derive(Debug, Clone)]
struct OpenFile {
    path: String,
    pos: u64,
    read: bool,
    write: bool,
    append: bool,
}

/// What `stat` reports: size, kind, permission bits and modification time (ns since 1970). The owner and the group are
/// the same for every entry ([`USER_ID`], [`GROUP_ID`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Metadata {
    pub(crate) size: u64,
    pub(crate) kind: u8,
    pub(crate) mode: u32,
    pub(crate) mtime: i64,
}

/// The in-memory file system.
#[derive(Debug)]
pub(crate) struct FileSystem {
    /// every entry by its absolute, normalized path
    nodes: BTreeMap<String, Node>,
    /// the open file description of every descriptor (duplicated descriptors share one, with its position)
    open: FxHashMap<i32, u32>,
    /// the open file descriptions by id
    descriptions: FxHashMap<u32, OpenFile>,
    next_fd: i32,
    /// the open directory listings by handle: the entries left to list (name and kind)
    listings: FxHashMap<u64, Vec<(String, u8)>>,
    next_listing: u64,
}

impl Default for FileSystem {
    fn default() -> Self {
        let dir = || Node::Dir { mode: 0o755, mtime: 0 };
        let nodes = BTreeMap::from([("/".to_string(), dir()), ("/tmp".to_string(), dir()), (WORK_DIR.to_string(), dir())]);
        FileSystem {
            nodes,
            open: FxHashMap::default(),
            descriptions: FxHashMap::default(),
            next_fd: 3,
            listings: FxHashMap::default(),
            next_listing: 1,
        }
    }
}

/// The absolute, normalized form of `path` (relative paths start at the current directory): no `.`, `..`, empty
/// components or trailing slash.
fn normalize(path: &[u8]) -> FsResult<String> {
    let path = std::str::from_utf8(path).map_err(|_| Code::Invalid)?;
    if path.is_empty() || path.contains('\0') {
        return Err(Code::NotFound);
    }
    let start = if path.starts_with('/') { "" } else { WORK_DIR };
    let mut parts: Vec<&str> = Vec::new();
    for part in start.split('/').chain(path.split('/')) {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            p => parts.push(p),
        }
    }
    Ok(format!("/{}", parts.join("/")))
}

/// The directory containing the normalized `path` (`/` for `/`).
fn parent(path: &str) -> &str {
    match path.rfind('/') {
        Some(0) | None => "/",
        Some(i) => &path[..i],
    }
}

impl FileSystem {
    /// `oofsal_current_dir`.
    pub(crate) fn current_dir(&self) -> &'static str {
        WORK_DIR
    }

    /// The directory that must contain a new entry at `path`.
    fn check_parent(&self, path: &str) -> FsResult<()> {
        match self.nodes.get(parent(path)) {
            Some(Node::Dir { .. }) => Ok(()),
            Some(Node::File { .. }) => Err(Code::NotDir),
            None => Err(Code::NotFound),
        }
    }

    /// `oofsal_open(path, flags, mode)`: a new descriptor.
    pub(crate) fn open(&mut self, path: &[u8], flags: u32, mode: u32, now: i64) -> FsResult<i64> {
        let path = normalize(path)?;
        let write = flags & (WRITE | APPEND) != 0;
        match self.nodes.get_mut(&path) {
            Some(_) if flags & NEW != 0 => return Err(Code::Exists),
            Some(Node::Dir { .. }) if write => return Err(Code::IsDir),
            Some(Node::File { bytes, mtime, .. }) if flags & TRUNCATE != 0 && write => {
                bytes.clear();
                *mtime = now;
            }
            Some(_) => {}
            None if flags & (CREATE | NEW) != 0 => {
                self.check_parent(&path)?;
                self.nodes.insert(path.clone(), Node::File { bytes: Vec::new(), mode: mode & 0o7777, mtime: now });
            }
            None => {
                self.check_parent(&path)?;
                return Err(Code::NotFound);
            }
        }
        let read = flags & READ != 0 || !write;
        // a description is named after its first descriptor, which no other one has
        let id = self.next_fd as u32;
        self.descriptions.insert(id, OpenFile { path, pos: 0, read, write, append: flags & APPEND != 0 });
        Ok(self.new_fd(id))
    }

    /// A new descriptor of the open file description `id`.
    fn new_fd(&mut self, id: u32) -> i64 {
        let fd = self.next_fd;
        self.next_fd += 1;
        self.open.insert(fd, id);
        i64::from(fd)
    }

    /// The open file description of the descriptor `fd`.
    fn file(&self, fd: i32) -> FsResult<&OpenFile> {
        self.open.get(&fd).and_then(|id| self.descriptions.get(id)).ok_or(Code::Invalid)
    }

    /// `oofsal_close(fd)`: the description ends with its last descriptor.
    pub(crate) fn close(&mut self, fd: i32) -> FsResult<i64> {
        let id = self.open.remove(&fd).ok_or(Code::Invalid)?;
        if !self.open.values().any(|d| *d == id) {
            self.descriptions.remove(&id);
        }
        Ok(0)
    }

    /// The bytes of the open file `fd` (it must be open for reading if `read`, for writing otherwise).
    fn bytes_of(&mut self, fd: i32, read: bool) -> FsResult<(&mut OpenFile, &mut Vec<u8>, &mut i64)> {
        let id = *self.open.get(&fd).ok_or(Code::Invalid)?;
        let file = self.descriptions.get_mut(&id).ok_or(Code::Invalid)?;
        if (read && !file.read) || (!read && !file.write) {
            return Err(Code::Invalid);
        }
        match self.nodes.get_mut(&file.path) {
            Some(Node::File { bytes, mtime, .. }) => Ok((file, bytes, mtime)),
            Some(Node::Dir { .. }) => Err(Code::IsDir),
            // removed while open: like an unlinked file, but its contents are gone here
            None => Err(Code::NotFound),
        }
    }

    /// `oofsal_read(fd, len)` / `oofsal_read_at(fd, len, offset)` (`at`: the position does not move).
    pub(crate) fn read(&mut self, fd: i32, len: u64, at: Option<u64>) -> FsResult<Vec<u8>> {
        let (file, bytes, _) = self.bytes_of(fd, true)?;
        let start = at.unwrap_or(file.pos).min(bytes.len() as u64) as usize;
        let end = (start as u64 + len).min(bytes.len() as u64) as usize;
        let out = bytes[start..end].to_vec();
        if at.is_none() {
            file.pos = end as u64;
        }
        Ok(out)
    }

    /// `oofsal_write(fd, data)` / `oofsal_write_at(fd, data, offset)`: the number written.
    pub(crate) fn write(&mut self, fd: i32, data: &[u8], at: Option<u64>, now: i64) -> FsResult<i64> {
        let (file, bytes, mtime) = self.bytes_of(fd, false)?;
        // with `O_APPEND` every write goes to the end (on Linux `pwrite` too)
        let start = if file.append { bytes.len() } else { at.unwrap_or(file.pos) as usize };
        if bytes.len() < start + data.len() {
            bytes.resize(start + data.len(), 0);
        }
        bytes[start..start + data.len()].copy_from_slice(data);
        *mtime = now;
        if at.is_none() {
            file.pos = (start + data.len()) as u64;
        }
        Ok(data.len() as i64)
    }

    /// `oofsal_copy_range(from, to, len)`: copies up to `len` bytes from the position of `from` to the position of
    /// `to`; the number copied.
    pub(crate) fn copy_range(&mut self, from: i32, to: i32, len: u64, now: i64) -> FsResult<i64> {
        let bytes = self.read(from, len, None)?;
        self.write(to, &bytes, None, now)
    }

    /// `oofsal_duplicate(fd)`: a new descriptor of the same open file description (sharing its position).
    pub(crate) fn duplicate(&mut self, fd: i32) -> FsResult<i64> {
        let id = *self.open.get(&fd).ok_or(Code::Invalid)?;
        Ok(self.new_fd(id))
    }

    /// `oofsal_seek(fd, offset, whence)`: the new position.
    pub(crate) fn seek(&mut self, fd: i32, offset: i64, whence: i32) -> FsResult<i64> {
        let file = self.file(fd)?;
        let len = match self.nodes.get(&file.path) {
            Some(Node::File { bytes, .. }) => bytes.len() as i64,
            _ => 0,
        };
        let base = match whence {
            0 => 0,
            1 => file.pos as i64,
            _ => len,
        };
        let pos = base.checked_add(offset).filter(|p| *p >= 0).ok_or(Code::Invalid)?;
        let id = self.open[&fd];
        self.descriptions.get_mut(&id).expect("an open file").pos = pos as u64;
        Ok(pos)
    }

    /// `oofsal_set_len(fd, len)`.
    pub(crate) fn set_len(&mut self, fd: i32, len: u64, now: i64) -> FsResult<i64> {
        let (_, bytes, mtime) = self.bytes_of(fd, false)?;
        bytes.resize(len as usize, 0);
        *mtime = now;
        Ok(0)
    }

    /// `oofsal_stat(path)`.
    pub(crate) fn stat(&self, path: &[u8]) -> FsResult<Metadata> {
        let path = normalize(path)?;
        self.metadata(&path)
    }

    /// `oofsal_fstat(fd)`.
    pub(crate) fn fstat(&self, fd: i32) -> FsResult<Metadata> {
        self.metadata(&self.file(fd)?.path)
    }

    fn metadata(&self, path: &str) -> FsResult<Metadata> {
        match self.nodes.get(path) {
            Some(Node::File { bytes, mode, mtime }) => {
                Ok(Metadata { size: bytes.len() as u64, kind: KIND_FILE, mode: *mode, mtime: *mtime })
            }
            Some(Node::Dir { mode, mtime }) => Ok(Metadata { size: 4096, kind: KIND_DIR, mode: *mode, mtime: *mtime }),
            None => {
                self.check_parent(path)?;
                Err(Code::NotFound)
            }
        }
    }

    /// `oofsal_set_permissions(path, mode)` (`fd`: of the open file instead).
    pub(crate) fn set_permissions(&mut self, path: Option<&[u8]>, fd: i32, bits: u32) -> FsResult<i64> {
        let path = match path {
            Some(p) => normalize(p)?,
            None => self.file(fd)?.path.clone(),
        };
        match self.nodes.get_mut(&path) {
            Some(Node::File { mode, .. } | Node::Dir { mode, .. }) => {
                *mode = bits & 0o7777;
                Ok(0)
            }
            None => Err(Code::NotFound),
        }
    }

    /// `oofsal_create_dir(path)`.
    pub(crate) fn create_dir(&mut self, path: &[u8], now: i64) -> FsResult<i64> {
        let path = normalize(path)?;
        if self.nodes.contains_key(&path) {
            return Err(Code::Exists);
        }
        self.check_parent(&path)?;
        self.nodes.insert(path, Node::Dir { mode: 0o755, mtime: now });
        Ok(0)
    }

    /// The entries directly in the directory `dir` (normalized): name and kind, in name order.
    fn children(&self, dir: &str) -> Vec<(String, u8)> {
        let prefix = if dir == "/" { "/".to_string() } else { format!("{dir}/") };
        self.nodes
            .range(prefix.clone()..)
            .take_while(|(p, _)| p.starts_with(&prefix))
            .filter(|(p, _)| p.len() > prefix.len() && !p[prefix.len()..].contains('/'))
            .map(|(p, n)| (p[prefix.len()..].to_string(), if matches!(n, Node::Dir { .. }) { KIND_DIR } else { KIND_FILE }))
            .collect()
    }

    /// `oofsal_remove_file(path)`.
    pub(crate) fn remove_file(&mut self, path: &[u8]) -> FsResult<i64> {
        let path = normalize(path)?;
        match self.nodes.get(&path) {
            Some(Node::File { .. }) => {
                self.nodes.remove(&path);
                Ok(0)
            }
            Some(Node::Dir { .. }) => Err(Code::IsDir),
            None => Err(Code::NotFound),
        }
    }

    /// `oofsal_remove_dir(path)`.
    pub(crate) fn remove_dir(&mut self, path: &[u8]) -> FsResult<i64> {
        let path = normalize(path)?;
        match self.nodes.get(&path) {
            Some(Node::Dir { .. }) if !self.children(&path).is_empty() => Err(Code::NotEmpty),
            Some(Node::Dir { .. }) => {
                self.nodes.remove(&path);
                Ok(0)
            }
            Some(Node::File { .. }) => Err(Code::NotDir),
            None => Err(Code::NotFound),
        }
    }

    /// `oofsal_rename(from, to)`: moves the entry (a directory with everything in it), replacing a file at `to`.
    pub(crate) fn rename(&mut self, from: &[u8], to: &[u8]) -> FsResult<i64> {
        let (from, to) = (normalize(from)?, normalize(to)?);
        if !self.nodes.contains_key(&from) {
            return Err(Code::NotFound);
        }
        self.check_parent(&to)?;
        if from == to {
            return Ok(0);
        }
        match (self.nodes.get(&from), self.nodes.get(&to)) {
            (Some(Node::Dir { .. }), Some(Node::File { .. })) => return Err(Code::NotDir),
            (Some(Node::File { .. }), Some(Node::Dir { .. })) => return Err(Code::IsDir),
            (Some(Node::Dir { .. }), Some(Node::Dir { .. })) if !self.children(&to).is_empty() => {
                return Err(Code::NotEmpty);
            }
            _ => {}
        }
        let inside = format!("{from}/");
        let moved: Vec<String> = self.nodes.keys().filter(|p| **p == from || p.starts_with(&inside)).cloned().collect();
        for old in moved {
            let node = self.nodes.remove(&old).expect("an entry");
            self.nodes.insert(format!("{to}{}", &old[from.len()..]), node);
        }
        for file in self.descriptions.values_mut() {
            if file.path == from || file.path.starts_with(&inside) {
                file.path = format!("{to}{}", &file.path[from.len()..]);
            }
        }
        Ok(0)
    }

    /// `oofsal_real_path(path)`: the absolute path of an existing entry.
    pub(crate) fn real_path(&self, path: &[u8]) -> FsResult<String> {
        let path = normalize(path)?;
        self.metadata(&path).map(|_| path)
    }

    /// `oofsal_open_dir(path)`: the handle of a listing of the directory. `/proc/self/fd` lists the open
    /// descriptors (the console's 0, 1 and 2 among them), as on Linux; so does `/dev/fd`.
    pub(crate) fn open_dir(&mut self, path: &[u8]) -> FsResult<u64> {
        let path = normalize(path)?;
        let mut entries = if OPEN_FDS.contains(&path.as_str()) {
            let mut fds: Vec<i32> = (0..3).chain(self.open.keys().copied()).collect();
            fds.sort_unstable();
            fds.into_iter().map(|fd| (fd.to_string(), KIND_FILE)).collect()
        } else {
            match self.nodes.get(&path) {
                Some(Node::Dir { .. }) => self.children(&path),
                Some(Node::File { .. }) => return Err(Code::NotDir),
                None => return Err(Code::NotFound),
            }
        };
        let handle = self.next_listing;
        self.next_listing += 1;
        entries.reverse();
        self.listings.insert(handle, entries);
        Ok(handle)
    }

    /// `oofsal_read_dir(handle)`: the next entry, none at the end.
    pub(crate) fn read_dir(&mut self, handle: u64) -> FsResult<Option<(String, u8)>> {
        Ok(self.listings.get_mut(&handle).ok_or(Code::Invalid)?.pop())
    }

    /// `oofsal_close_dir(handle)`.
    pub(crate) fn close_dir(&mut self, handle: u64) -> FsResult<i64> {
        self.listings.remove(&handle).map(|_| 0).ok_or(Code::Invalid)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_are_normalized_against_the_current_directory() {
        assert_eq!(normalize(b"a/./b/../c/").unwrap(), "/work/a/c");
        assert_eq!(normalize(b"/tmp//x").unwrap(), "/tmp/x");
        assert_eq!(normalize(b"/..").unwrap(), "/");
    }

    #[test]
    fn a_file_is_written_and_read_back() {
        let mut fs = FileSystem::default();
        let w = fs.open(b"f.txt", WRITE | CREATE | TRUNCATE, 0o644, 1).unwrap() as i32;
        assert_eq!(fs.write(w, b"hello", None, 1), Ok(5));
        assert_eq!(fs.read(w, 5, None), Err(Code::Invalid));
        fs.close(w).unwrap();
        let r = fs.open(b"/work/f.txt", READ, 0, 2).unwrap() as i32;
        assert_eq!(fs.seek(r, 1, 0), Ok(1));
        assert_eq!(fs.read(r, 10, None).unwrap(), b"ello");
        assert_eq!(fs.stat(b"f.txt").unwrap().size, 5);
        assert_eq!(fs.open(b"missing/f", READ, 0, 2), Err(Code::NotFound));
    }

    #[test]
    fn duplicated_descriptors_share_the_position() {
        let mut fs = FileSystem::default();
        let w = fs.open(b"f", WRITE | CREATE, 0o644, 0).unwrap() as i32;
        fs.write(w, b"hello", None, 0).unwrap();
        let d = fs.duplicate(w).unwrap() as i32;
        fs.close(w).unwrap();
        assert_eq!(fs.seek(d, 0, 1), Ok(5));
        let h = fs.open_dir(b"/proc/self/fd").unwrap();
        let names: Vec<String> = std::iter::from_fn(|| fs.read_dir(h).unwrap()).map(|(n, _)| n).collect();
        assert_eq!(names, ["0", "1", "2", &d.to_string()]);
    }

    #[test]
    fn directories_list_rename_and_remove() {
        let mut fs = FileSystem::default();
        fs.create_dir(b"/tmp/d", 0).unwrap();
        assert_eq!(fs.create_dir(b"/tmp/d", 0), Err(Code::Exists));
        let f = fs.open(b"/tmp/d/a", WRITE | CREATE, 0o644, 0).unwrap() as i32;
        fs.close(f).unwrap();
        assert_eq!(fs.remove_dir(b"/tmp/d"), Err(Code::NotEmpty));
        fs.rename(b"/tmp/d", b"/tmp/e").unwrap();
        let h = fs.open_dir(b"/tmp/e").unwrap();
        assert_eq!(fs.read_dir(h).unwrap(), Some(("a".to_string(), KIND_FILE)));
        assert_eq!(fs.read_dir(h).unwrap(), None);
        fs.close_dir(h).unwrap();
        assert_eq!(fs.remove_file(b"/tmp/e"), Err(Code::IsDir));
        fs.remove_file(b"/tmp/e/a").unwrap();
        fs.remove_dir(b"/tmp/e").unwrap();
        assert_eq!(fs.stat(b"/tmp/e"), Err(Code::NotFound));
    }
}
