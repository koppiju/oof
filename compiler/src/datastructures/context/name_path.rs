use std::path::PathBuf;

#[derive(Hash, Eq, PartialEq, Clone, Debug)]
pub struct NamePath {
    pub source_path: PathBuf,
    pub path_elements: Vec<String>,
}

impl NamePath {
    pub fn new(source_path: PathBuf, path_elements: Vec<String>) -> Self {
        NamePath {
            source_path,
            path_elements,
        }
    }

    pub fn from_source_path(source_path: PathBuf) -> Self {
        NamePath {
            source_path,
            path_elements: Vec::new(),
        }
    }
}
