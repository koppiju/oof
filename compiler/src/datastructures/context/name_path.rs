use std::path::PathBuf;

#[derive(Hash, Eq, PartialEq, Clone, Debug)]
pub struct NamePath {
    pub source_path: PathBuf,
    pub path_elements: Vec<String>,
}