#[path = "01_parser/parser.rs"]
pub mod parser;

#[path = "02_resolver/resolver.rs"]
pub mod resolver;

#[path = "03_type_checker/type_checker.rs"]
pub mod type_checker;

#[path = "04_data_flow_analysis/data_flow_analysis.rs"]
pub mod data_flow_analysis;

#[path = "05_obligation_checker/obligation_checker.rs"]
pub mod obligation_checker;
