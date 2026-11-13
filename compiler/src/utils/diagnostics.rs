use crate::datastructures::ir::legacy::ast::Location;
use serde::Serialize;
use std::path::PathBuf;
use crate::passes::legacy::type_checker::initialization::VariableInitialization;

#[derive(Debug, Clone, Serialize)]
pub enum ParserError {
    FileDoesNotExist,
    InvalidToken,
    UnrecognizedEof,
    UnrecognizedToken,
    ExtraToken,
}

#[derive(Debug, Clone, Serialize)]
pub enum ResolverError {
    InvalidModuleRoot,
    UnresolvedPath(Option<(String, Location)>),
    PrivateSymbol,
    SymbolAlreadyDeclared { existing_symbol_location: Location },
    UndefinedIdentifier(String),
    UndefinedType(String),
    SymbolIsNotAType(String),
    MultipleFieldsOfSameProductTypeHaveTheSameName(String, Location),
    MutableGlobalVariable,
    UninitializedGlobalVariable,
}

#[derive(Debug, Clone, Serialize)]
pub enum TypeError {
    ProductTypeFieldIsOfTypeVoid,
    VariableTypeIsVoid,
    InvalidListElement,
    TypeMismatch {
        expected: (String, Location),
        actual: (String, Location),
    },
    EachConditionalBlockMustEvaluateToAValueOfTheSameType((String, Location), (String, Location)),
    InvalidBinaryOperation {
        l_operand: (String, Location),
        r_operand: (String, Location),
        operator: Location,
    },
    InvalidUnaryOperation(String, Location, String),
    InvalidFunctionInvocationInvokingANonCallable(String, Location),
    InvalidFunctionInvocationWrongAmountOfArguments(String, Location),
    InvalidFunctionInvocationWrongArgumentTypes(Vec<(Location, String, String)>),
    UnsafeFunctionCall,
    InvalidSubscriptType,
    TypeIsNotSubscriptable,
    InvalidMemberAccess((String, Location), (String, Location)),
    InvalidReturnValue,
    MissingReturn,
    CanOnlyAssignToMutableVariable,
    CanOnlyMutablyBorrowMutablePlace,
    ImmutableVariableReassignment {
        name: String,
        initializations: Vec<VariableInitialization>,
    },
    InvalidNewExpression,
}

#[derive(Debug, Clone, Serialize)]
pub struct InitializationLocation {
    pub location: Location,
    pub definite: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct MoveLocation {
    pub name: String,
    pub source: Location,
    pub destination: Option<(String, Location)>,
}

#[derive(Debug, Clone, Serialize)]
pub struct DropLocation {
    pub name: String,
    pub location: Location,
}

#[derive(Debug, Clone, Serialize)]
pub struct OwnershipTransfer {
    pub location: Location,
    pub from: String,
    pub to: String,
    pub affected: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct EscapingBorrow {
    pub borrowed: String,
    pub owner: String,
    pub borrow: Option<Location>,
    pub owner_start: Option<Location>,
    pub owner_end: Option<Location>,
}

#[derive(Debug, Clone, Serialize)]
pub enum ObligationError {
    IndexOutOfBounds {
        array: String,
        length: usize,
        declaration: Option<Location>,
    },
    UnavailablePlace,
    UnavailableValue {
        name: String,
        declaration_name: String,
        transfers: Vec<OwnershipTransfer>,
        declaration: Option<Location>,
        moves: Vec<MoveLocation>,
        drops: Vec<DropLocation>,
        initializations: Vec<InitializationLocation>,
    },
    PermissionDenied,
    BorrowConflict {
        origin: String,
        borrowed: String,
        action: String,
        borrowed_mutably: bool,
        declaration: Option<Location>,
        borrow: Option<Location>,
        borrow_end: Option<Location>,
    },
    MoveWhileBorrowed {
        origin: String,
        borrowed: String,
        callee: Option<String>,
        destination: Option<String>,
        declaration: Option<Location>,
        borrow: Option<Location>,
        borrow_end: Option<Location>,
    },
    EscapingLocalReference,
    EscapingReference {
        function: String,
        borrows: Vec<EscapingBorrow>,
    },
}

#[derive(Debug, Clone, Serialize)]
pub enum ErrorKind {
    ParserError(ParserError),
    ResolverError(ResolverError),
    TypeError(TypeError),
    ObligationError(ObligationError),
}

#[derive(Debug, Clone, Serialize)]
pub struct RuntimeBorrowLocation {
    pub name: String,
    pub borrow: Option<Location>,
    pub end: Option<Location>,
}

#[derive(Debug, Clone, Serialize)]
pub struct RuntimePermissionBorrow {
    pub name: String,
    pub mutable: bool,
    pub conditional: bool,
    pub borrow: Option<Location>,
    pub end: Option<Location>,
}

#[derive(Debug, Clone, Serialize)]
pub enum WarningKind {
    ZeroSizedArrayIsEquivalentToVoid
}

/**
 * please note that 'DiagnosticKind::Info' and all variants 
 * of 'HBCRuntimeInstrumentationInfoKind' are strictly used for informing
 * the user about implicit hybrid-borrow-checking runtime instrumentations.
 * ( see mini-oof/docs/hybrid-borrow-checking.md )
 */
#[derive(Debug, Clone, Serialize)]
pub enum HBCRuntimeInstrumentationInfoKind {
    BoundsCheck {
        array: String,
        length: usize,
        declaration: Option<Location>,
    },
    UnusedVariable,
    UnusedFunction,
    RequiresRuntimeCheck,
    PossiblyConflictingAccess {
        borrows: Vec<RuntimePermissionBorrow>,
        references: Vec<(String, Option<Location>)>,
    },
    MoveWhilePossiblyBorrowed { borrows: Vec<RuntimeBorrowLocation> },
    PossiblyEscapingReference { borrows: Vec<EscapingBorrow> },
    PossiblyUnavailableValue {
        name: String,
        moves: Vec<MoveLocation>,
        drops: Vec<DropLocation>,
        transfers: Vec<OwnershipTransfer>,
        initializations: Vec<InitializationLocation>,
    },
}

#[derive(Debug, Clone, Serialize)]
pub enum DiagnosticKind {
    Error(ErrorKind),
    Warning(WarningKind),
    Info(HBCRuntimeInstrumentationInfoKind)
}

#[derive(Debug, Clone, Serialize)]
pub struct Diagnostic {
    pub msg: String,
    pub loc: Location,
    pub mod_path: PathBuf,
    pub kind: DiagnosticKind,
}
