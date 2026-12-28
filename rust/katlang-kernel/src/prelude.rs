//! The outermost [declaration level][law]. Each lower-case Math
//! binding points at the same algorithm as its canonical member.
//! conformance: builtin-callable-is-an-ordinary-prelude-binding,
//! no-arity-based-callable-selection.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#math-members-host-operations-and-the-prelude-in-every-layer-audit-8

use crate::graph::{
    Capture, Contract, Definition, Graph, Instance, Member, Mode, Name, Pattern, PatternKind,
    Property,
};

pub struct Operation {
    pub name: Vec<u16>,
    pub parameters: Vec<Vec<u16>>,
}

#[derive(Clone, Copy)]
pub struct Prelude {
    pub owner: Instance,
    pub math: Instance,
    pub directive: Member,
    pub string: Name,
    pub algorithm: Name,
    pub invoke: Name,
    pub arguments: Name,
}

fn parameter(name: Name, mode: Mode) -> Pattern {
    Pattern {
        kind: PatternKind::Bind(Capture {
            name,
            mode,
            marker: None,
            record: crate::graph::Record::New,
            original: None,
            hole: false,
            entry: 0,
        }),
        written: None,
        origin: None,
    }
}

fn member(arena: &mut Graph, owner: Instance, name: Name, body: Instance) -> Member {
    arena.declare(Property {
        owner,
        name,
        site: None,
        body,
        public: true,
        marker: None,
    })
}

fn signature(arena: &mut Graph, contract: Contract, a: &[u8], b: &[u8], c: &[u8]) -> Instance {
    let mut list = Vec::new();
    if !a.is_empty() {
        let mode = if matches!(contract, Contract::Loop) {
            Mode::Meta
        } else {
            Mode::Normal
        };
        list.push(parameter(arena.names.ascii(a), mode));
    }
    if !b.is_empty() {
        list.push(parameter(arena.names.ascii(b), Mode::Normal));
    }
    if !c.is_empty() {
        list.push(parameter(arena.names.ascii(c), Mode::Normal));
    }
    let body = arena.slot(Definition::Native(contract));
    let parameters = arena.signature(list);
    arena.edit(body).parameters = parameters;
    body
}

fn register(
    arena: &mut Graph,
    owner: Instance,
    spelling: &[u8],
    contract: Contract,
    a: &[u8],
    b: &[u8],
    c: &[u8],
) -> Member {
    let name = arena.names.ascii(spelling);
    let body = signature(arena, contract, a, b, c);
    member(arena, owner, name, body)
}

fn builtins(arena: &mut Graph, owner: Instance) {
    let value = Contract::Values;
    let callback = Contract::Callback;
    register(
        arena,
        owner,
        b"if",
        value,
        b"condition",
        b"whenTrue",
        b"whenFalse",
    );
    register(arena, owner, b"while", Contract::Loop, b"step", b"", b"");
    register(
        arena,
        owner,
        b"repeat",
        Contract::Loop,
        b"step",
        b"count",
        b"",
    );
    register(arena, owner, b"atoms", value, b"value", b"", b"");
    register(arena, owner, b"range", value, b"start", b"stop", b"");
    register(
        arena,
        owner,
        b"filter",
        callback,
        b"collection",
        b"predicate",
        b"",
    );
    register(
        arena,
        owner,
        b"map",
        callback,
        b"collection",
        b"mapper",
        b"",
    );
    register(arena, owner, b"order", value, b"collection", b"", b"");
    register(arena, owner, b"orderDesc", value, b"collection", b"", b"");
    register(arena, owner, b"count", value, b"collection", b"", b"");
    register(
        arena,
        owner,
        b"contains",
        value,
        b"collection",
        b"item",
        b"",
    );
    register(arena, owner, b"first", value, b"collection", b"", b"");
    register(arena, owner, b"last", value, b"collection", b"", b"");
    register(arena, owner, b"distinct", value, b"collection", b"", b"");
    register(arena, owner, b"take", value, b"collection", b"count", b"");
    register(arena, owner, b"skip", value, b"collection", b"count", b"");
    register(arena, owner, b"min", value, b"collection", b"", b"");
    register(arena, owner, b"max", value, b"collection", b"", b"");
    register(arena, owner, b"sum", value, b"collection", b"", b"");
    register(arena, owner, b"avg", value, b"collection", b"", b"");
    register(
        arena,
        owner,
        b"reduce",
        callback,
        b"collection",
        b"reducer",
        b"initial",
    );
    register(arena, owner, b"tick", value, b"", b"", b"");
}

fn math(
    arena: &mut Graph,
    owner: Instance,
    module: Instance,
    canonical: &[u8],
    alias: &[u8],
    a: &[u8],
    b: &[u8],
) {
    let body = signature(arena, Contract::Math, a, b, b"");
    let name = arena.names.ascii(canonical);
    member(arena, module, name, body);
    let lower_case = arena.names.ascii(alias);
    member(arena, owner, lower_case, body);
}

fn mathematics(arena: &mut Graph, owner: Instance, module: Instance) {
    math(arena, owner, module, b"Pi", b"pi", b"", b"");
    math(arena, owner, module, b"Exp", b"exp", b"x", b"");
    math(arena, owner, module, b"Abs", b"abs", b"x", b"");
    math(arena, owner, module, b"Ceil", b"ceil", b"x", b"");
    math(arena, owner, module, b"Floor", b"floor", b"x", b"");
    math(
        arena, owner, module, b"Round", b"round", b"value", b"digits",
    );
    math(arena, owner, module, b"Sign", b"sign", b"x", b"");
    math(arena, owner, module, b"Sqrt", b"sqrt", b"x", b"");
    math(arena, owner, module, b"Ln", b"ln", b"x", b"");
    math(arena, owner, module, b"Lg", b"lg", b"x", b"");
    math(arena, owner, module, b"Sin", b"sin", b"radians", b"");
    math(arena, owner, module, b"Asin", b"asin", b"x", b"");
    math(arena, owner, module, b"Cos", b"cos", b"radians", b"");
    math(arena, owner, module, b"Acos", b"acos", b"x", b"");
    math(arena, owner, module, b"Tan", b"tan", b"radians", b"");
    math(arena, owner, module, b"Atan", b"atan", b"x", b"");
    math(arena, owner, module, b"Atan2", b"atan2", b"y", b"x");
    math(arena, owner, module, b"Pow", b"pow", b"x", b"y");
    math(arena, owner, module, b"Log", b"log", b"value", b"base");
    math(arena, owner, module, b"Random", b"random", b"start", b"end");
    math(
        arena,
        owner,
        module,
        b"RandomInt",
        b"randomInt",
        b"start",
        b"end",
    );
}

fn operation(arena: &mut Graph, owner: Instance, op: &Operation) {
    let name = arena.names.intern(&op.name);
    let mut list = Vec::new();
    for p in op.parameters.iter() {
        list.push(parameter(arena.names.intern(p), Mode::Normal));
    }
    let body = arena.slot(Definition::Native(Contract::Host));
    let parameters = arena.signature(list);
    arena.edit(body).parameters = parameters;
    member(arena, owner, name, body);
}

pub(crate) fn install(arena: &mut Graph, operations: &[Operation]) -> Prelude {
    let owner = arena.slot(Definition::Native(Contract::Namespace));
    builtins(arena, owner);
    let directive = register(arena, owner, b"load", Contract::Load, b"url", b"", b"");
    let module = arena.slot(Definition::Native(Contract::Namespace));
    let name = arena.names.ascii(b"Math");
    member(arena, owner, name, module);
    mathematics(arena, owner, module);
    for op in operations {
        operation(arena, owner, op);
    }
    Prelude {
        owner,
        math: module,
        directive,
        string: arena.names.ascii(b"string"),
        algorithm: arena.names.ascii(b"Algorithm"),
        invoke: arena.names.ascii(b"Invoke"),
        arguments: arena.names.ascii(b"Arguments"),
    }
}
