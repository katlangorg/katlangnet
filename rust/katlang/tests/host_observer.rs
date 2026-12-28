//! Differential consumer of the public, already-built graph API.
//! Each interning domain is checked separately. No expected observation
//! is used in constructing the submitted tree.

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "checked, frozen test input"
)]

use katlang::host::{
    Access, Algorithm, Body, Branch, Builtin, Comparison, Declaration, Entry, Expr, Head, Identity,
    Instance, Level, Mode, Name, Node, Number, Offset, Operator, Parent, Patterns, Phase, Reason,
    Requirement, Rows, Span, Submission, admit, submission,
};
use serde_json::{Value as Json, json};
use std::collections::BTreeSet;
use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write};

fn text(v: &Json) -> &str {
    v.as_str().unwrap()
}
fn values(v: &Json) -> &Vec<Json> {
    v.as_array().unwrap()
}
fn index(v: &Json) -> usize {
    usize::try_from(v.as_u64().unwrap()).unwrap()
}
fn node(v: &Json) -> Node {
    Node(index(v))
}
fn name(p: &mut Submission, v: &Json) -> Name {
    p.name(&text(v).encode_utf16().collect::<Vec<_>>())
}
fn number(v: &Json) -> Number {
    Number(u128::from_str_radix(text(v), 16).unwrap())
}

fn rows(p: &mut Submission, v: &Json) -> Rows {
    p.rows(values(v).iter().map(node).collect())
}

// No source buffer exists for these host trees. Preserve the reference
// coordinate pair injectively for comparisons without inventing a source.
fn point(line: &Json, column: &Json) -> Offset {
    Offset(index(line).checked_shl(32).unwrap() | index(column))
}
fn span(v: &Json) -> Option<Span> {
    (!v.is_null()).then(|| Span {
        start: point(&v[0], &v[1]),
        end: point(&v[2], &v[3]),
    })
}

fn head(p: &mut Submission, t: &Json) -> (Head, Option<Span>) {
    let h = match text(&t[0]) {
        "Bind" => {
            let mode = match text(&t[2]) {
                "Normal" => Mode::Normal,
                "Collecting" => Mode::Collecting,
                "Meta" => Mode::Meta,
                other => panic!("mode {other}"),
            };
            return (Head::Bind(name(p, &t[1]), mode), span(&t[3]));
        }
        "Sequence" => Head::Sequence(patterns(p, &t[1])),
        "List" => Head::List(patterns(p, &t[1])),
        "Unpack" => Head::Unpack(patterns(p, &t[1])),
        "Num" => Head::Number(number(&t[1])),
        "Text" => Head::Text(name(p, &t[1])),
        "Bool" => Head::Boolean(t[1].as_bool().unwrap()),
        other => panic!("head {other}"),
    };
    (h, span(&t[2]))
}
fn patterns(p: &mut Submission, t: &Json) -> Patterns {
    let ps = values(t).iter().map(|v| head(p, v)).collect::<Vec<_>>();
    p.patterns(&ps)
}

fn comparison(v: &Json) -> Comparison {
    match text(v) {
        "Eq" => Comparison::Equal,
        "Ne" => Comparison::Different,
        "Lt" => Comparison::Less,
        "Gt" => Comparison::Greater,
        "Le" => Comparison::LessEqual,
        "Ge" => Comparison::GreaterEqual,
        other => panic!("comparison {other}"),
    }
}
fn operator(v: &Json) -> Operator {
    match text(v) {
        "Add" => Operator::Add,
        "Sub" => Operator::Subtract,
        "Mul" => Operator::Multiply,
        "Div" => Operator::Divide,
        "IDiv" => Operator::Div,
        "Mod" => Operator::Mod,
        "Pow" => Operator::Power,
        "Or" => Operator::Or,
        "Xor" => Operator::Xor,
        "And" => Operator::And,
        other => panic!("binary {other}"),
    }
}

fn expr(p: &mut Submission, t: &Json, tail: &mut Vec<Name>, size: usize) -> Expr {
    match text(&t[0]) {
        "Num" => Expr::Number(number(&t[1])),
        "Text" => Expr::Text(name(p, &t[1])),
        "Bool" => Expr::Boolean(t[1].as_bool().unwrap()),
        "Empty" => Expr::Empty,
        "Parameter" => Expr::Parameter(name(p, &t[1])),
        "Read" => Expr::Read(name(p, &t[1])),
        "Block" => Expr::Block(Instance(index(&t[1]))),
        "Unary" => match text(&t[1]) {
            "Minus" => Expr::Negate(node(&t[2])),
            "Not" => Expr::Not(node(&t[2])),
            other => panic!("unary {other}"),
        },
        "Binary" => Expr::Binary(operator(&t[1]), node(&t[2]), node(&t[3])),
        "Compare" => Expr::Compare(
            node(&t[1]),
            values(&t[2])
                .iter()
                .map(|step| (comparison(&step[0]), node(&step[1])))
                .collect(),
        ),
        "Select" => Expr::Select(node(&t[1]), rows(p, &t[2])),
        "Spread" => Expr::Spread(node(&t[1])),
        "List" => Expr::List(rows(p, &t[1])),
        "Capture" => Expr::Capture(rows(p, &t[1])),
        "Call" => Expr::Call(node(&t[1]), rows(p, &t[2])),
        "Dot" => {
            let member = name(p, &t[2]);
            let fallback = if t[3].is_null() {
                let id = Node(size.checked_add(tail.len()).unwrap());
                tail.push(member);
                id
            } else {
                node(&t[3])
            };
            Expr::Dot {
                receiver: node(&t[1]),
                member,
                fallback,
                arguments: (!t[4].is_null()).then(|| rows(p, &t[4])),
            }
        }
        other => panic!("expression {other}"),
    }
}

fn declaration(p: &mut Submission, v: &Json) -> Declaration {
    let access = match text(&v["access"]) {
        "Exported" => Access::Exported,
        "LocalOnlyConditionalAlgorithm" => Access::Conditional,
        "LocalOnlyCapturedAncestorParameters" => Access::Captured {
            names: values(&v["names"]).iter().map(|n| name(p, n)).collect(),
            owners: v["depths"].as_array().map(|list| {
                list.iter()
                    .map(|d| Requirement {
                        name: name(p, &d[0]),
                        depth: d[1].as_u64().map(|n| usize::try_from(n).unwrap()),
                    })
                    .collect()
            }),
        },
        other => panic!("access {other}"),
    };
    Declaration {
        name: name(p, &v["name"]),
        value: Instance(index(&v["body"])),
        access,
        public: v["visible"].as_bool().unwrap(),
        span: span(&v["spans"][0]),
    }
}

fn scope(p: &mut Submission, v: &Json) -> Level {
    let parent = (!v["parent"].is_null()).then(|| Parent(index(&v["parent"])));
    let declarations = if let Some(list) = v["members"].as_array() {
        list.iter()
            .map(|property| declaration(p, property))
            .collect()
    } else {
        vec![]
    };
    Level {
        parent,
        opens: rows(p, &v["opens"]),
        declarations,
    }
}

fn build(x: &Json) -> Submission {
    let mut p = submission();
    let mut tail = vec![];
    let nodes = values(&x["nodes"]);
    for (i, item) in nodes.iter().enumerate() {
        let value = expr(&mut p, &item["parts"], &mut tail, nodes.len());
        assert_eq!(p.expression(value, span(&item["at"])).0, i);
    }
    for n in tail {
        p.expression(Expr::Read(n), None);
    }
    for (i, v) in values(&x["levels"]).iter().enumerate() {
        let level = scope(&mut p, v);
        let parameters = values(&v["parameters"])
            .iter()
            .map(|n| name(&mut p, n))
            .collect::<Vec<_>>();
        assert_eq!(p.level_with_parameters(level, &parameters).0, i);
    }
    for (i, wrapper) in values(&x["bodies"]).iter().enumerate() {
        let v = &wrapper["body"];
        if v["kind"] == "Builtin" {
            assert_eq!(v["builtin"], "tick");
            assert_eq!(p.builtin(Builtin::Tick).0, i);
            continue;
        }
        let level = scope(&mut p, v);
        let body = match text(&v["kind"]) {
            "User" => Body::User {
                parameters: patterns(&mut p, &v["parameters"]),
                explicit: v["explicit"].as_bool().unwrap(),
                output: rows(&mut p, &v["output"]),
            },
            "Family" => Body::Conditional(
                values(&v["arms"])
                    .iter()
                    .map(|a| Branch {
                        head: patterns(&mut p, &a["head"]),
                        body: Instance(index(&a["body"])),
                    })
                    .collect(),
            ),
            "Alias" => Body::Alias {
                target: node(&v["target"]),
                reference: v["reference"].as_bool().unwrap(),
            },
            other => panic!("algorithm {other}"),
        };
        let id = p.algorithm(Algorithm {
            scope: level,
            identity: Identity(index(&wrapper["id"])),
            body,
        });
        assert_eq!(id.0, i);
    }
    p
}

fn place(offset: usize) -> [usize; 2] {
    [offset >> 32, offset & 0xffff_ffff]
}

fn observe(x: &Json, algorithm: bool) -> Json {
    let graph = build(x);
    let id = &x["id"];
    let entry = if algorithm {
        Entry::Algorithm(Instance(index(&x["root"])))
    } else {
        Entry::Expression(node(&x["root"]))
    };
    let result = admit(graph, entry);
    match result {
        Ok(program) => {
            for i in 0..values(&x["levels"]).len() {
                assert_eq!(program.parent_token(Parent(i)), Some(i));
            }
            json!({"id":id,"code":"admitted"})
        }
        Err(error) => {
            let (phase, mut item) = match error.reason {
                Reason::DuplicateProperty(name) => (
                    Phase::Admission,
                    json!({"code":"DuplicateProperty","name":name}),
                ),
                Reason::Declaration {
                    field,
                    first,
                    conflicting,
                } => (
                    Phase::Admission,
                    json!({"code":"IllegalInEval","part":format!("{field:?}"),"first":first,"next":conflicting}),
                ),
                Reason::IllegalInEval(_) => (Phase::Admission, json!({"code":"IllegalInEval"})),
                Reason::ExplicitParametersRequireOutput => (
                    Phase::Admission,
                    json!({"code":"ExplicitParametersRequireOutput"}),
                ),
                Reason::BranchArityMismatch {
                    name,
                    expected,
                    actual,
                } => (
                    Phase::Admission,
                    json!({"code":"BranchArityMismatch","name":name,"expected":expected,"actual":actual}),
                ),
                Reason::BranchOutputArityMismatch {
                    name,
                    expected,
                    actual,
                } => (
                    Phase::Admission,
                    json!({"code":"BranchOutputArityMismatch","name":name,"expected":expected,"actual":actual}),
                ),
                Reason::AstDepthLimitExceeded(_) => {
                    (Phase::Structure, json!({"code":"AstDepthLimitExceeded"}))
                }
                Reason::ResourceLimitExceeded => {
                    (Phase::Admission, json!({"code":"ResourceLimitExceeded"}))
                }
                other @ (Reason::MalformedGraph | Reason::AstCycleDetected) => {
                    panic!("{id} {other:?}")
                }
            };
            assert_eq!(error.phase, phase, "{id}");
            item["id"] = id.clone();
            item["at"] = json!(error.range.map(|(a, b)| [place(a), place(b)].concat()));
            item["message"] = json!(error.message);
            item
        }
    }
}

#[test]
#[ignore = "driven once by the comparison on the frozen host inventory"]
fn observe_host_graphs() {
    let input = BufReader::new(File::open(env::var_os("KATLANG_HOST_INPUT").unwrap()).unwrap());
    let mut writer =
        BufWriter::new(File::create_new(env::var_os("KATLANG_HOST_OUTPUT").unwrap()).unwrap());
    let algorithm = match env::var("KATLANG_HOST_ALGORITHM") {
        Ok(flag) => {
            assert_eq!(flag, "1");
            true
        }
        Err(env::VarError::NotPresent) => false,
        Err(env::VarError::NotUnicode(_)) => panic!("invalid host entry mode"),
    };
    let mut ids = BTreeSet::new();
    for line in input.lines() {
        let x: Json = serde_json::from_str(&line.unwrap()).unwrap();
        assert!(ids.insert(text(&x["id"]).to_owned()));
        writeln!(writer, "{}", observe(&x, algorithm)).unwrap();
    }
    if let Some(flag) = env::var_os("KATLANG_HOST_SHARING") {
        assert_eq!(flag, "1");
        assert!(!algorithm);
        let controls = [
            "host-sharing/298/False",
            "host-sharing/298/True",
            "host-sharing/299/False",
            "host-sharing/299/True",
            "host-sharing/sibling",
        ];
        assert!(ids.iter().map(String::as_str).eq(controls));
    } else {
        assert_eq!(ids.len(), if algorithm { 23_733 } else { 24_855 });
    }
    writer.flush().unwrap();
}
