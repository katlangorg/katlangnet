//! Consumer of [program admission][law]. No access to parser, private
//! syntax, individual passes, runtime state or host-token constructors.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#zero-argument-property-cache

#![allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    reason = "test assertions"
)]

use katlang::host::{
    Access, Admitted, Algorithm, Body, Branch, Declaration, Difference, Entry, Expr, Head,
    Identity, Instance, Level, Mode, Name, Node, Number, Offset, Parent, Patterns, Phase, Reason,
    Refusal, Rows, Span, Submission, admit, literal, submission,
};

fn level() -> Level {
    Level {
        parent: None,
        opens: Rows(0),
        declarations: vec![],
    }
}

fn name(p: &mut Submission, s: &str) -> Name {
    p.name(&s.encode_utf16().collect::<Vec<_>>())
}

fn num(s: &str, negative: bool) -> Number {
    literal(&s.encode_utf16().collect::<Vec<_>>(), negative).unwrap()
}

fn member(n: Name, b: Instance) -> Declaration {
    Declaration {
        name: n,
        public: true,
        value: b,
        access: Access::Exported,
        span: None,
    }
}

fn span(i: usize) -> Span {
    Span {
        start: Offset(i),
        end: Offset(i + 1),
    }
}

fn user(p: &mut Submission, key: usize, parent: Option<Parent>, r: Rows) -> Instance {
    p.algorithm(Algorithm {
        identity: Identity(key),
        scope: Level { parent, ..level() },
        body: Body::User {
            parameters: Patterns(0),
            explicit: true,
            output: r,
        },
    })
}

fn one(p: &mut Submission, key: usize, parent: Option<Parent>, value: Expr) -> Instance {
    let n = p.expression(value, None);
    let r = p.rows(vec![n]);
    user(p, key, parent, r)
}

fn pair(p: &mut Submission, left: Instance, right: Instance) -> Entry {
    let l = p.expression(Expr::Block(left), None);
    let r = p.expression(Expr::Block(right), None);
    let rows = p.rows(vec![l, r]);
    Entry::Expression(p.expression(Expr::List(rows), None))
}

fn refused(result: Result<Admitted, Refusal>) -> Refusal {
    match result {
        Err(error) => error,
        Ok(_) => panic!("unexpected admission"),
    }
}

fn difference(result: Result<Admitted, Refusal>) -> Difference {
    let error = refused(result);
    assert_eq!(error.phase, Phase::Admission);
    let Reason::Declaration { field, .. } = error.reason else {
        panic!("{error:?}")
    };
    field
}

fn boolean_pair() -> (Submission, Entry, Entry) {
    let mut p = submission();
    let yes = p.expression(Expr::Boolean(true), None);
    let no = p.expression(Expr::Boolean(false), None);
    let first = p.rows(vec![yes]);
    let second = p.rows(vec![no]);
    let left = user(&mut p, 14, None, first);
    let right = user(&mut p, 14, None, second);
    let entry = pair(&mut p, left, right);
    (p, entry, Entry::Expression(yes))
}

#[test]
fn boolean_outputs_ignore_unreachable_declarations() {
    let (p, _, leaf) = boolean_pair();
    assert!(admit(p, leaf).is_ok());
}

#[test]
fn boolean_outputs_preserve_the_callers_bits() {
    let (p, entry, _) = boolean_pair();
    let result = admit(p, entry);
    assert!(result.is_err(), "distinct boolean outputs were admitted");
    assert_eq!(difference(result), Difference::Output);
}

fn literals(left: Number, right: Number) -> Result<Admitted, Refusal> {
    let mut p = submission();
    let a = one(&mut p, 14, None, Expr::Number(left));
    let b = one(&mut p, 14, None, Expr::Number(right));
    let entry = pair(&mut p, a, b);
    admit(p, entry)
}

#[test]
fn written_literals_use_every_bit_including_zero_sign_scale_and_payload() {
    for (a, b) in [("1", "1.0"), ("1000", "1e3"), ("0.0", "0")] {
        assert_eq!(
            difference(literals(num(a, false), num(b, false))),
            Difference::Output
        );
    }
    assert!(literals(num("1E+3", false), num("1e3", false)).is_ok());
    assert_eq!(
        difference(literals(num("0", false), num("0", true))),
        Difference::Output
    );
    let nan = 31u128 << 122;
    assert_eq!(
        difference(literals(Number(nan), Number(nan | 1))),
        Difference::Output
    );
    assert!(literals(Number(nan), Number(nan)).is_ok());
    assert!(literal(&[49, 32], false).is_none());
}

#[test]
fn distinct_equal_looking_levels_are_different_even_when_unused() {
    let mut p = submission();
    let a = p.level(level());
    let b = p.level(level());
    let first = one(&mut p, 8, Some(a), Expr::Boolean(false));
    let next = one(&mut p, 8, Some(b), Expr::Boolean(false));
    let entry = pair(&mut p, first, next);
    let admitted = admit(p, entry).unwrap();
    assert_eq!(admitted.parent_token(a), Some(a.0));
    assert_ne!(admitted.parent_token(a), admitted.parent_token(b));
    assert_eq!(admitted.parent_token(Parent(2)), None);
}

fn wired(same: bool, copy_identity: bool) -> Result<Admitted, Refusal> {
    let mut p = submission();
    let a = p.level(level());
    let b = if same { a } else { p.level(level()) };
    let x = one(&mut p, 8, Some(a), Expr::Boolean(false));
    let y = one(
        &mut p,
        if copy_identity { 8 } else { 9 },
        Some(b),
        Expr::Boolean(false),
    );
    let first = one(&mut p, 5, None, Expr::Block(x));
    let next = one(&mut p, 5, None, Expr::Block(y));
    let entry = pair(&mut p, first, next);
    admit(p, entry)
}

#[test]
fn nested_block_compares_both_parent_handle_and_identity() {
    assert!(wired(true, true).is_ok());
    assert_eq!(difference(wired(false, true)), Difference::Output);
    assert_eq!(difference(wired(true, false)), Difference::Output);
}

fn alias(p: &mut Submission, key: usize, n: Node) -> Instance {
    p.algorithm(Algorithm {
        identity: Identity(key),
        body: Body::Alias {
            target: n,
            reference: true,
        },
        scope: level(),
    })
}

#[test]
fn later_alias_target_beats_earlier_output_duplicate_and_wrong_kind() {
    let mut p = submission();
    let a = one(&mut p, 3, None, Expr::Empty);
    let b = one(&mut p, 3, None, Expr::Boolean(true));
    let d = name(&mut p, "D");
    let r = p.expression(Expr::Read(d), Some(span(14)));
    let t = p.expression(Expr::Boolean(false), Some(span(31)));
    let x = alias(&mut p, 6, r);
    let y = alias(&mut p, 6, t);
    let root = p.algorithm(Algorithm {
        identity: Identity(0),
        scope: Level {
            declarations: vec![member(d, a), member(d, b), member(d, x), member(d, y)],
            ..level()
        },
        body: Body::User {
            parameters: Patterns(0),
            explicit: true,
            output: Rows(0),
        },
    });
    let bad = refused(admit(p, Entry::Algorithm(root)));
    assert_eq!(bad.range, Some((31, 32)));
    assert_eq!(
        bad.reason,
        Reason::Declaration {
            field: Difference::AliasTarget,
            first: x.0,
            conflicting: y.0
        }
    );
    assert!(
        bad.message
            .starts_with("Illegal in eval: callable aliases with targets D and (boolLiteral)")
    );
}

#[test]
fn duplicate_in_unread_parent_beats_parameter_output_and_preserves_second_span() {
    let mut p = submission();
    let d = name(&mut p, "D");
    let q = name(&mut p, "Q");
    let v = one(&mut p, 12, None, Expr::Empty);
    let parent = p.level(Level {
        declarations: vec![
            member(d, v),
            member(q, v),
            Declaration {
                span: Some(span(21)),
                public: false,
                ..member(q, v)
            },
            member(d, v),
        ],
        ..level()
    });
    let parameters = p.patterns(&[(Head::Bind(d, Mode::Normal), None)]);
    let root = p.algorithm(Algorithm {
        identity: Identity(13),
        scope: Level {
            parent: Some(parent),
            ..level()
        },
        body: Body::User {
            parameters,
            explicit: true,
            output: Rows(0),
        },
    });
    let bad = refused(admit(p, Entry::Algorithm(root)));
    assert_eq!(bad.reason, Reason::DuplicateProperty("Q".into()));
    assert_eq!(bad.range, Some((21, 22)));
    assert_eq!(bad.message, "Property 'Q' is already defined.");
}

#[test]
fn singleton_and_nested_collecting_and_meta_rules_are_ordered_by_rule() {
    let mut p = submission();
    let x = name(&mut p, "x");
    let head = p.patterns(&[
        (Head::Bind(x, Mode::Collecting), None),
        (Head::Bind(x, Mode::Meta), None),
    ]);
    let inside = p.patterns(&[(Head::Bind(x, Mode::Normal), None)]);
    let group = p.patterns(&[(Head::Sequence(inside), Some(span(5)))]);
    let body = user(&mut p, 2, None, Rows(0));
    let f = p.algorithm(Algorithm {
        identity: Identity(1),
        scope: level(),
        body: Body::Conditional(vec![Branch { head, body }, Branch { head: group, body }]),
    });
    let bad = refused(admit(p, Entry::Algorithm(f)));
    assert_eq!(bad.range, Some((5, 6)));
    assert!(bad.message.contains("one non-collecting item"));
}

#[test]
fn family_reports_input_before_output_with_declaring_name() {
    let mut p = submission();
    let x = name(&mut p, "x");
    let f = name(&mut p, "F");
    let one_arg = p.patterns(&[(Head::Bind(x, Mode::Normal), None)]);
    let zero = user(&mut p, 1, None, Rows(0));
    let other = one(&mut p, 2, None, Expr::Empty);
    let branches = vec![
        Branch {
            head: one_arg,
            body: zero,
        },
        Branch {
            head: one_arg,
            body: other,
        },
        Branch {
            head: Patterns(0),
            body: zero,
        },
    ];
    let family = p.algorithm(Algorithm {
        identity: Identity(3),
        scope: level(),
        body: Body::Conditional(branches),
    });
    let r = p.algorithm(Algorithm {
        identity: Identity(4),
        scope: Level {
            declarations: vec![member(f, family)],
            ..level()
        },
        body: Body::User {
            parameters: Patterns(0),
            explicit: true,
            output: Rows(0),
        },
    });
    assert_eq!(
        refused(admit(p, Entry::Algorithm(r))).reason,
        Reason::BranchArityMismatch {
            name: "F".into(),
            expected: 1,
            actual: 0
        }
    );
}

#[test]
fn malformed_ids_and_structural_cycles_are_not_alias_cycles() {
    let mut p = submission();
    let loop_node = p.expression(Expr::Spread(Node(0)), None);
    assert_eq!(
        refused(admit(p, Entry::Expression(loop_node))).reason,
        Reason::AstCycleDetected
    );
    let mut p = submission();
    let fake = p.expression(Expr::Block(Instance(0)), None);
    p.level(level());
    assert_eq!(
        refused(admit(p, Entry::Expression(fake))).reason,
        Reason::MalformedGraph
    );
    let mut p = submission();
    let mut n = p.expression(Expr::Empty, None);
    for _ in 0..400 {
        n = p.expression(Expr::Not(n), None);
    }
    assert_eq!(
        refused(admit(p, Entry::Expression(n))).reason,
        Reason::AstDepthLimitExceeded(300)
    );
}

#[test]
fn only_the_second_lexical_context_of_a_shared_alias_closes_a_cycle() {
    let mut p = submission();
    let a = name(&mut p, "A");
    let b = name(&mut p, "B");
    let reference = p.expression(Expr::Read(b), Some(span(33)));
    let shared = alias(&mut p, 10, reference);
    let terminal = one(&mut p, 11, None, Expr::Boolean(false));
    let back = p.expression(Expr::Read(a), Some(span(44)));
    let returns = alias(&mut p, 12, back);
    let mut owners = Vec::new();
    for (key, next) in [(21, terminal), (22, returns)] {
        owners.push(p.algorithm(Algorithm {
            identity: Identity(key),
            scope: Level {
                declarations: vec![member(a, shared), member(b, next)],
                ..level()
            },
            body: Body::User {
                parameters: Patterns(0),
                explicit: true,
                output: Rows(0),
            },
        }));
    }
    let entry = pair(&mut p, owners[0], owners[1]);
    let bad = refused(admit(p, entry));
    assert_eq!(bad.range, Some((44, 45)));
    assert!(bad.message.contains("callable alias cycle"));
}

fn worksheet(p: &mut Submission, declarations: Vec<Declaration>) -> Entry {
    Entry::Algorithm(p.algorithm(Algorithm {
        identity: Identity(0),
        scope: Level {
            declarations,
            ..level()
        },
        body: Body::User {
            parameters: Patterns(0),
            explicit: false,
            output: Rows(0),
        },
    }))
}

#[test]
fn a_cycle_is_blamed_on_the_target_that_leads_back() {
    let mut p = submission();
    let names = ["T", "A", "B"].map(|s| name(&mut p, s));
    let [entry, a, b] = names;
    let mut members = Vec::new();
    for (i, (owner, next)) in [(entry, a), (a, b), (b, a)].into_iter().enumerate() {
        let target = p.expression(Expr::Read(next), Some(span(10 * i)));
        members.push(member(owner, alias(&mut p, i + 1, target)));
    }
    let program = worksheet(&mut p, members);
    assert_eq!(refused(admit(p, program)).range, Some((20, 21)));
}

/// `A = P.X`, `X = B` and `B = Q.X`, with one declaration `X` in `P` and
/// `Q`. Neither level declares a name that starts a target, so `X` is one
/// place in both. The target `Q.X` leads back to it.
#[test]
fn a_cycle_ignores_levels_that_no_target_starts_in() {
    let mut p = submission();
    let [a, b, x, left, right] = ["A", "B", "X", "P", "Q"].map(|s| name(&mut p, s));
    let back = p.expression(Expr::Read(b), Some(span(30)));
    let shared = alias(&mut p, 1, back);
    let mut members = Vec::new();
    for (i, (link, owner)) in [(a, left), (b, right)].into_iter().enumerate() {
        let receiver = p.expression(Expr::Read(owner), None);
        let fallback = p.expression(Expr::Read(x), None);
        let path = Expr::Dot {
            receiver,
            member: x,
            fallback,
            arguments: None,
        };
        let target = p.expression(path, Some(span(10 * (i + 1))));
        members.push(member(link, alias(&mut p, i + 2, target)));
        let level = p.algorithm(Algorithm {
            identity: Identity(i + 4),
            scope: Level {
                declarations: vec![member(x, shared)],
                ..level()
            },
            body: Body::User {
                parameters: Patterns(0),
                explicit: true,
                output: Rows(0),
            },
        });
        members.push(member(owner, level));
    }
    let program = worksheet(&mut p, members);
    assert_eq!(refused(admit(p, program)).range, Some((20, 21)));
}

fn silent(explicit: bool, places: &[Option<Span>]) -> Refusal {
    let mut p = submission();
    let x = name(&mut p, "x");
    let mut heads = Vec::new();
    for &at in places {
        heads.push((Head::Bind(x, Mode::Normal), at));
    }
    let parameters = p.patterns(&heads);
    let body = p.algorithm(Algorithm {
        identity: Identity(1),
        scope: level(),
        body: Body::User {
            parameters,
            explicit,
            output: Rows(0),
        },
    });
    let declaration = Declaration {
        span: Some(span(9)),
        ..member(x, body)
    };
    let program = worksheet(&mut p, vec![declaration]);
    refused(admit(p, program))
}

#[test]
fn missing_output_points_only_at_the_first_written_parameter() {
    for (explicit, places, range) in [
        (true, [Some(span(3)), Some(span(5))], Some((3, 4))),
        (true, [None, Some(span(5))], None),
        (false, [Some(span(3)), Some(span(5))], None),
    ] {
        let bad = silent(explicit, &places);
        assert_eq!(bad.reason, Reason::ExplicitParametersRequireOutput);
        assert_eq!(bad.range, range);
    }
}

fn target(build: impl FnOnce(&mut Submission) -> Node) -> String {
    let mut p = submission();
    let n = build(&mut p);
    let a = name(&mut p, "A");
    let link = alias(&mut p, 1, n);
    let program = worksheet(&mut p, vec![member(a, link)]);
    let bad = refused(admit(p, program));
    let text = bad
        .message
        .strip_prefix("Illegal in eval: callable alias target ")
        .and_then(|s| s.strip_suffix(" is not a name or a declared member path"));
    text.unwrap().to_owned()
}

#[test]
fn an_illegal_target_is_spelled_with_the_parentheses_it_needs() {
    let dotted = |value: fn(&mut Submission) -> Expr| {
        target(move |p| {
            let e = value(p);
            let receiver = p.expression(e, None);
            let member = name(p, "m");
            let fallback = p.expression(Expr::Read(member), None);
            p.expression(
                Expr::Dot {
                    receiver,
                    member,
                    fallback,
                    arguments: Some(Rows(0)),
                },
                None,
            )
        })
    };
    assert_eq!(dotted(|_| Expr::Number(num("2", true))), "(-2).m(...)");
    assert_eq!(dotted(|_| Expr::Number(num("2", false))), "2.m(...)");
    let lone = |p: &mut Submission| Expr::Compare(p.expression(Expr::Empty, None), vec![]);
    assert_eq!(dotted(lone), "<comparison with no links>.m(...)");
    assert_eq!(
        dotted(|p| Expr::Not(p.expression(Expr::Empty, None))),
        "(not (())).m(...)"
    );
}

#[test]
fn a_conflicting_target_with_arguments_is_named_by_its_kind() {
    let mut p = submission();
    let [a, m] = ["A", "m"].map(|s| name(&mut p, s));
    let receiver = p.expression(Expr::Read(a), None);
    let fallback = p.expression(Expr::Read(m), None);
    let mut blocks = Vec::new();
    for arguments in [None, Some(Rows(0))] {
        let dot = Expr::Dot {
            receiver,
            member: m,
            fallback,
            arguments,
        };
        let target = p.expression(dot, None);
        blocks.push(alias(&mut p, 1, target));
    }
    let entry = pair(&mut p, blocks[0], blocks[1]);
    assert!(
        refused(admit(p, entry))
            .message
            .contains("with targets A.m and (dotCall) share")
    );
}

fn holder(p: &mut Submission, key: usize, members: &[(Name, Instance)]) -> Instance {
    p.algorithm(Algorithm {
        identity: Identity(key),
        scope: Level {
            declarations: members.iter().map(|&(n, id)| member(n, id)).collect(),
            ..level()
        },
        body: Body::User {
            parameters: Patterns(0),
            explicit: true,
            output: Rows(0),
        },
    })
}

/// Two holders at each depth, and both declare the two holders below them
/// as `L` and `R`. The number of paths to the bottom doubles with every
/// depth. `own` gives a holder its other members, by depth and side.
fn lattice(
    p: &mut Submission,
    depth: usize,
    bottom: Vec<(Name, Instance)>,
    own: impl Fn(usize, usize) -> Vec<(Name, Instance)>,
) -> Vec<(Name, Instance)> {
    let sides = ["L", "R"].map(|s| name(p, s));
    let mut below = bottom;
    for i in (0..depth).rev() {
        let mut both = Vec::new();
        for (side, link) in sides.into_iter().enumerate() {
            let members = [own(i, side), below.clone()].concat();
            both.push((link, holder(p, 1000 + 2 * i + side, &members)));
        }
        below = both;
    }
    below
}

/// The alias at the bottom reads `Y`, which only the program declares. All
/// levels between declare `X`, which another alias reads.
#[test]
fn parent_names_do_not_add_depth_to_a_host_scope() {
    for count in [298, 299] {
        for named in [false, true] {
            let mut p = submission();
            let x = name(&mut p, "x");
            let mut parent = None;
            for i in 0..count {
                let item = Level { parent, ..level() };
                parent = Some(if named && i == 0 {
                    p.level_with_parameters(item, &[x])
                } else {
                    p.level(item)
                });
            }
            let a = one(&mut p, 1, parent, Expr::Boolean(true));
            let block = p.expression(Expr::Block(a), None);
            let result = admit(p, Entry::Expression(block));
            if count == 299 {
                assert_eq!(refused(result).reason, Reason::AstDepthLimitExceeded(300));
            } else if let Err(error) = result {
                panic!("{count} levels, named={named}: {error:?}");
            }
        }
    }
}

/// The alias needs each holder's N. Its sibling has no context-dependent
/// reads, even though its immediate parent has 1,000 different contexts.
#[test]
fn a_single_edge_into_alias_free_content_does_not_repeat_the_whole_list() {
    let mut p = submission();
    let [a, b, c, n, m] = ["A", "B", "C", "N", "M"].map(|s| name(&mut p, s));
    let value = one(&mut p, 1, None, Expr::Boolean(true));
    let provider = holder(&mut p, 2, &[(m, value)]);
    let receiver = p.expression(Expr::Read(n), None);
    let fallback = p.expression(Expr::Read(m), None);
    let dot = p.expression(
        Expr::Dot {
            receiver,
            member: m,
            fallback,
            arguments: None,
        },
        None,
    );
    let target = alias(&mut p, 3, dot);
    let yes = p.expression(Expr::Boolean(true), None);
    let many = p.rows(vec![yes; 8_000]);
    let other = one(&mut p, 4, None, Expr::List(many));
    let shared = holder(&mut p, 5, &[(a, target), (c, other)]);
    let mut items = Vec::new();
    for i in 0..1_000 {
        let local = holder(&mut p, 6 + i, &[(n, provider), (b, shared)]);
        items.push((name(&mut p, &format!("H{i}")), local));
    }
    let root = holder(&mut p, 0, &items);
    if let Err(error) = admit(p, Entry::Algorithm(root)) {
        panic!("{error:?}");
    }
}

/// Each B sees the N of a different holder. The sibling C is
/// reached by one edge, and its only alias head belongs to the root.
fn shared_siblings(holders: usize, paths: usize, depth: usize, block: bool) -> (Submission, Entry) {
    let mut p = submission();
    let [a, b, c, n, m, k] = ["A", "B", "C", "N", "M", "K"].map(|s| name(&mut p, s));
    let value = one(&mut p, 1, None, Expr::Boolean(true));
    let provider = holder(&mut p, 2, &[(m, value)]);
    let mut id = 2;
    let path = |p: &mut Submission, id: &mut usize, head| {
        let receiver = p.expression(Expr::Read(head), None);
        let fallback = p.expression(Expr::Read(m), None);
        let dot = p.expression(
            Expr::Dot {
                receiver,
                member: m,
                fallback,
                arguments: None,
            },
            None,
        );
        *id += 1;
        alias(p, *id, dot)
    };
    let target = path(&mut p, &mut id, n);
    let sibling = if depth == 0 {
        let q = name(&mut p, "Q");
        let link = path(&mut p, &mut id, k);
        id += 1;
        let inside = holder(&mut p, id, &[(q, link)]);
        let item = p.expression(Expr::Block(inside), None);
        let many = p.rows(vec![item; paths]);
        id += 1;
        one(&mut p, id, None, Expr::List(many))
    } else {
        let mut items = Vec::new();
        for j in 0..paths {
            let key = name(&mut p, &format!("L{j}"));
            let mut child = path(&mut p, &mut id, k);
            for _ in 1..depth {
                id += 1;
                child = holder(&mut p, id, &[(key, child)]);
            }
            items.push((key, child));
        }
        id += 1;
        holder(&mut p, id, &items)
    };
    id += 1;
    let shared = holder(&mut p, id, &[(a, target), (c, sibling)]);
    let mut items = Vec::new();
    for i in 0..holders {
        id += 1;
        let local = holder(&mut p, id, &[(n, provider), (b, shared)]);
        items.push((name(&mut p, &format!("H{i}")), local));
    }
    items.push((k, provider));
    let root = holder(&mut p, 0, &items);
    let entry = if block {
        Entry::Expression(p.expression(Expr::Block(root), None))
    } else {
        Entry::Algorithm(root)
    };
    (p, entry)
}

#[test]
fn a_single_edge_cuts_unrelated_owners_even_with_an_external_alias_head() {
    for block in [false, true] {
        for (holders, paths, depth) in [(1000, 8000, 0), (1000, 2000, 1), (3000, 200, 10)] {
            let (p, entry) = shared_siblings(holders, paths, depth, block);
            if let Err(e) = admit(p, entry) {
                panic!("{holders} holders, {paths} paths, depth {depth}, block={block}: {e:?}");
            }
        }
    }
}

#[test]
fn a_shared_alias_is_checked_once_for_all_paths_that_read_the_same_name() {
    let mut p = submission();
    let [x, y, z, u] = ["X", "Y", "Z", "U"].map(|s| name(&mut p, s));
    let value = one(&mut p, 1, None, Expr::Boolean(true));
    let [outer, inner] = [x, y].map(|n| p.expression(Expr::Read(n), None));
    let user = alias(&mut p, 2, outer);
    let shared = alias(&mut p, 3, inner);
    let sides = lattice(&mut p, 100, vec![(z, shared)], |_, _| vec![(x, value)]);
    let members = [vec![(x, value), (y, value), (u, user)], sides].concat();
    let root = holder(&mut p, 0, &members);
    if let Err(error) = admit(p, Entry::Algorithm(root)) {
        panic!("{error:?}");
    }
}

/// One of the holders in the middle declares `B` as an alias that leads
/// back to the bottom. Its twin and the program declare a plain `B`.
#[test]
fn a_shared_alias_is_checked_again_where_its_name_has_another_declaration() {
    for (side, bad) in [(0, false), (1, false), (0, true), (1, true)] {
        let mut p = submission();
        let [a, b, l] = ["A", "B", "L"].map(|s| name(&mut p, s));
        let value = one(&mut p, 1, None, Expr::Boolean(true));
        let read = p.expression(Expr::Read(b), Some(span(10)));
        let shared = alias(&mut p, 2, read);
        // From the middle, every way down goes through one more `L`.
        let mut path = p.expression(Expr::Read(l), None);
        for i in 0..19 {
            let next = if i == 18 { a } else { l };
            let fallback = p.expression(Expr::Read(next), None);
            path = p.expression(
                Expr::Dot {
                    receiver: path,
                    member: next,
                    fallback,
                    arguments: None,
                },
                (i == 18).then(|| span(20)),
            );
        }
        let back = alias(&mut p, 3, path);
        let sides = lattice(&mut p, 60, vec![(a, shared)], |i, at| {
            if i == 40 {
                vec![(b, if bad && at == side { back } else { value })]
            } else {
                vec![]
            }
        });
        let members = [vec![(b, value)], sides].concat();
        let root = holder(&mut p, 0, &members);
        let result = admit(p, Entry::Algorithm(root));
        if bad {
            assert_eq!(refused(result).range, Some((10, 11)));
        } else {
            assert!(result.is_ok());
        }
    }
}

/// Every level declares a name read by the aliases at the bottom.
/// A bare target that can only reach a non-alias always ends the chain.
/// The two sides need not name the same declaration.
fn shared_targets(depth: usize, distinct: bool, chained: bool) -> (Submission, Entry) {
    let mut p = submission();
    let value = one(&mut p, 1, None, Expr::Boolean(true));
    let other = if distinct {
        one(&mut p, 3, None, Expr::Boolean(false))
    } else {
        value
    };
    let value = if chained {
        let missing = name(&mut p, "Absent");
        let target = p.expression(Expr::Read(missing), None);
        alias(&mut p, 4, target)
    } else {
        value
    };
    let names: Vec<_> = (0..depth).map(|i| name(&mut p, &format!("Z{i}"))).collect();
    let mut bottom = Vec::new();
    for (i, &z) in names.iter().enumerate() {
        let read = p.expression(Expr::Read(z), None);
        let link = name(&mut p, &format!("A{i}"));
        bottom.push((link, alias(&mut p, 10 + i, read)));
    }
    let shared = holder(&mut p, 2, &bottom);
    let end = name(&mut p, "End");
    let sides = lattice(&mut p, names.len(), vec![(end, shared)], |i, side| {
        vec![(names[i], if side == 0 { value } else { other })]
    });
    let root = holder(&mut p, 0, &sides);
    (p, Entry::Algorithm(root))
}

#[test]
fn shared_bare_targets_stop_at_a_non_alias_on_every_path() {
    for depth in [1, 8, 16, 32] {
        for distinct in [false, true] {
            let (p, entry) = shared_targets(depth, distinct, false);
            if let Err(error) = admit(p, entry) {
                panic!("{error:?}");
            }
        }
    }
}

/// The two sides can now decide whether the chase has another alias. The
/// conservative index still distinguishes the contexts in this case.
#[test]
fn shared_contexts_that_can_continue_are_still_metered() {
    let (p, entry) = shared_targets(16, true, true);
    let error = refused(admit(p, entry));
    assert_eq!(error.phase, Phase::Admission);
    assert_eq!(error.reason, Reason::ResourceLimitExceeded);
    assert_eq!(error.range, None);
    assert!(
        error
            .message
            .starts_with("Checking this program exceeded the ")
            && error.message.contains(" limit of ")
            && !error.message.contains("aliases"),
        "{error:?}"
    );
}

/// Unrelated active Z levels do not change the answer to X_i.M. Both
/// the path and the number of declarations of the same child may grow.
fn dotted_heads(
    count: usize,
    depth: usize,
    uses: usize,
    block: bool,
    twin: bool,
) -> (Submission, Entry) {
    let mut p = submission();
    let [member, z, q, inside] = ["M", "Z", "Q", "Inside"].map(|s| name(&mut p, s));
    let value = one(&mut p, 1, None, Expr::Boolean(true));
    let bare = p.expression(Expr::Read(z), None);
    let alias_z = alias(&mut p, 2, bare);
    let mut names = Vec::new();
    for i in 0..count {
        let x = name(&mut p, &format!("X{i}"));
        let receiver = p.expression(Expr::Read(x), None);
        let fallback = p.expression(Expr::Read(member), None);
        let dot = p.expression(
            Expr::Dot {
                receiver,
                member,
                fallback,
                arguments: None,
            },
            None,
        );
        names.push((name(&mut p, &format!("A{i}")), alias(&mut p, 3 + i, dot)));
    }
    let mut next = 3 + count;
    if depth > 0 {
        names.push((z, value));
    }
    let mut child = holder(&mut p, next, &names);
    for _ in 1..depth {
        next += 1;
        let mut parts = vec![(z, value), (inside, child)];
        if twin {
            parts.push((name(&mut p, "Twin"), child));
        }
        child = holder(&mut p, next, &parts);
    }
    let mut outer = vec![(z, value), (q, alias_z)];
    for i in 0..uses {
        outer.push((name(&mut p, &format!("H{i}")), child));
    }
    let root = holder(&mut p, next + 1, &outer);
    let entry = if block {
        Entry::Expression(p.expression(Expr::Block(root), None))
    } else {
        Entry::Algorithm(root)
    };
    (p, entry)
}

#[test]
fn dotted_heads_below_unrelated_active_levels() {
    for block in [false, true] {
        let (p, entry) = dotted_heads(120, 290, 1, block, false);
        assert!(admit(p, entry).is_ok());
    }
}

#[test]
fn missing_heads_need_no_search_on_repeated_edges() {
    for block in [false, true] {
        for (n, depth, uses) in [(11_300, 0, 11_300), (120, 290, 1)] {
            let (p, entry) = dotted_heads(n, depth, uses, block, true);
            assert!(admit(p, entry).is_ok());
        }
    }
}

#[test]
fn a_shared_body_with_many_dotted_heads() {
    for block in [false, true] {
        let (p, entry) = dotted_heads(7000, 0, 7000, block, false);
        assert!(admit(p, entry).is_ok());
    }
}

/// P is always an ordinary body. Its member M can be an alias, so the
/// context of the read P.M must survive even when no alias is named P.
#[test]
fn a_dotted_target_keeps_its_ordinary_receiver() {
    for side in [0, 1] {
        let mut p = submission();
        let [a, receiver, member] = ["A", "P", "M"].map(|s| name(&mut p, s));
        let base = p.expression(Expr::Read(receiver), None);
        let fallback = p.expression(Expr::Read(member), None);
        let dot = p.expression(
            Expr::Dot {
                receiver: base,
                member,
                fallback,
                arguments: None,
            },
            Some(span(30)),
        );
        let shared = alias(&mut p, 2, dot);
        let value = one(&mut p, 3, None, Expr::Boolean(true));
        let safe = holder(&mut p, 4, &[(member, value)]);
        let back = p.expression(Expr::Read(a), Some(span(40)));
        let returning = alias(&mut p, 5, back);
        let cyclic = holder(&mut p, 6, &[(member, returning)]);
        let owners = [0, 1].map(|at| {
            let target = if at == side { cyclic } else { safe };
            holder(&mut p, 7 + at, &[(a, shared), (receiver, target)])
        });
        let entry = pair(&mut p, owners[0], owners[1]);
        let error = refused(admit(p, entry));
        assert_eq!(error.phase, Phase::Admission);
        assert!(error.message.contains("callable alias cycle"));
        // The first alias entered is A, so the read of A closes the cycle.
        assert_eq!(error.range, Some((40, 41)));
    }
}

#[test]
fn long_spreads_and_shared_diamonds_do_not_expand_logical_paths() {
    let mut p = submission();
    let mut n = p.expression(Expr::Empty, None);
    for _ in 0..80 {
        n = p.expression(Expr::Binary(katlang::host::Operator::Add, n, n), None);
    }
    for _ in 0..12000 {
        n = p.expression(Expr::Spread(n), None);
    }
    assert!(admit(p, Entry::Expression(n)).is_ok());
}

/// Adds `count` negations above an operand.
fn negated(p: &mut Submission, mut n: Node, count: usize) -> Node {
    for _ in 0..count {
        n = p.expression(Expr::Negate(n), None);
    }
    n
}

#[test]
fn only_a_group_with_rows_enters_the_evaluator_again() {
    type Shape = fn(&mut Submission, Rows) -> Node;
    let direct: Shape = |p, rows| p.expression(Expr::Capture(rows), None);
    let opened: Shape = |p, rows| {
        let group = p.expression(Expr::Capture(rows), None);
        spread_in_a_list(p, group)
    };
    let listed: Shape = |p, rows| {
        let list = p.expression(Expr::List(rows), None);
        spread_in_a_list(p, list)
    };
    // The negations that fit above the empty and the nonempty shape.
    for (shape, empty, full) in [(direct, 298, 290), (opened, 290, 281), (listed, 291, 282)] {
        for (count, filled) in [(empty, false), (full, true)] {
            for (extra, admitted) in [(0, true), (1, false)] {
                let mut p = submission();
                let rows = if filled {
                    let one = p.expression(Expr::Boolean(true), None);
                    p.rows(vec![one])
                } else {
                    Rows(0)
                };
                let inner = shape(&mut p, rows);
                let n = negated(&mut p, inner, count + extra);
                let result = admit(p, Entry::Expression(n));
                assert_eq!(result.is_ok(), admitted, "{count} {filled} {extra}");
            }
        }
    }
}

fn spread_in_a_list(p: &mut Submission, n: Node) -> Node {
    let spread = p.expression(Expr::Spread(n), None);
    let rows = p.rows(vec![spread]);
    p.expression(Expr::List(rows), None)
}

fn too_deep(shared: bool, row: Option<Span>, list: Option<Span>) -> Refusal {
    let mut p = submission();
    let value = p.expression(Expr::Boolean(true), row);
    let rows = p.rows(vec![value]);
    let first = p.expression(Expr::List(rows), None);
    let again = if shared { rows } else { p.rows(vec![value]) };
    let second = p.expression(Expr::List(again), list);
    let below = negated(&mut p, second, 298);
    let both = p.rows(vec![first, below]);
    let whole = p.expression(Expr::List(both), None);
    let refusal = refused(admit(p, Entry::Expression(whole)));
    assert_eq!(refusal.reason, Reason::AstDepthLimitExceeded(300));
    refusal
}

#[test]
fn a_shared_bundle_blames_the_row_that_does_not_fit() {
    let row = Span {
        start: Offset(9),
        end: Offset(10),
    };
    let list = Span {
        start: Offset(5),
        end: Offset(11),
    };
    for (row, list, range) in [
        (Some(row), Some(list), Some((9, 10))),
        (None, Some(list), Some((5, 11))),
        (Some(row), None, Some((9, 10))),
        (None, None, None),
    ] {
        for shared in [false, true] {
            assert_eq!(too_deep(shared, row, list).range, range, "{shared}");
        }
    }
}

#[test]
fn a_cycle_through_a_shared_bundle_blames_its_open_row() {
    let mut p = submission();
    let rows = p.rows(vec![Node(0)]);
    let inner = p.expression(Expr::List(rows), Some(span(3)));
    let outer = p.expression(Expr::List(rows), Some(span(7)));
    assert_eq!(inner.0, 0);
    let refusal = refused(admit(p, Entry::Expression(outer)));
    assert_eq!(refusal.reason, Reason::AstCycleDetected);
    assert_eq!(refusal.range, Some((3, 4)));
}

#[test]
fn a_double_use_of_a_pattern_group_can_turn_a_legal_collector_into_a_repeat() {
    let mut p = submission();
    let x = name(&mut p, "x");
    let mut items = p.patterns(&[(Head::Bind(x, Mode::Collecting), None)]);
    for _ in 0..64 {
        items = p.patterns(&[(Head::List(items), None), (Head::List(items), None)]);
    }
    let root = p.algorithm(Algorithm {
        identity: Identity(1),
        scope: level(),
        body: Body::User {
            parameters: items,
            explicit: true,
            output: Rows(0),
        },
    });
    assert!(
        refused(admit(p, Entry::Algorithm(root)))
            .message
            .contains("Repeated parameter names")
    );
}
