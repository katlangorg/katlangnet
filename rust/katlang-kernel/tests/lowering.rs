//! Source lowering keeps [structural patterns][law] and provenance.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#structural-patterns

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::graph::{Deconstruction, Definition, Graph, Instance, Mode, PatternKind, Term};
use katlang_kernel::{Profile, analyze};

fn graph(source: &str) -> (Graph, Instance) {
    let a = analyze(
        &source.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Native,
    );
    assert!(!a.document.diagnostics.blocked(), "{source}");
    (a.program, a.root.unwrap())
}

#[test]
fn grouping_preserves_branches_and_exact_extents() {
    let source = "F([]) = []\nF([x, *xs]) = xs\nG() = 0\nH(meta r) = r\nF([])";
    let (g, root) = graph(source);
    let members = &g.body(root).properties;
    assert_eq!(members.len(), 3);
    let f = g.body(g.property(members[0]).body);
    assert!(matches!(f.kind, Definition::Family));
    assert_eq!(f.arms.len(), 2);
    for (i, arm) in f.arms.iter().enumerate() {
        let span = arm.head.unwrap().span;
        assert_eq!(
            &source[span.start.0..span.end.0],
            ["F([])", "F([x, *xs])"][i]
        );
        let body = g.body(arm.body);
        assert!(matches!(body.kind, Definition::Branch));
        assert_eq!(g.items(body.parameters).len(), 0);
        let list = g.items(arm.patterns);
        assert_eq!(list.len(), 1);
        let PatternKind::List(items) = list[0].kind else {
            panic!()
        };
        assert_eq!(g.items(items).len(), i * 2);
    }
    let empty = g.body(g.property(members[1]).body);
    assert!(matches!(empty.kind, Definition::Written));
    assert!(g.items(empty.parameters).is_empty());
    let meta = g.items(g.body(g.property(members[2]).body).parameters);
    let PatternKind::Bind(binding) = meta[0].kind else {
        panic!()
    };
    assert!(matches!(binding.mode, Mode::Meta));
}

#[test]
fn nested_members_keep_their_own_kinds_and_arm_layouts() {
    let source = "F(x) = {\nB = true\nG(y) = y\nH(0) = true\nH(z) = z\nB\n}\nF(true)";
    let (g, root) = graph(source);
    let outer = g.property(g.body(root).properties[0]).body;
    let [plain, single, family] = g.body(outer).properties.as_slice() else {
        panic!("{source}")
    };
    let b = g.body(g.property(*plain).body);
    assert!(matches!(b.kind, Definition::Inferred));
    assert!(b.arms.is_empty() && g.items(b.parameters).is_empty());
    let row = g.bundle_items(b.output);
    assert_eq!(row.len(), 1);
    assert!(matches!(g.expr(row[0]).term, Term::Boolean(true)));

    let id = g.property(*single).body;
    let ordinary = g.body(id);
    assert!(matches!(ordinary.kind, Definition::Written));
    assert_eq!(ordinary.arms.len(), 1);
    assert_eq!(ordinary.arms[0].body.0, id.0);
    assert_eq!(ordinary.arms[0].patterns.0, ordinary.parameters.0);
    assert_eq!(g.items(ordinary.parameters).len(), 1);

    let holder = g.property(*family).body;
    let grouped = g.body(holder);
    assert!(matches!(grouped.kind, Definition::Family));
    assert!(g.items(grouped.parameters).is_empty());
    assert_eq!(grouped.arms.len(), 2);
    for arm in &grouped.arms {
        assert_ne!(arm.body.0, holder.0);
        assert!(matches!(g.body(arm.body).kind, Definition::Branch));
    }
}

#[test]
fn a_clause_wrapper_is_stored_but_only_its_contents_are_used() {
    use katlang_kernel::raw::{Declaration, Form};

    for (source, nested) in [
        ("F(x) = { x }\n0", false),
        ("F(x) = { { true }, x }\n0", true),
    ] {
        let a = analyze(
            &source.encode_utf16().collect::<Vec<_>>(),
            4,
            Profile::Native,
        );
        assert!(!a.document.diagnostics.blocked(), "{source}");
        let t = &a.document.tree;
        let root = &t.bodies[a.document.root.unwrap().0];
        let Declaration::Clauses(group) = root.declarations[0] else {
            panic!("{source}")
        };
        let outer = t.groups[group.0].branches[0].body;
        let wrapper = t
            .nodes
            .iter()
            .position(|e| matches!(e.form, Form::Block(id) if id.0 == outer.0))
            .unwrap();
        assert!(
            t.bundles
                .iter()
                .any(|b| matches!(b.as_slice(), [n] if n.0 == wrapper))
        );
        for s in &t.bodies {
            for b in [s.opens, s.output] {
                assert!(t.bundles[b.0].iter().all(|n| n.0 != wrapper));
            }
        }

        let g = &a.program;
        let f = g.property(g.body(a.root.unwrap()).properties[0]).body;
        assert!(matches!(g.body(f).kind, Definition::Written));
        let rows = g.bundle_items(g.body(f).output);
        assert_eq!(rows.len(), 1 + usize::from(nested));
        if nested {
            let Term::Block(child) = g.expr(rows[0]).term else {
                panic!("{source}")
            };
            assert_ne!(child.0, f.0);
            assert!(matches!(g.body(child).kind, Definition::Inferred));
        }
    }
}

// A redundant group leaves an unused body in the raw tables. Its row
// still names the block that supplies the clause, even though no block
// expression reaches the unused body itself.
#[test]
fn parenthesized_clause_bodies_have_one_use_after_grouping() {
    use katlang_kernel::raw::{Declaration, Form};

    for (rhs, groups) in [("{ 1 }", 0), ("({ 1 })", 1), ("(({ 1 }))", 2)] {
        let source = format!("F(0) = {rhs}\nF(n) = n\nF(0)");
        let a = analyze(
            &source.encode_utf16().collect::<Vec<_>>(),
            4,
            Profile::Native,
        );
        assert!(!a.document.diagnostics.blocked(), "{source}");
        let t = &a.document.tree;
        let root = a.document.root.unwrap();
        let Declaration::Clauses(id) = t.bodies[root.0].declarations[0] else {
            panic!("{source}")
        };
        let clauses = &t.groups[id.0].branches;
        let first = clauses[0].body;
        let mut detached = 0;
        for (i, body) in t.bodies.iter().enumerate() {
            if let [n] = t.bundles[body.output.0].as_slice()
                && matches!(t.nodes[n.0].form, Form::Block(b) if b.0 == first.0)
            {
                assert_ne!(i, root.0);
                assert!(body.declarations.is_empty() && !body.written_block);
                assert!(clauses.iter().all(|c| c.body.0 != i));
                assert!(
                    !t.nodes
                        .iter()
                        .any(|e| matches!(e.form, Form::Block(b) if b.0 == i))
                );
                detached += 1;
            }
        }
        assert_eq!(detached, groups, "{source}");
        let g = &a.program;
        let f = g.property(g.body(a.root.unwrap()).properties[0]).body;
        let arms = &g.body(f).arms;
        assert_eq!(arms.len(), 2);
        let b = g.body(arms[0].body);
        assert!(matches!(b.kind, Definition::Branch));
        let [n] = g.bundle_items(b.output) else {
            panic!("{source}")
        };
        assert!(matches!(g.expr(*n).term, Term::Number(_)));
    }
}

#[test]
fn deconstruction_reuses_one_signature_and_one_rhs() {
    use katlang_kernel::graph::Spelling;
    let text = "x, *y = [1,2]\nx, y";
    let a = analyze(
        &text.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Native,
    );
    assert!(!a.document.diagnostics.blocked());
    let root = a.root.unwrap();
    let g = &a.program;
    let members = &g.body(root).properties;
    assert_eq!(members.len(), 3);
    let holder = g.property(members[0]).body;
    assert!(matches!(
        g.body(holder).assignment,
        Some(Deconstruction::Holder(0))
    ));
    let mut groups = Vec::new();
    for (i, m) in members[1..].iter().enumerate() {
        let p = g.property(*m);
        assert_eq!(p.owner.0, root.0);
        assert!(!p.public && p.marker.is_none());
        let at = p.site.unwrap();
        assert_eq!(at.unit.0, 0);
        let word = ["x", "y"][i];
        assert_eq!(&text[at.span.start.0..at.span.end.0], word);
        assert!(
            matches!(&g.names.words[p.name.0], Spelling::Text(s) if *s == word.encode_utf16().collect::<Vec<_>>())
        );
        let wrapper = g.body(p.body);
        let Some(Deconstruction::Projection(rhs, index)) = wrapper.assignment else {
            panic!()
        };
        assert_eq!((rhs.0, index), (holder.0, i));
        let call = g.expr(g.only(wrapper.output).unwrap());
        assert!(call.site.is_none());
        let Term::Call(f, args) = call.term else {
            panic!()
        };
        let Term::Block(h) = g.expr(f).term else {
            panic!()
        };
        let helper = g.body(h);
        assert_eq!(g.bundle_items(args).len(), 1);
        let Some(Deconstruction::Helper(signature, pos)) = helper.assignment else {
            panic!()
        };
        assert_eq!((signature.0, pos), (helper.parameters.0, i));
        let out = g.only(helper.output).unwrap();
        let written = a.map.source(out).unwrap();
        assert!(matches!(g.expr(written).term, Term::Read(name) if name.0 == p.name.0));
        assert!(matches!(g.expr(out).term, Term::Parameter(name) if name.0 == p.name.0));
        let arg = g.only(args).unwrap();
        let holder_name = g.property(members[0]).name;
        assert!(matches!(g.expr(arg).term, Term::Read(n) if n.0 == holder_name.0));
        groups.push(helper.parameters.0);
        assert!(matches!(
            g.items(helper.parameters)[0].kind,
            PatternKind::Unpack(_)
        ));
    }
    assert_eq!(groups[0], groups[1]);
}

#[test]
fn clause_number_identity_keeps_quantum_and_sign() {
    let (g, root) = graph("A(1) = 0\nB(1.0) = 1\nC(0) = 0\nD(-0) = 1\nE(1e3) = 0\nF(1000) = 1\n0");
    let mut records = Vec::new();
    for &m in &g.body(root).properties {
        let arm = g.body(g.property(m).body).arms[0];
        let PatternKind::Number(n) = g.items(arm.patterns)[0].kind else {
            panic!()
        };
        records.push(n);
    }
    assert_eq!(records.len(), 6);
    for [negative, positive] in records.as_chunks::<2>().0 {
        assert!(!negative.same_representation(*positive));
    }
    assert_eq!(records[2].0 ^ records[3].0, 1 << 127);
}
