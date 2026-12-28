//! Ownership before automatic forwarding. See the [owner walk][law].
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#the-owner-walk

#![allow(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::panic,
    reason = "test code"
)]

use katlang_kernel::graph::{Instance, Name, Spelling};
use katlang_kernel::scope::{Chain, Declaration, Ingress};
use katlang_kernel::walk::Position;
use katlang_kernel::{Analysis, Profile, analyze};

fn input(source: &str) -> Analysis {
    let a = analyze(
        &source.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Native,
    );
    assert!(!a.document.diagnostics.blocked(), "{source}");
    a
}

fn name(a: &Analysis, text: &str) -> Name {
    Name(
        a.program
            .names
            .words
            .iter()
            .position(
                |w| matches!(w,Spelling::Text(s) if s.iter().copied().eq(text.encode_utf16())),
            )
            .unwrap(),
    )
}

fn property(a: &Analysis, at: Instance, text: &str) -> Instance {
    a.program
        .property(a.scopes.member(at, name(a, text)).unwrap())
        .body
}

fn owner(a: &Analysis, at: Instance, text: &str) -> Declaration {
    a.scopes.select(at, name(a, text), Chain::Lexical).unwrap()
}

#[test]
fn nearest_parameter_and_nested_branch_capture() {
    let a = input("pi = 8\nF(pi) = { G([]) = pi\nG([x, *xs]) = { H = x + pi\nH }\nG([4]) }\nF(1)");
    let root = a.root.unwrap();
    let f = property(&a, root, "F");
    let g = property(&a, f, "G");
    let branches = &a.program.body(g).arms;
    assert_eq!(branches.len(), 2);
    let branch = branches[1].body;
    assert_eq!(a.scopes.level(branch).parent.unwrap().0, f.0);
    assert!(matches!(a.scopes.level(branch).ingress,Some(Ingress::Arm(id,1)) if id.0==g.0));
    let h = property(&a, branch, "H");
    assert!(matches!(owner(&a,h,"pi"),Declaration::Parameter(id,_) if id.0==f.0));
    assert!(matches!(owner(&a,h,"x"),Declaration::Parameter(id,_) if id.0==branch.0));
    assert!(matches!(owner(&a,h,"xs"),Declaration::Parameter(id,_) if id.0==branch.0));
    assert!(matches!(owner(&a,root,"pi"),Declaration::Property(id,_) if id.0==root.0));
}

#[test]
fn inline_region_and_prelude_identities() {
    let a = input("X = 1\nA = { open { public Y = X + 1 }\nY }\nA");
    let root = a.root.unwrap();
    let body = property(&a, root, "A");
    let child = *a
        .scopes
        .level(body)
        .children
        .iter()
        .find(|&&id| matches!(a.scopes.level(id).ingress, Some(Ingress::Inline(_))))
        .unwrap();
    assert_eq!(a.scopes.level(child).parent.unwrap().0, a.prelude.owner.0);
    assert!(
        a.scopes
            .select(child, name(&a, "X"), Chain::Lexical)
            .is_none()
    );
    let Declaration::Property(level, alias) = owner(&a, child, "pi") else {
        panic!()
    };
    assert_eq!(level.0, a.prelude.owner.0);
    let canonical = a.scopes.member(a.prelude.math, name(&a, "Pi")).unwrap();
    assert_ne!(canonical.0, alias.0);
    assert_eq!(
        a.program.property(canonical).body.0,
        a.program.property(alias).body.0
    );
}

#[test]
fn assignment_rows_belong_to_writer() {
    let a = input("F(a) = { 1\nx, y = a, 2\nx\nt, z = 3, 4\ny }\nF(1)");
    let f = property(&a, a.root.unwrap(), "F");
    let rows = &a.scopes.level(f).written;
    assert_eq!(rows.len(), 7);
    for (i, r) in rows.iter().enumerate() {
        let edge = a.scopes.site(r.value).unwrap();
        assert_eq!(edge.owner.0, f.0);
        assert_eq!(edge.container.0, r.container.0);
        assert_eq!(
            matches!(r.position, Position::Assignment),
            matches!(i, 1 | 2 | 4 | 5)
        );
    }
}

#[test]
fn recovery_parameter_wins_the_tie() {
    let a = input("F(x) = { x = 1\nx }\nF(2)");
    let body = property(&a, a.root.unwrap(), "F");
    assert!(a.scopes.member(body, name(&a, "x")).is_some());
    assert!(matches!(owner(&a,body,"x"),Declaration::Parameter(id,_) if id.0==body.0));
}
