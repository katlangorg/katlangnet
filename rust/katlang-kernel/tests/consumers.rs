//! Observe signature and exposure choices on the [production path][law].
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/3db93d45781636cf946cc66d0ab10f64eb14dc04/docs/design/language-rules/ownership-and-lookup.md

#![allow(clippy::panic, reason = "a missing observation is a test failure")]

use katlang_kernel::admission::Verdict;
use katlang_kernel::graph::{Member, Name, Spelling, Term};
use katlang_kernel::signature::Role;
use katlang_kernel::{Analysis, Profile, analyze};

fn front(s: &str) -> Analysis {
    let a = analyze(
        &s.encode_utf16().collect::<Vec<_>>(),
        1000,
        Profile::Reference,
    );
    assert_eq!(a.document.diagnostics.errors, 0);
    assert!(a.rewrites.complete && a.exposure.complete);
    a
}

#[test]
fn callback_is_not_a_value_dependency() {
    let a = front("F(x) = x\nK = map([0], F)\n0");
    let g = &a.program;
    let (Some(root), Some(selection)) = (a.root, a.selected()) else {
        panic!("no selected program")
    };
    let Some(k) = g.body(root).properties.iter().map(|&m|g.property(m)).find(|p| {
        matches!(g.names.words.get(p.name.0),Some(Spelling::Text(s)) if s.as_slice()==[u16::from(b'K')])
    }) else {
        panic!("missing K")
    };
    let owner = g.body(k.body);
    assert_eq!(
        g.items(owner.parameters).len(),
        0,
        "callback must not infer x"
    );
    let Some(call) = g.only(owner.output) else {
        panic!("missing output")
    };
    let Term::Call(_, supply) = g.expr(call).term else {
        panic!("missing map call")
    };
    let [_, f] = g.bundle_items(supply) else {
        panic!("missing callback")
    };
    assert!(matches!(g.expr(*f).term, Term::Read(_)));
    assert!(matches!(selection.system.usage(*f).role, Role::Callable));
    assert!(matches!(a.admission, Some(Verdict::Admitted)));
}

#[test]
fn intrinsic_miss_does_not_read_the_fallback() {
    let a = front("F(string)={public V=1.string\n0}\nF.V");
    assert_eq!(
        a.reports.errors, 0,
        "unreachable fallback charged a parameter"
    );
    assert!(matches!(a.admission, Some(Verdict::Admitted)));
    let b = front("F(ext)={public V=1.ext\n0}\nF.V");
    assert_eq!(b.reports.errors, 1);
    assert!(b.admission.is_none());
}

/// Keep each lexical binding in the graph even when the earlier structural
/// decision prevents its use. A genuine miss still needs Q's captured x.
#[test]
fn refused_steps_keep_the_fallback_without_charging_it() {
    for (branch, path, required) in [
        ("Q", "Fam.Q", false),
        ("Hidden", "Fam.Hidden.Q", false),
        ("Hidden", "1.Q", true),
    ] {
        let a = front(&format!(
            "G(x) = {{\n    Fam(1) = {{\n        {branch} = 1\n        0\n    }}\n    Q = x + 1\n    public P = {path} + 0\n    0\n}}\nG.P"
        ));
        let g = &a.program;
        let spells = |name: Name, text: &str| {
            matches!(
                g.names.words.get(name.0),
                Some(Spelling::Text(s)) if s.iter().copied().eq(text.encode_utf16())
            )
        };
        let Some((index, p)) = g
            .members
            .iter()
            .enumerate()
            .find(|(_, p)| spells(p.name, "P"))
        else {
            panic!("missing P for {path}")
        };
        let Some(output) = g.only(g.body(p.body).output) else {
            panic!("missing row for {path}")
        };
        let Term::Binary(_, dot, _) = g.expr(output).term else {
            panic!("missing sum for {path}")
        };
        let retained = |node, text: &str| {
            let Term::Dot {
                receiver,
                member,
                fallback,
                ..
            } = g.expr(node).term
            else {
                panic!("missing dot step {text} in {path}")
            };
            assert!(spells(member, text));
            assert!(matches!(g.expr(fallback).term, Term::Read(name) if name.0 == member.0));
            receiver
        };
        let receiver = retained(dot, "Q");
        if path == "Fam.Hidden.Q" {
            retained(receiver, "Hidden");
        }
        let Some(needs) = a.exposure.requirements(Member(index)) else {
            panic!("unclassified P for {path}")
        };
        if required {
            let [need] = needs.as_slice() else {
                panic!("wrong requirements on {path}")
            };
            assert!(spells(need.name, "x"));
            assert_eq!(need.owner.0, p.owner.0);
            assert_eq!(need.depth, 0);
        } else {
            assert!(needs.is_empty(), "{path} charged the unreachable Q");
        }
        assert_eq!(a.reports.errors, 1, "{path}");
        assert!(a.admission.is_none());
    }
}
