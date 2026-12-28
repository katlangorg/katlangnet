//! Public rendering of [detection][law] decisions.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/ownership-and-lookup.md#grace

use super::{Analysis, Code, Ingress, Limit, forward, lines, word};
use crate::frontend::render::{Place, dot_names, expression, reference};
use katlang_kernel::{
    graph::{Instance, Name, Node, Term, Unit},
    reports::detection::{Ineffective, Issue},
    structure::Miss,
};

pub(super) fn bounded(s: &str) -> String {
    let mut remaining = 512usize;
    for (i, c) in s.char_indices() {
        if let Some(rest) = remaining.checked_sub(c.len_utf16()) {
            remaining = rest;
        } else {
            return format!("{}…", s.get(..i).unwrap_or_default());
        }
    }
    s.to_owned()
}

fn place<'a>(a: &'a Analysis, text: &'a [u16], unit: Unit) -> Option<Place<'a>> {
    if unit.0 == a.region.unit.0 {
        return Some(Place {
            text,
            doc: &a.document,
            first: a.region.nodes,
        });
    }
    let source = a.modules.source(unit)?;
    Some(Place {
        text: &source.text,
        doc: &source.tree,
        first: source.region?.nodes,
    })
}

/// An import inside an expression is the module's own algorithm by the
/// time that a semantic diagnostic names it. For a selected clause the
/// import was made in the latest copy of its text.
fn imported<'a>(a: &'a Analysis, text: &'a [u16], written: usize) -> Option<Place<'a>> {
    let Term::Block(id) = a.program.expr(a.current(Node(written))).term else {
        return None;
    };
    let unit = a.program.body(id).module.filter(|unit| unit.0 != 0)?;
    place(a, text, unit)
}

fn source<'a>(
    a: &'a Analysis,
    text: &'a [u16],
    n: Node,
) -> Result<(Place<'a>, katlang_kernel::raw::Node), Limit> {
    let raw = a.written(a.map.source(n).unwrap_or(n));
    let unit = a.program.expr(raw).site.map_or(a.region.unit, |s| s.unit);
    let at = place(a, text, unit).ok_or(Limit::Invariant)?;
    let index = raw.0.checked_sub(at.first).ok_or(Limit::Invariant)?;
    Ok((at, katlang_kernel::raw::Node(index)))
}

pub(super) fn written(
    a: &Analysis,
    text: &[u16],
    n: Node,
    diagnostic: bool,
) -> Result<String, Limit> {
    let (at, node) = source(a, text, n)?;
    expression(at, &|i| imported(a, text, i), node, diagnostic)
}

/// A reference as detection leaves it, without its Grace markers.
pub(super) fn unmarked(a: &Analysis, text: &[u16], n: Node) -> Result<String, Limit> {
    let (at, node) = source(a, text, n)?;
    reference(at, &|i| imported(a, text, i), node)
}

fn opened(a: &Analysis, text: &[u16], name: Name, level: Instance) -> Result<String, Limit> {
    let mut providers = Vec::new();
    for p in &a.facts.summary(level).providers {
        if a.facts
            .public_member(&a.program, &a.scopes, p.key, name)
            .is_some()
        {
            providers.push(written(a, text, p.written, false)?);
        }
    }
    let count = providers.len();
    let list = bounded(&providers.join(", "));
    let name = bounded(&word(a, name)?);
    Ok(format!(
        "'{name}' is ambiguous: {count} different opened algorithms provide it at the same open level ({list}), so it names no single declaration. Qualify it with the algorithm you mean, or open only one of them."
    ))
}

fn ineffective(name: &str, why: Ineffective) -> String {
    let reason=match why{
        Ineffective::Property=>"it already resolves to a property".to_owned(),
        Ineffective::Opened=>"it already resolves to an opened property".to_owned(),
        Ineffective::Builtin=>format!("it already resolves to the builtin '{name}'"),
        Ineffective::Enclosing=>"it already resolves to a parameter of an enclosing algorithm".to_owned(),
        Ineffective::Explicit=>"it already resolves to an explicit parameter".to_owned(),
        Ineffective::Head=>"it is a binder of this clause's head, which is the complete input specification of the branch".to_owned(),
        Ineffective::Closed=>"this algorithm's explicit parameter list fixes its parameters, so nothing is inferred at this level".to_owned(),
        Ineffective::Branch=>"it stands on a clause branch's own level, where nothing is inferred: the clause head is the complete input specification of the branch".to_owned(),
        Ineffective::Uninferred=>"it is not one of the parameters this algorithm infers".to_owned(),
        Ineffective::Structural=>format!("the member '{name}' always resolves structurally on its receiver, so this occurrence never joins the implicit parameters"),
        Ineffective::Intrinsic(Miss::Always)=>format!("'.{name}' is the dot-only intrinsic on this receiver, so this occurrence never joins the implicit parameters"),
        Ineffective::Intrinsic(Miss::May)=>format!("'.{name}' is the dot-only intrinsic unless its receiver declares a member named '{name}', and never a lexical callable, so this occurrence never joins the implicit parameters"),
    };
    let guidance = if matches!(why, Ineffective::Branch) {
        "An algorithm nested inside the branch may use Grace on the parameters it infers itself"
    } else {
        "Grace `~` only reorders the parameters an algorithm infers from its own free names"
    };
    format!("Grace cannot reorder '{name}' because {reason}. {guidance}; remove the marker.")
}

fn unknown(
    a: &Analysis,
    text: &[u16],
    id: Instance,
    name: Name,
    dot: Option<Node>,
    hints: &mut super::suggestions::Suggestions,
) -> Result<String, Limit> {
    let original = word(a, name)?;
    let name = bounded(&original);
    let family = if let Some(Ingress::Arm(f, _)) = a.scopes.level(id).ingress {
        Some(bounded(&forward::label(a, f)?))
    } else {
        None
    };
    let advice = if family.is_some() {
        "If you want to use a parameter, declare it in the pattern, for example: `A(y) = y`."
    } else {
        "Explicit parameter lists are closed. Declare the parameter explicitly or define a visible property/opened name."
    };
    // The spelling of a member call is quoted from the program itself.
    // An imported occurrence has no such spelling and names only itself.
    let edge =
        dot.filter(|&n| !matches!(a.program.expr(n).site, Some(s) if s.unit.0 != a.region.unit.0));
    let mut suggestion = None;
    let first = if let Some(edge) = edge {
        let Term::Dot {
            mut receiver,
            arguments,
            ..
        } = a.program.expr(edge).term
        else {
            return Err(Limit::Invariant);
        };
        while let Term::Grace(inner, ..) = a.program.expr(receiver).term {
            receiver = inner;
        }
        let context = if let Some(f) = family {
            format!("pattern of conditional branch '{f}'")
        } else {
            "explicit parameter list".to_owned()
        };
        let (at, node) = source(a, text, receiver)?;
        let (target, path) = dot_names(
            at,
            &|i| imported(a, text, i),
            node,
            &original,
            arguments.is_some(),
        )?;
        suggestion = hints.member(a, id, receiver, &target, &original)?;
        let arg = written(a, text, receiver, true)?;
        let rest = if arguments.is_some_and(|r| !a.program.bundle_items(r).is_empty()) {
            ", ..."
        } else {
            ""
        };
        format!(
            "Property '{name}' was not found on `{target}`, so `{path}` is the call `{name}({arg}{rest})`; '{name}' is not declared in the {context} or otherwise visible here."
        )
    } else if let Some(f) = family {
        format!(
            "Identifier '{name}' is used in conditional branch '{f}', but it is not declared in the branch pattern."
        )
    } else {
        format!(
            "Identifier '{original}' is used in an explicitly parameterized algorithm, but it is not declared in the parameter list."
        )
    };
    let base = lines(first, advice.to_owned());
    Ok(if let Some(hint) = suggestion {
        lines(base, format!("Did you mean '{hint}'?"))
    } else {
        base
    })
}

pub(super) fn render(
    a: &Analysis,
    text: &[u16],
    issue: Issue,
    hints: &mut super::suggestions::Suggestions,
) -> Result<(Code, String), Limit> {
    Ok(match issue{
        Issue::Circular(id)=>{
            // No declaration encloses the body of a module.
            let name=if a.program.body(id).module.is_some_and(|unit|unit.0!=0) {
                "<anonymous>".to_owned()
            } else {
                forward::label(a,id)?
            };
            let mut list=String::new();
            for &n in &a.facts.summary(id).undecided {
                if !list.is_empty(){list.push_str(", ");}
                list.push_str(&word(a,n)?);
                if list.len()>2048 {break}
            }
            (Code::SelfDependentInferredParameters,format!("Cannot infer parameters for '{name}' because their classification is circular ({}). Declare the parameters explicitly or remove the circular dependency.",bounded(&list)))
        }
        Issue::UnboundLoad=>(Code::UnboundLoadReference,"'load' has no value: the name is reserved for module imports and cannot be declared. A module is imported with the static directive load('url'), written as a call with one literal URL.".to_owned()),
        Issue::Ambiguous(name,level)=>(Code::AmbiguousOpen,opened(a,text,name,level)?),
        Issue::Grace(name,why)=>(Code::InvalidGraceMarker,ineffective(&word(a,name)?,why)),
        Issue::Undeclared(id,name,dot)=>(Code::UndeclaredIdentifier,unknown(a,text,id,name,dot,hints)?),
        Issue::OpenParameter(n,name)=>{
            let path=written(a,text,n,false)?;
            let head=word(a,name)?;
            let subject=if path==head{format!("'{head}'")}else{format!("its first name '{head}'")};
            (Code::OpenTargetIsParameter,lines(
                format!("Cannot open '{path}': {subject} refers to a parameter, and a parameter cannot be used as an open target."),
                format!("'open' is resolved statically and never looks past the parameter for another declaration named '{head}'. Open a declared algorithm instead, or access the parameter's members directly (for example {head}.Member).")
            ))
        }
    })
}
