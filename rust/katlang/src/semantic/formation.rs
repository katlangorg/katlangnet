//! Render the [completed signature][law] and marker errors without
//! inferring a new shape from the recovered parameters.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#declaration-level-output-spreading

use super::{
    Analysis, Code, Limit,
    detection::{bounded, unmarked},
    forward, lines, word,
};
use katlang_kernel::{
    graph::{Member, Mode, Node, PatternKind},
    reports::formation::{Fault, contributor},
    signature::{Key, Signature, Target, Violation},
};

fn marked(a: &Analysis, m: Member) -> Result<String, Limit> {
    Ok(bounded(&word(a, a.program.property(m).name)?))
}

/// The wrapper forwards by the lifting signature. A clause family has one
/// when its clauses agree on a name for every position.
fn suggestion(a: &Analysis, n: Node, name: &str, target: &str) -> Result<String, Limit> {
    let system = &a.selection.system;
    let generic = || format!("{name}(…)* = {target}(…)");
    let Some(body) = forward::callee(a, n) else {
        return Ok(generic());
    };
    let patterns = match system.signature(body) {
        Signature::Known(Target::External(ps)) => ps,
        Signature::Known(Target::Equation(_)) => a.program.body(body).parameters,
        Signature::Family(_) | Signature::Absent => return Ok(generic()),
    };
    let ps = a.program.items(patterns);
    if ps.is_empty() {
        return Ok(format!("{name}* = {target}()"));
    }
    let mut args = Vec::new();
    let mut formals = Vec::new();
    for p in ps {
        let PatternKind::Bind(b) = p.kind else {
            return Ok(generic());
        };
        let value = bounded(&word(a, b.name)?);
        if matches!(b.mode, Mode::Collecting) {
            formals.push(format!("*{value}"));
            args.push(format!("{value}*"));
        } else {
            formals.push(value.clone());
            args.push(value);
        }
    }
    Ok(format!(
        "{name}({})* = {target}({})",
        formals.join(", "),
        args.join(", ")
    ))
}

fn alias(a: &Analysis, m: Member, n: Node) -> Result<String, Limit> {
    let name = marked(a, m)?;
    let target = bounded(&forward::reference(a, n)?);
    let proposed = suggestion(a, n, &name, &target)?;
    Ok(lines(
        format!(
            "'{name}' is an alias of '{target}', so it cannot carry the output-spreading marker `*`: calls through an alias are calls of '{target}', and they spread exactly when it is marked."
        ),
        format!(
            "To spread the output of calls to '{name}' itself, declare a marked wrapper: `{proposed}`."
        ),
    ))
}

fn inferred(a: &Analysis, text: &[u16], n: Node, m: Member) -> Result<String, Limit> {
    let name = marked(a, m)?;
    let shown = unmarked(a, text, n)?;
    let prefix = if name == shown {
        format!("`{shown}` is declared with `*`")
    } else {
        format!("`{shown}` is `{name}`, which is declared with `*`")
    };
    Ok(lines(
        format!(
            "{prefix}, and only parameter inference decides whether `{shown}` is called here, which also decides how the later arguments are treated."
        ),
        format!(
            "Write `{shown}(…)` to call it (its result is spread), or `{{ {shown} }}` to read it without arguments as one value."
        ),
    ))
}

fn collecting(a: &Analysis, k: Key) -> Result<(String, String), Limit> {
    let selection = &a.selection;
    let plan = selection.plans.get(k.0).ok_or(Limit::Invariant)?;
    let answer = selection.answer(k).ok_or(Limit::Invariant)?;
    let mut captures = Vec::new();
    let mut second = "the callable".to_owned();
    for p in a.program.items(answer.joined) {
        if let PatternKind::Bind(b) = p.kind
            && matches!(b.mode, Mode::Collecting)
        {
            let mut shown = format!("'*{}'", word(a, b.name)?);
            if let Some(d) = contributor(&a.program, plan, b.name) {
                let callee = forward::reference(a, d.reference)?;
                shown.push_str(&format!(" (needed by '{callee}')"));
                if captures.len() == 1 {
                    second = format!("'{}'", bounded(&callee));
                }
            }
            captures.push(shown);
        }
    }
    if captures.len() < 2 {
        return Ok(("it would place more than one collecting parameter at one pattern level, but a signature may declare at most one collecting parameter per pattern level.".to_owned(),"the callable".to_owned()));
    }
    let mut names = String::new();
    for (i, capture) in captures.iter().enumerate() {
        if i != 0 {
            names.push_str(if captures.len() == 2 {
                " and "
            } else if i.saturating_add(1) == captures.len() {
                ", and "
            } else {
                ", "
            });
        }
        names.push_str(capture);
    }
    let list = bounded(&names);
    Ok((
        format!(
            "it would need the collecting parameters {list} at the same pattern level, but a signature may declare at most one collecting parameter per pattern level."
        ),
        second,
    ))
}

fn signature(a: &Analysis, k: Key, why: Violation) -> Result<(Code, String), Limit> {
    let (reason,source)=match why{
        Violation::Singleton=>("it would contain a sequence pattern with exactly one non-collecting item, which a signature may not declare (KatLang has no one-item sequence value).".to_owned(),"the callable".to_owned()),
        Violation::Repeated(_)=>("it would repeat a parameter name with a collecting binding, which a signature may not declare.".to_owned(),"the callable".to_owned()),
        Violation::Multiple(..)=>collecting(a,k)?,
    };
    let code = if matches!(why, Violation::Singleton) {
        Code::SingletonSequencePattern
    } else {
        Code::InvalidCollectingBinding
    };
    Ok((
        code,
        lines(
            format!("Formula lifting cannot complete this definition's signature: {reason}"),
            format!(
                "Call {source} with explicit arguments, or declare this definition's parameters explicitly."
            ),
        ),
    ))
}

pub(super) fn render(a: &Analysis, text: &[u16], fault: Fault) -> Result<(Code, String), Limit> {
    let alias_code = Code::OutputSpreadMarkerOnAlias;
    let advice = "Declare a marked algorithm with explicit parameters that calls it instead.";
    match fault {
        Fault::Signature(k, why) => signature(a, k, why),
        Fault::Alias(m, n) => Ok((alias_code, alias(a, m, n)?)),
        Fault::Runtime(m) => Ok((
            alias_code,
            lines(
                format!(
                    "'{}' is a runtime-target alias, so it cannot carry the output-spreading marker `*`: the callable it calls is known only at run time, and only a call the front end resolves statically to a marked declaration is spread.",
                    marked(a, m)?
                ),
                advice.to_owned(),
            ),
        )),
        Fault::Link(m) => Ok((
            alias_code,
            lines(
                format!(
                    "'{}' is an `.Algorithm` link, so it cannot carry the output-spreading marker `*`: the algorithm a link calls is known only at run time, and only a call the front end resolves statically to a marked declaration is spread.",
                    marked(a, m)?
                ),
                advice.to_owned(),
            ),
        )),
        Fault::Bare(n, m) => Ok((
            Code::OutputSpreadReferenceNeedsCall,
            inferred(a, text, n, m)?,
        )),
    }
}
