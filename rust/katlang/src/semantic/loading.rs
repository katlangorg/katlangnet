//! Render structured acquisition refusals and preserve [module blame][rule].
//! A foreign offset is never read against the importing file.
//!
//! [rule]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#one-coordinate-space-per-result

use super::{Analysis, Code, Limit, frontend, word};
use crate::{ModuleOrigin, Notice};
use katlang_kernel::{
    graph::Unit,
    lexer::MAX_SOURCE,
    modules::{Issue, source::Source},
    preflight::RAW_DEPTH,
    source::position,
};

fn echo(s: &str, limit: usize, ascii: bool) -> String {
    let mut out = String::new();
    let mut units = s.encode_utf16().take(limit);
    for value in char::decode_utf16(&mut units) {
        let Ok(ch) = value else {
            if let Err(e) = value {
                out.push_str(&format!("\\u{:04X}", e.unpaired_surrogate()));
            }
            continue;
        };
        if ch.is_control()
            || matches!(ch, '\u{2028}' | '\u{2029}')
            || (ascii && !ch.is_ascii())
            || crate::format_chars::FORMAT.partition_point(|x| *x <= u32::from(ch)) % 2 == 1
        {
            for u in ch.encode_utf16(&mut [0; 2]) {
                out.push_str(&format!("\\u{u:04X}"));
            }
        } else {
            out.push(ch);
        }
    }
    if s.encode_utf16().nth(limit).is_some() {
        out.push_str("...");
    }
    out
}

/// The part of a URL that a message shows. The origin of a report keeps
/// the whole URL.
pub(super) fn shown(url: &str) -> String {
    echo(url, 200, true)
}

fn quantity(n: usize, label: &str) -> String {
    let suffix = if n == 1 { "" } else { "s" };
    format!("{n} {label}{suffix}")
}
fn units(n: usize) -> String {
    quantity(n, "UTF-16 code unit")
}

pub(super) fn root(n: usize, max: usize) -> String {
    format!(
        "Program source ({}) exceeds the maximum total source of {}.",
        units(n),
        units(max)
    )
}

fn invalid(s: &Source, url: &str, first: &Notice) -> Result<(Code, String), Limit> {
    let doc = &s.tree;
    let target = shown(url);
    let mut message;
    let code;
    if doc.diagnostics.limits.nesting || doc.diagnostics.limits.structure {
        code = Code::ModuleNestingTooDeep;
        message = format!(
            "load: loading '{target}' at this position would nest module source too deeply to parse safely (cumulative structural budget across the module chain). Move the load closer to the top level of its module, or split the module chain into smaller modules."
        );
    } else if doc.first_reserved.is_some() {
        code = Code::ReservedLoadBinding;
        message = format!("load: cannot load '{target}'.");
    } else {
        code = Code::InvalidLoadedSource;
        let sample = String::from_utf16_lossy(&s.text);
        let prefix = sample
            .trim_start()
            .chars()
            .take(9)
            .collect::<String>()
            .to_ascii_lowercase();
        let about = if ["<!doctype", "<html", "<head", "<body"]
            .iter()
            .any(|p| prefix.starts_with(p))
        {
            "the URL returned HTML instead of KatLang source"
        } else {
            "the downloaded content is not valid KatLang source"
        };
        message = format!(
            "load: cannot load '{target}': {about}. Check that the URL is correct and points directly to a KatLang .kat file."
        );
    }
    if let Some(at) = doc.first_reserved {
        let pos = position(&s.text, at)?;
        message.push_str(&format!(" The module declares `load` at line {}, column {}. The name is reserved for module imports. Rename that declaration and its uses in the module.",pos.line,pos.column));
    }
    let at = first
        .span
        .map(|span| format!(" at line {}, column {}", span.start.line, span.start.column))
        .unwrap_or_default();
    message.push_str(&format!(
        " First error{at}: {}",
        echo(&first.message, 500, false)
    ));
    Ok((code, message))
}

fn syntax(
    a: &Analysis,
    unit: Unit,
    warning: Option<usize>,
    origin: &mut Option<ModuleOrigin>,
) -> Result<(Code, String), Limit> {
    let s = a.modules.source(unit).ok_or(Limit::Invariant)?;
    let url = word(a, s.url)?;
    let raw = if let Some(i) = warning {
        if let Some(d) = s.tree.diagnostics.prefix.get(i) {
            frontend::original(&s.text, &s.tree, d)?
        } else {
            frontend::present(&s.text, &s.tree)?
                .pop()
                .ok_or(Limit::Invariant)?
        }
    } else {
        frontend::original(
            &s.text,
            &s.tree,
            s.tree
                .diagnostics
                .first_error
                .as_ref()
                .ok_or(Limit::Invariant)?,
        )?
    };
    let report = if warning.is_some() {
        (
            raw.code,
            format!("[while loading {}] {}", shown(&url), raw.message),
        )
    } else {
        invalid(s, &url, &raw)?
    };
    *origin = Some(ModuleOrigin {
        url,
        span: raw.span,
        message: Some(raw.message),
    });
    Ok(report)
}

pub(super) fn render(
    a: &Analysis,
    issue: Issue,
    origin: &mut Option<ModuleOrigin>,
) -> Result<(Code, String), Limit> {
    Ok(match issue {
        Issue::Runtime => (
            Code::InvalidLoadDirective,
            "load not allowed in runtime expression.".to_owned(),
        ),
        Issue::Arity => (
            Code::InvalidLoadDirective,
            "load requires exactly 1 argument (a URL string literal).".to_owned(),
        ),
        Issue::NonLiteral => (
            Code::InvalidLoadDirective,
            "load URL must be a literal (non-dynamic).".to_owned(),
        ),
        Issue::Target => (
            Code::InvalidLoadUrl,
            "load: the target has no admission in the supplied module table.".to_owned(),
        ),
        Issue::Cycle(url) => (
            Code::LoadCycle,
            format!("load cycle detected: {}", word(a, url)?),
        ),
        Issue::Fetch(url, detail) => (
            Code::LoadFetchFailed,
            format!(
                "load: failed to fetch '{}': {}",
                word(a, url)?,
                echo(&word(a, detail)?, 500, false)
            ),
        ),
        Issue::Depth(url, max) => (
            Code::ModuleImportDepthExceeded,
            format!(
                "load: importing '{}' would reach depth {}, over the maximum of {}.",
                word(a, url)?,
                max.saturating_add(1),
                quantity(max, "nested module level")
            ),
        ),
        Issue::Count(url, max) => (
            Code::ModuleCountExceeded,
            format!(
                "load: loading '{}' would be module download {}, over the maximum of {}.",
                word(a, url)?,
                max.saturating_add(1),
                quantity(max, "module download")
            ),
        ),
        Issue::Nested(url) => (
            Code::ModuleNestingTooDeep,
            format!(
                "load: loading '{}' at this position would nest module content deeper than the cumulative structural depth limit of {}. Move the load closer to the top level of its module, or split the module chain into smaller modules.",
                word(a, url)?,
                quantity(RAW_DEPTH, "level")
            ),
        ),
        Issue::Length(url, actual) => (
            Code::SourceLengthExceeded,
            format!(
                "load: source from '{}' is {}, over the maximum of {}.",
                word(a, url)?,
                units(actual),
                units(MAX_SOURCE)
            ),
        ),
        Issue::Aggregate(url, n, total, max, cached) => {
            let name = word(a, url)?;
            let action = if cached {
                format!(
                    "splicing the already loaded '{name}' again ({} of distinct resolved module source)",
                    units(n)
                )
            } else {
                format!("loading '{name}' ({})", units(n))
            };
            (
                Code::AggregateSourceLengthExceeded,
                format!(
                    "load: {action} would bring total source to {}, over the maximum of {}.",
                    units(total),
                    units(max)
                ),
            )
        }
        Issue::Invalid(unit) => syntax(a, unit, None, origin)?,
        Issue::Warning(unit, i) => syntax(a, unit, Some(i), origin)?,
    })
}
