//! [Raw diagnostics][law]. Keep location and presentation separate. Only
//! retained reports request text. No expression is evaluated for a name.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/evaluator-and-hosting.md#bounded-diagnostic-lists

use super::render::{bindings, bound, operand};
use crate::{DiagnosticCode as Code, diagnostic::name, format_chars::FORMAT};
use katlang_kernel::{
    decimal::Refusal,
    diagnostics::{Fault, Problem},
    lexer::Kind,
    raw::{Document, Form},
    source::{Limit, Span},
};

pub(super) fn lexical(text: &[u16], fault: Fault, span: Span) -> Result<(Code, String), Limit> {
    Ok(match fault {
        Fault::Character => {
            if let Some(&[unit @ 0xD800..=0xDFFF]) = text.get(span.start.0..span.end.0) {
                return Ok((
                    Code::UnexpectedCharacter,
                    format!(
                        "Unexpected character: U+{unit:04X} (an unpaired surrogate code unit)."
                    ),
                ));
            }
            let item = name(text, span)?;
            let ch = item.chars().next().ok_or(Limit::Invariant)?;
            let cp = u32::from(ch);
            let detail = if ch == '!' {
                "'!'. Use 'not' for logical negation".to_owned()
            } else if ch.is_control() {
                format!("U+{cp:04X} (a control character)")
            } else if FORMAT.partition_point(|edge| *edge <= cp) % 2 == 1 {
                format!("U+{cp:04X} (an invisible format character)")
            } else {
                format!("'{ch}'")
            };
            (
                Code::UnexpectedCharacter,
                format!("Unexpected character: {detail}."),
            )
        }
        Fault::UnsupportedDouble => (
            Code::UnsupportedDoubleQuotedString,
            "Double-quoted strings are not supported. Write text in single quotes: \
             'text'."
                .into(),
        ),
        Fault::UnsupportedInterpolation => (
            Code::UnsupportedDoubleQuotedString,
            "Double-quoted strings and string interpolation are not supported. Write \
             text in single quotes and give each value as a separate item: 'Total', x."
                .into(),
        ),
        Fault::Unterminated => (
            Code::UnterminatedStringLiteral,
            "Unterminated string literal.".into(),
        ),
        Fault::Number(Refusal::Overflow) => (
            Code::NumberLiteralTooLarge,
            "Number literal is too large.".into(),
        ),
        Fault::Number(Refusal::Underflow) => (
            Code::InvalidNumberLiteral,
            "Number literal is too small to represent as a nonzero value.".into(),
        ),
        Fault::Number(Refusal::InvalidDigit) => (
            Code::InvalidNumberLiteral,
            "Number literal is not a valid KatLang number: only the ASCII digits 0-9 \
             are recognized (with an optional fraction and a lowercase 'e' exponent)."
                .into(),
        ),
    })
}

pub(super) fn describe(kind: Kind, article: bool) -> &'static str {
    match kind {
        Kind::Number => {
            if article {
                "a number"
            } else {
                "number"
            }
        }
        Kind::Identifier => {
            if article {
                "a name"
            } else {
                "name"
            }
        }
        Kind::StringLiteral => {
            if article {
                "a string"
            } else {
                "string"
            }
        }
        Kind::Plus => "'+'",
        Kind::Minus => "'-'",
        Kind::Star => "'*'",
        Kind::Slash => "'/'",
        Kind::Caret => "'^'",
        Kind::LessThan => "'<'",
        Kind::GreaterThan => "'>'",
        Kind::LessEqual => "'<='",
        Kind::GreaterEqual => "'>='",
        Kind::EqualEqual => "'=='",
        Kind::BangEqual => "'!='",
        Kind::KeywordDiv => "'div'",
        Kind::KeywordMod => "'mod'",
        Kind::KeywordAnd => "'and'",
        Kind::KeywordOr => "'or'",
        Kind::KeywordXor => "'xor'",
        Kind::KeywordNot => "'not'",
        Kind::KeywordPublic => "'public'",
        Kind::KeywordOpen => "'open'",
        Kind::KeywordTrue => "'true'",
        Kind::KeywordFalse => "'false'",
        Kind::LParen => "'('",
        Kind::RParen => "')'",
        Kind::LBrace => "'{'",
        Kind::RBrace => "'}'",
        Kind::LBracket => "'['",
        Kind::RBracket => "']'",
        Kind::Comma => "','",
        Kind::Semicolon => "';'",
        Kind::Equals => "'='",
        Kind::Colon => "':'",
        Kind::Dot => "'.'",
        Kind::Tilde => "'~'",
        Kind::Comment => {
            if article {
                "a comment"
            } else {
                "comment"
            }
        }
        Kind::EndOfFile => "end of input",
        Kind::Bad => {
            if article {
                "an unrecognized character"
            } else {
                "unrecognized character"
            }
        }
    }
}

fn category(form: Form) -> &'static str {
    match form {
        Form::Number(_) | Form::Placeholder => "num",
        Form::Text { .. } => "stringLiteral",
        Form::Boolean(_) => "boolLiteral",
        Form::Unary(..) => "unary",
        Form::Binary(..) => "binary",
        Form::Comparison(..) => "comparison",
        Form::Select(..) => "index",
        Form::Empty => "empty sequence",
        Form::Spread(..) => "spread",
        Form::List(_) => "listLiteral",
        Form::Resolve(_) | Form::Load => "resolve",
        Form::Block(_) => "algorithmExpr",
        Form::Capture(_) => "capture",
        Form::Call(..) => "call",
        Form::Dot { .. } => "dotCall",
        Form::Grace(..) => "grace",
    }
}

fn output_head(text: &[u16], site: Span, clause: bool) -> Result<String, Limit> {
    let n = bound(text, site)?;
    if clause {
        Ok(format!("{n}(…)*"))
    } else {
        Ok(format!("{n}*"))
    }
}

pub(super) fn syntax(
    text: &[u16],
    doc: &Document,
    problem: Problem,
) -> Result<(Code, super::Message), Limit> {
    let (code, message): (Code, String) = match problem {
        Problem::SplitEquals => (
            Code::UnexpectedToken,
            "Unexpected '='. A declaration head cannot be assembled across a physical \
             newline. Keep `Name =` together, or keep a clause head's name and '(' \
             together and its closing ')' and '=' together. A pattern list inside \
             already-open parentheses and the body after '=' may span lines; \
             deconstruction targets and '=' must share a line."
                .into(),
        ),
        Problem::SameLineEquals => (
            Code::UnexpectedToken,
            "Unexpected '='. '=' only ends a declaration head written at the start of \
             a row (`Name =`, `Name(pattern) =`, or `x, y =`), so it cannot appear \
             inside an expression. To compare values, use '=='."
                .into(),
        ),
        Problem::MissingProduct => (
            Code::UnexpectedToken,
            "Expected an expression after '*'. A `*` that ends its line separated from \
             its left operand is multiplication and needs a right operand; attach it \
             (`A*`) to spread instead."
                .into(),
        ),
        Problem::MissingMember => (
            Code::UnexpectedToken,
            "Expected property name after '.'.".into(),
        ),
        Problem::Unseparated => (
            Code::UnseparatedSameLineItem,
            "Unexpected item after a closed expression on the same line. Add ',' to \
             separate slots, add an operator to continue the expression, or start a \
             declaration on a new line."
                .into(),
        ),
        Problem::UnseparatedPattern => (
            Code::UnseparatedSameLineItem,
            "Unexpected item after a parameter pattern on the same line. Add ',' to \
             separate the patterns of a parameter list."
                .into(),
        ),
        Problem::Semicolon => (
            Code::UnsupportedSemicolon,
            "Semicolon is not supported as an expression separator. Use ',' between \
             expressions on one line (a new line separates them where the context \
             allows it), or parentheses for one sequence value."
                .into(),
        ),
        Problem::RetiredColon => (
            Code::RetiredColonSelection,
            "':' selection is not KatLang syntax. Select with postfix brackets on the \
             receiver's line: write 'Pair[0]' for 'Pair:0', 'Grid[0][1]' for \
             'Grid:0:1', and 'Data()[0]' for 'Data():0'."
                .into(),
        ),
        Problem::InitialColon => (
            Code::RetiredColonSelection,
            "Unexpected ':'. ':' selection is not KatLang syntax: select with postfix \
             brackets on the receiver's line, as in 'Pair[0]'."
                .into(),
        ),
        Problem::DetachedMinus => (
            Code::UnexpectedToken,
            "Unary '-' must be directly attached to its operand: write '-2' for \
             negation. Binary subtraction needs a preceding left operand."
                .into(),
        ),
        Problem::MisplacedNot => (
            Code::UnexpectedToken,
            "Unexpected 'not'. `not` binds less tightly than the comparison, \
             arithmetic, and power operators (comparisons > not > and > xor > or), so \
             it cannot begin an operand here. Parenthesize the negation, as in `2 ^ \
             (not x)` or `a == (not b)`."
                .into(),
        ),
        Problem::CollectInExpression => (
            Code::InvalidCollectMarker,
            "Prefix `*` is the collect marker and is valid only in binding patterns \
             (explicit parameter lists and assignment deconstruction)."
                .into(),
        ),
        Problem::MissingCollectName => (
            Code::InvalidCollectMarker,
            "The collect marker `*` must be followed by a binding name, as in \
             `*items`."
                .into(),
        ),
        Problem::MisplacedSpread => (
            Code::MisplacedSpread,
            "A spread expression contributes items to the surrounding item supply and \
             cannot be used as a scalar operand. Spread the whole expression instead, \
             e.g. `(A + B)*`."
                .into(),
        ),
        Problem::ContinuedSpread => (
            Code::MisplacedSpread,
            "The `*` ending an earlier line is separated from its left operand, so it \
             is multiplication that continued onto this line, making this spread \
             expression its right operand. A spread cannot be a scalar operand. For \
             separate spread rows, attach the marker to its operand (`A*`). For \
             multiplication, remove the right operand's spread marker (`A * B`); the \
             operands may be on different lines."
                .into(),
        ),
        Problem::DetachedNegativePattern => (
            Code::UnexpectedToken,
            "A negative pattern's '-' must be directly attached to its number: write \
             '-2'."
                .into(),
        ),
        Problem::InvalidGrace => (
            Code::InvalidGraceMarker,
            "Grace `~` can only be applied to a parameter or name occurrence.".into(),
        ),
        Problem::GraceInHead => (
            Code::InvalidGraceMarker,
            "Grace is not allowed in clause-head patterns.".into(),
        ),
        Problem::GraceOnCollector => (
            Code::InvalidGraceMarker,
            "Collecting bindings cannot use `~` reordering.".into(),
        ),
        Problem::GraceOnProperty => (
            Code::InvalidGraceMarker,
            "Grace operator cannot be applied to property names.".into(),
        ),
        Problem::InvalidMeta => (
            Code::InvalidMetaParameter,
            "`meta` may modify only a plain, fixed parameter name written once at the \
             top level of an ordinary parameter list."
                .into(),
        ),
        Problem::SingletonPattern => (
            Code::SingletonSequencePattern,
            "A sequence pattern with exactly one non-collecting item is invalid: \
             KatLang has no one-item sequence value. Bind the whole value with a plain \
             name, or use the list pattern `[x]` for a one-element list."
                .into(),
        ),
        Problem::MultipleCollectors => (
            Code::InvalidCollectingBinding,
            "Only one collecting binding is allowed per pattern level.".into(),
        ),
        Problem::RepeatedCollectorName => (
            Code::InvalidCollectingBinding,
            "Repeated parameter names cannot include collecting bindings.".into(),
        ),
        Problem::ReservedLoad => (
            Code::ReservedLoadBinding,
            "`load` is reserved for module imports. Choose another name.".into(),
        ),
        Problem::DeclarationInGroup => (
            Code::DeclarationInParentheses,
            "A property declaration is not allowed inside parentheses. Use a `{ ... }` \
             block for a scoped algorithm."
                .into(),
        ),
        Problem::OpenInGroup => (
            Code::DeclarationInParentheses,
            "An 'open' declaration is not allowed inside parentheses. Use a `{ ... }` \
             block for a scoped algorithm."
                .into(),
        ),
        Problem::MultipleAssignmentCollectors => (
            Code::InvalidCollectingBinding,
            "A deconstruction binding pattern may contain at most one collecting \
             binding (`*name`)."
                .into(),
        ),
        Problem::DuplicateOpen => (
            Code::InvalidOpenDeclaration,
            "Only one 'open' declaration is allowed per algorithm.".into(),
        ),
        Problem::LateOpen => (
            Code::InvalidOpenDeclaration,
            "'open' declaration must appear before any properties or output \
             expressions."
                .into(),
        ),
        Problem::PublicOpen => (
            Code::InvalidOpenDeclaration,
            "'public' cannot be applied to open declarations.".into(),
        ),
        Problem::ExpressionOpen => (
            Code::InvalidOpenDeclaration,
            "'open' is a declaration and cannot be used in expression position.".into(),
        ),
        Problem::MissingOpenTarget => (
            Code::InvalidOpenTargetList,
            "Expected an open target after 'open' on the same physical line.".into(),
        ),
        Problem::MissingOpenItem => (
            Code::InvalidOpenTargetList,
            "Expected an open target after ','.".into(),
        ),
        Problem::OpenSemicolon => (
            Code::InvalidOpenTargetList,
            "Open target lists use ',' separators, not ';'. Write `open A, B` to open \
             multiple targets."
                .into(),
        ),
        Problem::UnseparatedOpen => (
            Code::InvalidOpenTargetList,
            "Expected ',' between open targets. Open targets are separated by commas.".into(),
        ),
        Problem::CapturedOpen => (
            Code::BadOpenForm,
            "Invalid open form: a parenthesized group is a captured value, not an \
             algorithm. Open the algorithm directly (open M) or use a `{ ... }` block."
                .into(),
        ),
        Problem::GraceOpen => (
            Code::BadOpenForm,
            "Invalid open form: 'grace' is not allowed in open declarations.".into(),
        ),
        Problem::Nesting => (
            Code::NestingTooDeep,
            "Nesting is too deep for the parser to process safely. Reduce the depth of \
             nested parentheses, brackets, braces, calls, operators, or patterns."
                .into(),
        ),
        Problem::Chain => (
            Code::ExpressionChainTooDeep,
            "Expression operator or postfix chain is too deep for the frontend to \
             process safely. Break the expression into named intermediate properties."
                .into(),
        ),
        Problem::DetachedCollect(s) => (
            Code::InvalidCollectMarker,
            format!(
                "The collect marker `*` must be directly attached to its binding name: \
             write `*{0}`.",
                name(text, s)?
            ),
        ),
        Problem::RepeatedCollect(s) => (
            Code::InvalidCollectMarker,
            format!(
                "A collecting binding uses exactly one collect marker: write `*{0}`.",
                name(text, s)?
            ),
        ),
        Problem::SpreadInPattern(s) => (
            Code::InvalidCollectMarker,
            format!(
                "Postfix `*` is the spread marker and is not valid in a binding pattern. \
             Write `*{0}` to declare a collecting binding.",
                name(text, s)?
            ),
        ),
        Problem::DetachedGrace(s) => (
            Code::InvalidGraceMarker,
            format!(
                "The Grace marker `~` must be directly attached to the name it decorates: \
             write `~{0}` or `{0}~`.",
                name(text, s)?
            ),
        ),
        Problem::Duplicate(s) => (
            Code::DuplicateProperty,
            format!("Property '{0}' is already defined.", name(text, s)?),
        ),
        Problem::DuplicateBranch(s) => (
            Code::DuplicateBranchPattern,
            format!(
                "Duplicate branch pattern for conditional algorithm '{0}'.",
                name(text, s)?
            ),
        ),
        Problem::Visibility(s) => (
            Code::ClauseVisibilityMismatch,
            format!(
                "All clauses of '{0}' must use the same public modifier. Either mark every \
             clause public or none of them.",
                name(text, s)?
            ),
        ),
        Problem::CallOpen(s) => (
            Code::BadOpenForm,
            format!(
                "Invalid open form: call-like dotCall '.{0}(...)' is not allowed in open \
             declarations.",
                name(text, s)?
            ),
        ),
        Problem::MixedMarkers(s) => (
            Code::MixedOutputSpreadMarkers,
            format!(
                "Some clauses of '{}' carry the output-spreading marker `*` and others do \
             not. The marker belongs to the whole family: write it on every clause or \
             on none.",
                bound(text, s)?
            ),
        ),
        Problem::MarkedTarget(s) => (
            Code::OutputSpreadMarkerOnDeconstructionTarget,
            format!(
                "A deconstruction target cannot carry the output-spreading marker `*` \
             ('{}*'): deconstruction binds values, and only a callable declaration is \
             marked. Remove the `*`.",
                bound(text, s)?
            ),
        ),
        Problem::MarkedModule(s) => (
            Code::OutputSpreadMarkerOnAlias,
            format!(
                "'{}' holds a loaded module, so it cannot carry the output-spreading \
             marker `*`: a module is one declaration, shared by every holder of its \
             URL. Mark the module's own declarations instead.",
                bound(text, s)?
            ),
        ),
        Problem::Expected(want, found) => (
            Code::UnexpectedToken,
            format!(
                "Expected {} but found {}.",
                describe(want, true),
                describe(found, true)
            ),
        ),
        Problem::Unexpected(found) => (
            Code::UnexpectedToken,
            format!("Unexpected {}.", describe(found, false)),
        ),
        Problem::UnexpectedPattern(found) => (
            Code::UnexpectedToken,
            format!("Unexpected {} in a pattern.", describe(found, false)),
        ),
        Problem::StrayCloser(found) => {
            let open = if matches!(found, Kind::RParen) {
                '('
            } else if matches!(found, Kind::RBracket) {
                '['
            } else {
                '{'
            };
            (
                Code::UnexpectedToken,
                format!(
                    "Unexpected {} at the top level. There is no open '{open}' for it to \
             close.",
                    describe(found, false)
                ),
            )
        }
        Problem::ReservedBoolean(value) => (
            Code::UnexpectedToken,
            format!(
                "{} is the reserved Boolean literal, not a name: it cannot be declared as \
             a property, clause, or parameter, and it cannot be shadowed.",
                describe(value, false)
            ),
        ),
        Problem::MissingOperand { after, same_line } => {
            let why = if same_line {
                "A declaration head never continues an expression."
            } else {
                "The next line begins a declaration, which never continues an expression."
            };
            (
                Code::UnexpectedToken,
                format!(
                    "Expected an expression after {}. {why}",
                    describe(after, true)
                ),
            )
        }
        Problem::DeclarationMember { same_line } => {
            let message = if same_line {
                "Expected property name after '.'. A declaration head cannot be a dot \
             member."
            } else {
                "Expected property name after '.'. The next line begins a declaration, \
             which never continues an expression."
            };
            (Code::UnexpectedToken, message.into())
        }
        Problem::DetachedSpread(node) => {
            // A quoted operand is the one message payload that can
            // contain arbitrary source units in a low-level parse.
            let prefix = "The spread marker `*` must be directly attached to the expression it \
             spreads: write `";
            let suffix = "*` (a detached `*` followed on its line by something it cannot multiply \
             is not multiplication either).";
            let units = prefix
                .encode_utf16()
                .chain(operand(text, doc, node)?)
                .chain(suffix.encode_utf16())
                .collect();
            return Ok((Code::InvalidSpreadMarker, super::Message::Units(units)));
        }
        Problem::MissingNegativeNumber => (
            Code::UnexpectedToken,
            "Expected number after '-' in pattern.".into(),
        ),
        Problem::FamilyMeta(s) => (
            Code::InvalidMetaParameter,
            format!(
                "`meta` may modify only a plain, fixed parameter name written once at the \
             top level of an ordinary parameter list. A clause family cannot declare \
             it ('{}').",
                name(text, s)?
            ),
        ),
        Problem::DirectCollector(s) => (
            Code::InvalidCollectingBinding,
            format!(
                "Clause family '{}' has one fixed call arity, so a collecting binding \
             cannot stand directly among its call arguments. Collect inside a list \
             pattern `[head, *rest]` or a sequence pattern `(head, *rest)`, or gather \
             the arguments in an ordinary single-clause definition.",
                name(text, s)?
            ),
        ),
        Problem::DetachedOutput { name: s, clause } => {
            let anchor = if clause { "closing ')'" } else { "name" };
            (
                Code::DetachedOutputSpreadMarker,
                format!(
                    "The output-spreading marker `*` must be directly attached to the \
             declaration's {anchor}: write `{} = …`.",
                    output_head(text, s, clause)?
                ),
            )
        }
        Problem::RepeatedOutput { name: s, clause } => (
            Code::RepeatedOutputSpreadMarker,
            format!(
                "A declaration takes exactly one output-spreading marker: write `{} = …`.",
                output_head(text, s, clause)?
            ),
        ),
        Problem::BranchArity {
            name: s,
            reference,
            expected,
            branch,
            actual,
            output,
        } => {
            let label = if reference == 0 {
                "first branch".into()
            } else {
                format!("branch {}", reference.saturating_add(1))
            };
            let (code, kind, which) = if output {
                (Code::BranchOutputArityMismatch, "output", "output ")
            } else {
                (Code::BranchArityMismatch, "pattern", "")
            };
            let n = name(text, s)?;
            let index = branch.saturating_add(1);
            (
                code,
                format!(
                    "All branches of conditional algorithm '{n}' must have the same top-level \
             {kind} arity. Expected {expected} (from {label}), but branch {index} has \
             {which}arity {actual}."
                ),
            )
        }
        Problem::Unreachable {
            name: s,
            parameters,
            line,
        } => {
            let n = bound(text, s)?;
            let binders = bindings(text, doc, parameters)?;
            (
                Code::UnreachableClauseAfterCatchAll,
                format!(
                    "This clause is unreachable because the earlier '{n}({binders})' clause on \
             line {line} matches every argument."
                ),
            )
        }
        Problem::AssignmentCount {
            targets,
            fixed,
            collects,
            actual,
        } => {
            let n = bindings(text, doc, targets)?;
            let at_least = if collects { "at least " } else { "" };
            let item = if fixed == 1 { "item" } else { "items" };
            (
                Code::DeconstructionCountMismatch,
                format!(
                    "Assignment pattern `{n}` requires {at_least}{fixed} {item}, but the \
             right-hand side provides exactly {actual}."
                ),
            )
        }
        Problem::BadOpen(node) => {
            let form = doc.tree.nodes.get(node.0).ok_or(Limit::Invariant)?.form;
            (
                Code::BadOpenForm,
                format!(
                    "Invalid open form: '{}' is not allowed in open declarations.",
                    category(form)
                ),
            )
        }
        Problem::MissingOutput => (
            Code::ExplicitParametersRequireOutput,
            "This algorithm declares explicit parameters but does not define an \
             output. Remove the algorithm parameters if it is only a container, \
             declare parameters on the relevant property instead, or define an \
             algorithm output."
                .into(),
        ),
        Problem::Structure => (
            Code::AstDepthLimitExceeded,
            "Program structure is too deep to process safely: the structural AST depth \
             limit of 640 nodes was exceeded. Reduce how deeply parentheses, brackets, \
             braces, calls, operators, and patterns nest inside one expression, or \
             split the program into smaller named properties."
                .into(),
        ),
    };
    Ok((code, super::Message::Text(message)))
}
