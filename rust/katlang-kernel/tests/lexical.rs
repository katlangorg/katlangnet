//! Native lexer observations beyond the portable [case format](../../../conformance/README.md).

#![allow(
    clippy::indexing_slicing,
    clippy::panic,
    reason = "assertions on exact token counts and spans"
)]

use katlang_kernel::{
    decimal::{Refusal, equal},
    diagnostics::{Fault, Issue, Severity},
    lexer::{self, Kind, MAX_NOTICES, MAX_SOURCE, Payload, Tokens},
    unicode,
};

fn scan(text: &str) -> Tokens {
    lexer::tokenize(&text.encode_utf16().collect::<Vec<_>>(), MAX_NOTICES)
}

#[test]
fn words_are_ordinal_and_one_unit_at_a_time() {
    let output = scan("ā９ _ǅ Ⅰ e\u{301} 𐐀\u{2028}open Meta meta load True true ©");
    let t = &output.items;
    assert_eq!(t.len(), 14);
    assert!(matches!(t[0].kind, Kind::Identifier));
    assert_eq!(t[0].span.end.0, 2);
    assert!(matches!(t[1].kind, Kind::Identifier));
    assert!(matches!(t[2].kind, Kind::Bad));
    assert!(matches!(t[3].kind, Kind::Identifier));
    assert!(matches!(t[4].kind, Kind::Bad));
    assert!(matches!(t[5].kind, Kind::Bad));
    assert_eq!(t[5].span.end.0 - t[5].span.start.0, 2);
    assert!(matches!(t[6].kind, Kind::KeywordOpen));
    assert_eq!(t[6].line.0, 1);
    for token in &t[7..=10] {
        assert!(matches!(token.kind, Kind::Identifier));
    }
    assert!(matches!(t[11].kind, Kind::KeywordTrue));
    assert!(matches!(t[12].kind, Kind::Bad));
    assert!(matches!(t[13].kind, Kind::EndOfFile));
    assert_eq!(output.diagnostics.errors, 4);
}

#[test]
fn zero_column_gap_breaks_attachment() {
    for (text, attached, line, col, offset) in [
        ("-2", true, 1, 2, 1),
        ("-\r2", false, 1, 2, 2),
        ("-\r\n2", false, 2, 1, 3),
        ("-\n2", false, 2, 1, 2),
        ("-\u{2028}2", false, 1, 3, 2),
    ] {
        let t = scan(text).items;
        assert_eq!(lexer::attached(&t[0], &t[1]), attached, "{text:?}");
        assert_eq!(
            (t[1].line.0, t[1].column.0, t[1].span.start.0),
            (line, col, offset)
        );
        assert_eq!(t[2].span.start.0, t[2].span.end.0);
    }
}

#[test]
fn raw_runs_preserve_provenance_and_stop_at_physical_boundaries() {
    let output = scan("# unmatched '\"\r'#{\"}'\n\"x{1}#\"\n\"lost\nA = 'tail");
    let t = &output.items;
    assert_eq!(t.len(), 8);
    assert!(matches!(t[0].kind, Kind::Comment));
    assert!(matches!(t[1].kind, Kind::StringLiteral));
    assert_eq!(t[1].line.0, 1);
    assert!(t[1].fault.is_none());
    assert!(matches!(t[2].fault, Some(Fault::UnsupportedInterpolation)));
    assert!(matches!(t[3].fault, Some(Fault::UnsupportedDouble)));
    assert!(matches!(t[4].kind, Kind::Identifier));
    assert!(matches!(t[6].fault, Some(Fault::Unterminated)));
    assert_eq!(output.diagnostics.errors, 3);
    assert!(output.diagnostics.blocked());
}

#[test]
fn lower_boundary_retains_unpaired_units() {
    let out = lexer::tokenize(
        &[0xd800, 13, 0xdc00, 10, 39, 0xd801, 39, 0xd834, 0xdd1e],
        MAX_NOTICES,
    );
    assert_eq!(out.diagnostics.errors, 3);
    assert_eq!(out.items.len(), 5);
    assert!(matches!(out.items[2].payload,Payload::Content(s) if (s.start.0,s.end.0)==(5,6)));
    assert_eq!(out.items[3].span.end.0, 9);
    assert_eq!(out.items[4].column.0, 6);
}

#[test]
fn decimal_rollback_and_exact_rounding() {
    for (literal, coefficient, quantum) in [
        ("1__2.3_4e-0_1", 1234, 6173),
        ("1.0", 10, 6175),
        ("1", 1, 6176),
        ("1e6144", 10u128.pow(33), 12287),
        ("0e999999999999", 0, 12287),
        ("0.00e-7000", 0, 0),
        ("6e-6177", 1, 0),
        ("15e-6177", 2, 0),
        ("25e-6177", 2, 0),
        ("25.000001e-6177", 3, 0),
        (
            "0.99999999999999999999999999999999995",
            10u128.pow(33),
            6143,
        ),
        (
            "9.9999999999999999999999999999999994e6144",
            10u128.pow(34) - 1,
            12287,
        ),
    ] {
        let out = scan(literal);
        assert_eq!(out.items.len(), 2, "{literal}");
        assert!(!out.diagnostics.blocked(), "{literal}");
        let d = out.numbers[0];
        assert_eq!(
            (d.coefficient, d.quantum),
            (coefficient, quantum),
            "{literal}"
        );
    }
    for (literal, reason) in [
        ("１.1", 0),
        ("1e+９", 0),
        ("1e6145", 1),
        ("9.9999999999999999999999999999999996e6144", 1),
        ("5e-6177", 2),
        ("5.0e-6177", 2),
        ("0.00_5_0e-6_174", 2),
        ("1e-90000", 2),
        // Q-56 applies even when the exponent cannot fit a machine word.
        ("1.0e-999999999", 2),
        ("1e-1000000000", 2),
        ("1.0e-1000000000", 2),
        ("1.01e-999999991__2", 2),
    ] {
        let out = scan(literal);
        assert_eq!(out.items.len(), 2);
        assert_eq!(out.numbers[0].coefficient, 0);
        let got = match out.items[0].fault {
            Some(Fault::Number(Refusal::InvalidDigit)) => 0,
            Some(Fault::Number(Refusal::Overflow)) => 1,
            Some(Fault::Number(Refusal::Underflow)) => 2,
            _ => panic!("missing diagnostic for {literal}"),
        };
        assert_eq!(got, reason);
    }
    let out = scan("12___ 3. 4e+ 5E2 6__0");
    let lengths: Vec<_> = out
        .items
        .iter()
        .map(|t| t.span.end.0 - t.span.start.0)
        .collect();
    assert_eq!(lengths, [2, 3, 1, 1, 1, 1, 1, 1, 2, 4, 0]);
    let values = scan("1 1.0 0 0e-6144 1.01").numbers;
    assert!(equal(values[0], values[1]));
    assert!(equal(values[2], values[3]));
    assert!(!equal(values[1], values[4]));
}

#[test]
fn source_and_prefix_budgets_are_independent() {
    for n in [4095, 4096, 4097, MAX_SOURCE - 1, MAX_SOURCE] {
        let out = lexer::tokenize(&vec![65; n], MAX_NOTICES);
        assert!(!out.diagnostics.blocked());
        assert_eq!(out.items.len(), 2);
        assert_eq!(out.items[0].span.end.0, n);
    }
    let long = lexer::tokenize(&vec![65; MAX_SOURCE + 1], MAX_NOTICES);
    assert!(long.items.is_empty());
    assert!(matches!(long.diagnostics.prefix[0].issue,Issue::SourceLength(n) if n==MAX_SOURCE+1));
    assert!(long.diagnostics.prefix[0].location.is_none());
    for capacity in [0, 1, 999, 1000, 1001] {
        let out = lexer::tokenize(&[0; 1001], capacity);
        assert_eq!(out.diagnostics.prefix.len(), capacity.min(1000));
        assert_eq!(out.diagnostics.errors, 1001);
        assert!(out.diagnostics.blocked());
        assert!(matches!(out.diagnostics.dropped, Some(Severity::Error)));
        assert_eq!(out.items.len(), 1002);
    }
}

#[test]
fn every_unit_has_disjoint_identifier_and_digit_starts() {
    for u in 0u16..=u16::MAX {
        assert!(!unicode::start(u) || !unicode::digit(u));
        if (0xd800..=0xdfff).contains(&u) {
            assert!(!unicode::start(u) && !unicode::digit(u));
        }
    }
}

/// Test data comes from the independently pinned .NET runtime.
#[test]
#[ignore = "the differential driver supplies the exhaustive .NET unit table"]
fn compare_all_units() {
    let path = std::env::var_os("KATLANG_UNIT_TABLE").expect("path to the .NET reference table");
    let table = std::fs::read(path).expect("reference table");
    assert_eq!(table.len(), 65_536);
    for u in 0u16..=u16::MAX {
        let v = table[usize::from(u)];
        assert_eq!(unicode::start(u), v & 1 != 0, "letter U+{u:04X}");
        assert_eq!(unicode::digit(u), v & 2 != 0, "digit U+{u:04X}");
        let single = lexer::tokenize(&[u], 1);
        assert_eq!(single.items.len() == 1, v & 4 != 0, "space U+{u:04X}");
    }
}

#[test]
fn scalar_boundaries_have_distinct_unit_and_byte_positions() {
    use katlang_kernel::source::{Offset, byte_offset};
    let text = "aé\r\n\u{301}中😀\u{10ffff}!";
    let units: Vec<_> = text.encode_utf16().collect();
    for (byte, _) in text.char_indices().chain([(text.len(), '\0')]) {
        let n = text[..byte].encode_utf16().count();
        assert_eq!(byte_offset(&units, Offset(n)).map(|b| b.0), Some(byte));
    }
    for n in [7, 9, 12] {
        assert!(byte_offset(&units, Offset(n)).is_none());
    }
    for malformed in [[0xd800, 65], [0xdfff, 0xd800], [65, 0xdbff]] {
        assert!(byte_offset(&malformed, Offset(2)).is_none());
    }
}
