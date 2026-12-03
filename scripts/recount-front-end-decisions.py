"""Recount an emitted FrontEndDecisionCases.lean, optionally writing its unshared timing control.

Decision guards are counted by corpus and Lean function, once per program a block names. The FD-P1 control's
`afterExposureAt` guards are not decisions; they are counted on their own line, by blocks, lines and probes. A second
line counts, by corpus, the control as the coverage baseline's rows do: the programs whose block emits a control guard
beside the detector guard it re-asks, and those pairs whose control answers as at detection.
"""

import argparse
from collections import Counter
from pathlib import Path
import re


CONTROL_GUARD = re.compile(r'#guard afterExposureAt (p\d+)_c(\d+) ("[^"]+") == \.(\w+)')
DETECTOR_GUARD = {"refusedLocalOnly": "promotesIn {} == some false", "resolved": "promotesIn {} == some false",
                  "promoted": "promotesIn {} == some true", "ambiguous": "ambiguousAt {}"}


def has_detector_pair(control, multiplicity, lines):
    """Look up the detector guard and the two emitted sites at the same path over differently printed trees."""
    match = CONTROL_GUARD.fullmatch(control)
    if not match or match[4] not in DETECTOR_GUARD:
        return False
    block, level, name, answer = match.groups()
    detector = DETECTOR_GUARD[answer].format(f"{block}_s{level} {name}")
    if f"#guard {detector}{multiplicity}" not in lines:
        return False

    def tree_body(suffix):
        return next((body for definition, body in zip(lines, lines[1:])
                     if definition == f"def {block}_{suffix} : Expr :="), None)

    detected, classified = tree_body("tree"), tree_body("classified")
    if detected is None or classified is None or detected == classified:
        return False
    site = " : Option (Algorithm × EvalCtx) := treeSite "
    detector_site = f"def {block}_s{level}{site}{block}_tree "
    control_site = f"def {block}_c{level}{site}{block}_classified "
    return any(control_site + line[len(detector_site):] in lines
               for line in lines if line.startswith(detector_site))


def expanded_copy(body, block, member):
    prefix = f"p{block}_"
    # Rename generated definitions and their uses. Identifiers inside strings and comments are data.
    tokens = re.compile(r'"(?:\\.|[^"\\])*"|--[^\n]*|\b' + prefix)
    return tokens.sub(lambda match: f"p{block}m{member}_" if match[0] == prefix else match[0], body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("--expanded", type=Path, help="new scratch Lean file, one block per program")
    args = parser.parse_args()
    source = args.artifact.read_text(encoding="utf-8")
    program_header = re.compile(r"^-- ((?:explorer|spec|sem2b|tutorial|witness)/\S+?): ", re.M)
    first_definition = re.compile(r"^(?!--).*$", re.M)
    tail_start = source.index("/--\nMachine-checked partition count:")
    # A program block's header is followed, after its membership comments, by the block's own definitions. The
    # clause-grouping section (FD-11) also opens comments with a LanguageSpec id; those precede `c<n>_` definitions.
    headers = [header for header in program_header.finditer(source, 0, tail_start)
               if first_definition.search(source, header.end())[0].startswith("def p")]
    tail = source[tail_start:]
    guarded, skipped = tail.split("def skippedProgramIds :", 1)
    id_lines = re.compile(r'^  "([^"]+)",?$', re.M)
    printed_ids = Counter(id_lines.findall(guarded))
    skipped_ids = Counter(id_lines.findall(skipped))
    members_seen = Counter()
    by_corpus = {}
    shared_programs = Counter()
    within_corpus_savings = Counter()
    mixed_blocks = empty_blocks = empty_members = 0
    control_blocks = control_programs = control_lines = refused_lines = 0
    control_probes = Counter()
    refused_probes = Counter()
    controlled_programs = Counter()
    answering_probes = Counter()
    guard_lines = 0
    per_program_lines = 0
    expanded = [source[:headers[0].start()]] if args.expanded else None
    for i, header in enumerate(headers):
        end = headers[i + 1].start() if i + 1 < len(headers) else tail_start
        lines = source[header.start():end].splitlines()
        members = [header[1]]
        first = 1
        if lines[first].startswith("-- the same levels and decisions, "):
            more = int(re.fullmatch(r"-- the same levels and decisions, (\d+) more:", lines[first])[1])
            first += 1
            while lines[first].startswith("--   "):
                members.extend(lines[first][5:].split(", "))
                first += 1
            if len(members) != more + 1:
                raise ValueError(f"{header[1]}: inconsistent block membership")
        decisions = Counter()
        body = []
        block_guards = 0
        block_control = block_refused = block_paired = block_answering = 0
        for line in lines[first:]:
            copies = 1
            if line.startswith("#guard "):
                suffix = re.search(r" -- x(\d+)$", line)
                if suffix:
                    copies = int(suffix[1])
                    line = line[:suffix.start()]
                if line.split()[1] == "afterExposureAt":
                    block_control += copies
                    block_refused += copies * line.endswith("== .refusedLocalOnly")
                    if has_detector_pair(line, suffix[0] if suffix else "", lines):
                        block_paired += copies
                        block_answering += copies * (not line.endswith("== .refusedLocalOnly"))
                else:
                    decisions[line.split()[1]] += copies
                    block_guards += 1
            if expanded is not None:
                body.extend([line] * copies)
        members_seen.update(members)
        guard_lines += block_guards
        if block_control:
            control_blocks += 1
            control_programs += len(members)
            control_lines += sum(1 for line in lines[first:] if line.startswith("#guard afterExposureAt "))
            refused_lines += sum(1 for line in lines[first:] if line.startswith("#guard afterExposureAt ")
                                 and re.sub(r" -- x\d+$", "", line).endswith("== .refusedLocalOnly"))
            for member in members:
                control_probes[member.split("/", 1)[0]] += block_control
                refused_probes[member.split("/", 1)[0]] += block_refused
                controlled_programs[member.split("/", 1)[0]] += block_paired > 0
                answering_probes[member.split("/", 1)[0]] += block_answering
        per_program_lines += block_guards * len(members)
        sizes = Counter(member.split("/", 1)[0] for member in members)
        if len(members) > 1:
            shared_programs.update(sizes)
        for corpus, size in sizes.items():
            within_corpus_savings[corpus] += (size - 1) * block_guards
        mixed_blocks += len(sizes) > 1
        if not block_guards:
            empty_blocks += 1
            empty_members += len(members)
        for j, member in enumerate(members):
            corpus = member.split("/", 1)[0]
            by_corpus.setdefault(corpus, Counter()).update(decisions)
            if expanded is not None:
                expanded.extend([f"-- {member}\n", expanded_copy("\n".join(body), i, j), "\n"])

    if members_seen != printed_ids or any(n != 1 for n in (printed_ids + skipped_ids).values()):
        raise ValueError("Block membership and the guarded/skipped ID lists disagree")
    for corpus, counts in by_corpus.items():
        ids = sum(key.startswith(corpus + "/") for key in printed_ids)
        excluded = sum(key.startswith(corpus + "/") for key in skipped_ids)
        print(f"{corpus} {ids}/{ids + excluded}, {counts.total()} decision guards: {dict(sorted(counts.items()))}")
    print(f"{sum(c.total() for c in by_corpus.values())} decisions, {per_program_lines} lines before block sharing, "
          f"{guard_lines} lines in {len(headers)} blocks, {source.count(chr(10) + '#guard ')} module guards")
    print(f"Programs in shared blocks: {dict(shared_programs)}; mixed-corpus blocks: {mixed_blocks}")
    print(f"Lines saved within each corpus by block sharing: {dict(within_corpus_savings)}")
    print(f"{empty_members} programs in {empty_blocks} blocks without decision guards")
    print(f"FD-P1 control (afterExposureAt): {control_blocks} blocks naming {control_programs} programs, {control_lines} guard lines "
          f"for {control_probes.total()} probes {dict(control_probes)}; refused as local-only: {refused_lines} lines "
          f"for {refused_probes.total()} probes {dict(refused_probes)}")
    print(f"FD-P1 control beside its detector guards: {controlled_programs.total()} controlled programs {dict(controlled_programs)}; "
          f"{answering_probes.total()} probes answering as at detection {dict(answering_probes)}")
    if expanded is not None:
        with args.expanded.open("x", encoding="utf-8", newline="\n") as out:
            out.writelines(expanded)
            out.write(tail)


if __name__ == "__main__":
    main()
