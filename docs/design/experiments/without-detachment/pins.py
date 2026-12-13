"""Lists the tests a forced run failed (the pins whose expected outcome changes) from TRX files.

    python -I pins.py <today.trx | -> <forced.trx> [<forced.trx> ...] [--classes] [--partial-baseline]

Each test is named by class and method. All theory rows count, including repeated display names. A failure that
also occurs in the supplied baseline is excluded. Use '-' to report raw failures without attribution. With
--partial-baseline the baseline is a re-run of the failing methods only (reproduce.ps1 -FullPins): a failure whose
row the re-run does not name is counted as unattributed instead of stopping. Consecutive forced runs are compared
(the failures only one of them has).
"""
import sys
import xml.etree.ElementTree as ET
from collections import Counter

NS = {"t": "http://microsoft.com/schemas/VisualStudio/TeamTest/2010"}


def outcomes(path):
    if path == "-":
        return {}
    root = ET.parse(path).getroot()
    names = {}
    for test in root.iterfind(".//t:UnitTest", NS):
        method = test.find("t:TestMethod", NS)
        names[test.get("id")] = (method.get("className").split(".")[-1], method.get("name"))
    result = {}
    occurrences = Counter()
    for r in root.iterfind(".//t:UnitTestResult", NS):
        klass, method = names[r.get("testId")]
        test_name = r.get("testName")
        row = (klass, method, r.get("outcome"))
        if row[2] not in ("Passed", "Failed"):
            raise ValueError(f"Unexecuted or incomplete test in {path}: {test_name}")
        # A display name can cover several theory rows. Their order in the TRX is arbitrary.
        if occurrences[test_name] and result[test_name, 1] != row:
            raise ValueError(f"Ambiguous duplicate display name in {path}: {test_name}")
        occurrences[test_name] += 1
        result[test_name, occurrences[test_name]] = row
    if not result:
        raise ValueError(f"No test results in {path}")
    return result


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    today = outcomes(args[0])
    runs = [(path, outcomes(path)) for path in args[1:]]
    for path, run in runs:
        failed = {n: v for n, v in run.items() if v[2] != "Passed"}
        unattributed = failed.keys() - today.keys() if args[0] != "-" else set()
        if unattributed and "--partial-baseline" not in sys.argv:
            raise ValueError(f"Missing baseline for {next(iter(unattributed))}")
        excluded = {n for n in failed if n in today and today[n][2] != "Passed"}
        per_method = Counter((v[0], v[1]) for n, v in failed.items() if n not in excluded)
        per_class = Counter(v[0] for n, v in failed.items() if n not in excluded)
        attribution = (f"{len(excluded)} also fail today, {len(unattributed)} without a baseline row"
                       if args[0] != "-" else "no baseline supplied")
        print(f"== {path}: {len(run)} results, {len(failed)} failed, {attribution}")
        if "--classes" in sys.argv:
            for klass, n in sorted(per_class.items(), key=lambda kv: (-kv[1], kv[0])):
                print(f"  {n:5d}  {klass}")
        else:
            for (klass, method), n in sorted(per_method.items()):
                print(f"  {n:3d}  {klass}.{method}")
    for (first, a_run), (second, b_run) in zip(runs, runs[1:]):
        baseline_failed = {n for n, v in today.items() if v[2] != "Passed"}
        a = {n for n, v in a_run.items() if v[2] != "Passed"} - baseline_failed
        b = {n for n, v in b_run.items() if v[2] != "Passed"} - baseline_failed
        print(f"== only in {first}: {sorted(a - b)}")
        print(f"== only in {second}: {sorted(b - a)}")


if __name__ == "__main__":
    main()
