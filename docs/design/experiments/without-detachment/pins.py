"""Lists the tests a forced run failed (the pins whose expected outcome changes) from TRX files.

    python -I pins.py <today.trx | -> <none.trx> [<tiers.trx>] [--classes]

Each test is named by class and method. All theory rows count, including repeated display names. A failure that
also occurs in the supplied baseline is excluded. Use '-' to report raw failures without attribution.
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
        if args[0] != "-" and not failed.keys() <= today.keys():
            raise ValueError(f"Missing baseline for {next(iter(failed.keys() - today.keys()))}")
        excluded = {n for n in failed if n in today and today[n][2] != "Passed"}
        per_method = Counter((v[0], v[1]) for n, v in failed.items() if n not in excluded)
        per_class = Counter(v[0] for n, v in failed.items() if n not in excluded)
        attribution = f"{len(excluded)} also fail today" if args[0] != "-" else "no baseline supplied"
        print(f"== {path}: {len(run)} results, {len(failed)} failed, {attribution}")
        if "--classes" in sys.argv:
            for klass, n in sorted(per_class.items(), key=lambda kv: (-kv[1], kv[0])):
                print(f"  {n:5d}  {klass}")
        else:
            for (klass, method), n in sorted(per_method.items()):
                print(f"  {n:3d}  {klass}.{method}")
    if len(runs) == 2:
        a = {n for n, v in runs[0][1].items() if v[2] != "Passed"}
        b = {n for n, v in runs[1][1].items() if v[2] != "Passed"}
        print(f"== only in {runs[0][0]}: {sorted(a - b)}")
        print(f"== only in {runs[1][0]}: {sorted(b - a)}")


if __name__ == "__main__":
    main()
