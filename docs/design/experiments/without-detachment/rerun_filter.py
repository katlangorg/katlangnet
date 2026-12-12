"""Writes a .runsettings whose test-case filter selects exactly the test METHODS a TRX failed (theory rows run whole).

    python -I rerun_filter.py <failed.trx> <out.runsettings>

Used to attribute a forced run's failures: the same methods are re-run in today's mode (a method that fails there too is
the instrumentation's or the machine's, not the rule's) and under the other rule. A runsettings file carries a filter of
any length, which a command line cannot.
"""
import sys
import xml.etree.ElementTree as ET
from xml.sax.saxutils import escape

NS = {"t": "http://microsoft.com/schemas/VisualStudio/TeamTest/2010"}


def main():
    trx, target = sys.argv[1], sys.argv[2]
    root = ET.parse(trx).getroot()
    methods = {}
    for test in root.iterfind(".//t:UnitTest", NS):
        method = test.find("t:TestMethod", NS)
        methods[test.get("id")] = method.get("className") + "." + method.get("name")
    failed = sorted({methods[r.get("testId")] for r in root.iterfind(".//t:UnitTestResult", NS) if r.get("outcome") != "Passed"})
    expression = "|".join(f"FullyQualifiedName={name}" for name in failed)
    with open(target, "w", encoding="utf-8", newline="\n") as handle:
        handle.write("<RunSettings>\n  <RunConfiguration>\n    <TestCaseFilter>" + escape(expression)
                     + "</TestCaseFilter>\n  </RunConfiguration>\n</RunSettings>\n")
    print(f"{len(failed)} methods")


if __name__ == "__main__":
    main()
