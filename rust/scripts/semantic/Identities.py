"""Verify the occurrence correspondence in both directions before comparing fields."""
from collections import Counter
from Corpus import require

EXPRESSIONS = {"Num", "String", "Bool", "Empty", "Param", "Resolve", "Unary", "Binary",
               "Comparison", "Select", "Spread", "Block", "Capture", "Call", "Dot", "Grace", "Native"}
OTHER = {"Sequence", "Unpack", "Pattern", "ListPattern", "SequencePattern", "NumberPattern",
         "TextPattern", "BooleanPattern", "Link", "Property", "Family", "Alias", "Branch", "Builtin"}


class Partition:
    """IDs in each observer are ordinals of the first encounter within one program.

    Distinguish a back reference from a definition. Binder origins and
    written declarations may be mentioned before their defining nodes.
    The reference may give one of the `renewed` IDs a further one.
    """

    def __init__(self, kind, stats, renewed=()):
        self.kind = kind
        self.stats = stats
        self.forward = {}
        self.reverse = {}
        self.renewed = set(renewed)

    def pair(self, left, right, mode="either"):
        self.stats[self.kind + "/uses"] += 1
        require(type(left) is type(right) is int, (self.kind, left, right))
        if left in self.forward:
            require(mode != "define", (self.kind, "duplicate definition", left))
            require(self.forward[left] == right, (self.kind, "split", left, right))
            self.stats[self.kind + "/reuse"] += 1
            return
        require(mode != "repeat", (self.kind, "dangling reference", left))
        if right in self.reverse and right in self.renewed:
            require(left == len(self.forward),
                    (self.kind, "noncanonical first encounter", left, right))
            self.forward[left] = right
            self.stats[self.kind + "/renewed"] += 1
            return
        require(right not in self.reverse, (self.kind, "merge", left, right))
        require(left == len(self.forward) and right == len(self.reverse),
                (self.kind, "noncanonical first encounter", left, right))
        self.forward[left] = right
        self.reverse[right] = left
        self.stats[self.kind + "/classes"] += 1

    def optional(self, left, right):
        if left is None or right is None:
            require(left is right, (self.kind, "missing identity"))
        else:
            self.pair(left, right)


def graph(label, left, right, lasting, stats):
    """Every reading numbers its instances and expressions anew. The other
    IDs last, because a later clause can hold the same objects again."""
    declaration, binder, group = lasting
    instance, expr = Partition("instance", stats), Partition("expression", stats)
    require(len(left) == len(right), (label, "size", len(left), len(right)))
    for i, (x, y) in enumerate(zip(left, right, strict=True)):
        kind = x[0]
        require(kind == y[0] and len(x) == len(y), (label, i, kind, y[0]))
        if kind == "Identity":
            instance.pair(x[1], y[1], "define")
            declaration.optional(x[2], y[2])
            declaration.optional(x[3], y[3])
        elif kind == "SameInstance":
            instance.pair(x[1], y[1], "repeat")
        elif kind == "Bind":
            for column in (-2, -1):
                binder.pair(x[column], y[column])
                x[column] = binder.forward[x[column]]
        elif kind == "User":
            group.optional(x[4], y[4])
        elif kind == "SameExpression":
            expr.pair(x[1], y[1], "repeat")
        elif kind == "List":
            # A sequence of list-pattern children ends in an optional
            # origin span. An expression ends in an item count.
            require(type(x[3]) == type(y[3]), ("list role", i))
            if type(x[3]) is int:
                expr.pair(x[1], y[1], "define")
        elif kind in EXPRESSIONS:
            expr.pair(x[1], y[1], "define")
        elif kind not in OTHER:
            raise ValueError(f"Unknown observation {kind}")


def systems(left, right, stats):
    for a, b in zip(left, right, strict=True):
        targets = Partition("dependency", stats)
        for equation, model in zip(a["equations"], b["equations"], strict=True):
            for x, y in zip(equation["reads"], model["reads"], strict=True):
                targets.pair(x["id"], y["id"])


def check(left, right, totals):
    """Compare the program and then each clause that joined it.

    The lifting signature of a clause family belongs to its declaration.
    The kernel derives it once. The reference derives it again for each
    clause that it loads, and those binders get new records. No other
    binder may have two records.
    """
    stats = Counter()
    lasting = [Partition(kind, stats) for kind in ("declaration", "binder", "group")]
    graph("graph", left["graph"], right["graph"], lasting, stats)
    systems(left["systems"], right["systems"], stats)
    lasting[1].renewed = set(right["families"])
    for i, (a, b) in enumerate(zip(left["selections"], right["selections"], strict=True)):
        if a["graph"] is not None and b["graph"] is not None:
            graph(f"selection {i} graph", a["graph"], b["graph"], lasting, stats)
        systems(a["systems"], b["systems"], stats)
    totals.update(stats)


def controls():
    for left, right, renewed, reason in [
        ([0, 0], [0, 1], (), "split"), ([0, 1], [0, 0], (), "merge"),
        ([1], [1], (), "noncanonical first encounter"),
        ([0, 1], [0, 0], (0,), None), ([0, 0], [0, 1], (0, 1), "split"),
        ([0, 1, 2], [0, 1, 1], (0,), "merge"), ([0, 1, 0], [0, 0, 1], (0,), "split"),
        ([0, 2], [0, 0], (0,), "noncanonical first encounter"),
    ]:
        table = Partition("control", Counter(), renewed)
        found = None
        try:
            for a, b in zip(left, right, strict=True):
                table.pair(a, b)
        except ValueError as exc:
            found = str(exc)
        require(found is None if reason is None else found is not None and reason in found,
                ("identity control", left, right, renewed, found))
