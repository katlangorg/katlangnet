"""Audit the recorded operation and the later query on the bound tree."""
from Corpus import require
from Decisions import same


def check(part, stats, nodes):
    """Use the graph ids already compared by Identities. Clause graphs
    can refer to an expression first seen in the enclosing operation."""
    if part["graph"] is None:
        same("names suppressed", None, part["names"])
        same("lookup suppressed", None, part["lookup"])
        stats["suppressed"] += 1
        return
    for term in part["graph"]:
        if term[0] in ("Resolve", "Param", "Dot"):
            nodes[term[1]] = term
    names = [entry for entry in part["names"] if entry[0] != "Body"]
    uses = {n[1] for n in names if n[0] == "Name"}
    for record, actual in zip(names, part["lookup"], strict=True):
        tag = actual[0]
        same("lookup kind", record[0], tag)
        if tag == "Open":
            _, raw, final, missed = actual
            for edge in (raw, final):
                require(edge[0] in {"Pending", "Invalid", "Parameter", "Missing",
                                     "Private", "Provider"}, ("unknown open", edge))
            if missed is None:
                same("published provider", record[1], final[1] if final[0] == "Provider" else None)
            else:
                alias, receiver, target, member = missed
                same("failed open", ["Invalid"], final)
                same("recovered alias", alias, record[1])
                require(receiver != alias, ("circular recovery", missed))
                same("missed step", ["Dot", member], [nodes[target][0], nodes[target][3]])
                stats["open after recovery"] += 1
            stats["open " + raw[0] + " to " + final[0]] += 1
            continue
        _, site, spelling, *rest = actual
        same("lookup site", record[1], site)
        node = nodes[site]
        same("lookup name", node[3], spelling)
        if tag == "Name":
            mode, hit = rest
            require(node[0] in ("Resolve", "Param"), ("name", node))
            if mode in ("Selected", "Inserted"):
                same("names selected", record[2], hit)
                if mode == "Inserted":
                    same("inserted binding", "Parameter", hit[0])
            elif mode in ("Recovered", "Published"):
                require(hit in (["Pending"], ["Present"]), ("unsettled name", actual))
                require(record[2][0] not in ("Pending", "Present", "Unused"),
                        ("incomplete bound-tree query", record))
            else:
                same("query mode", "Directive", mode)
                same("reserved directive", "load", spelling)
                same("directive signature", ["Property", "Prelude", "load"], record[2])
            stats[mode + " " + hit[0]] += 1
            continue
        same("dot edge", "Member", tag)
        same("dot expression", "Dot", node[0])
        route, fallback = rest
        kind = route[0]
        if kind in ("Extension", "Intrinsic"):
            miss = route[1]
            require(miss in ("Always", "Conditional"), ("miss", route))
            intrinsic = spelling in ("string", "Algorithm", "Invoke", "Arguments")
            same("intrinsic", intrinsic, kind == "Intrinsic")
            if intrinsic:
                same("intrinsic name", spelling, route[2])
        else:
            require(kind in ("Property", "Pending", "Failure", "BranchOnly"), ("route", route))
            miss = None if kind == "Pending" else "Never"
        same("dot miss", node[7], miss)
        same("fallback use", miss in ("Conditional", "Always"), fallback in uses)
        if kind == "Property":
            same("names member", record[2], route)
        elif miss != "Conditional":
            same("no declared member", None, record[2])
        stats["dot " + kind + " " + str(miss)] += 1
