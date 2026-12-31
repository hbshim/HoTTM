"""Audit a complete, already-built native HoTTM tree using Rocq 9.1.1."""
import argparse
from collections import defaultdict, deque
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

from native import TESTS, build_plugin, inventory, scan
from policy import baseline, candidate, compare, distribution


def origin(name, row, sources):
    leaf = name.split(".")[-1]
    source = sources[row["library"]]
    if "line" in row:
        source += f"#L{row['line']}"
    elif "source_owner" in row:
        source += f"#L{row['owner_line']} via {row['source_owner'].split('.')[-1]}"
    if row.get("glob_kind") == "proj":
        return source + " (projection)"
    if "_HIT." in name or "_beta_" in leaf:
        return source + " (HIT or computation rule)"
    if leaf == "pred" or leaf.endswith(("_pred", "_completion")):
        return source + " (field family)"
    if leaf.endswith(("_rect", "_rec", "_ind", "_sind")):
        return source + " (eliminator)"
    return source


def downstream(rows):
    # Sum only the references carried by the immediate users. Each level
    # entry is charged once. Transitive reachability is a separate question.
    consumers = defaultdict(lambda: defaultdict(int))
    for name, row in rows.items():
        for edge in row["edges"]:
            consumers[edge["head"]][name] += edge["entries"]
    return consumers


def resolve(rows, suffix):
    if suffix in rows:
        return suffix
    matches = [name for name in rows if name.endswith("." + suffix)]
    if len(matches) != 1:
        raise ValueError(f"Expected one match for {suffix}, found {len(matches)}. Use a qualified name.")
    return matches[0]


def propagation(name, rows, consumers, client):
    # Breadth first, including references without their own universe vector.
    # Paths witness dependency, not attribution of a client's entire cost.
    parent = {name: None}
    queue = deque([name])
    while queue:
        current = queue.popleft()
        for user in sorted(consumers.get(current, {})):
            if user not in parent:
                parent[user] = current
                queue.append(user)
    print(f"{len(parent)-1} reachable clients through visible terms")
    if client:
        target = resolve(rows, client)
        if target not in parent:
            raise ValueError(f"No visible dependency from {target} to {name}")
        route = []
        while target is not None:
            route.append(f"{target} ({rows[target]['levels']})")
            target = parent[target]
        print("  " + " -> ".join(reversed(route)))


def trace(name, rows, sources, consumers, changes, limit):
    seen = set()
    while name in rows and name not in seen and len(seen) < limit:
        row = rows[name]
        seen.add(name)
        print(f"  {name} [{origin(name, row, sources)}]  levels={row['levels']} "
              f"type={row['interface']} body-only={row['body_only']} constraints={row['constraints']}")
        users = consumers.get(name, {})
        if users:
            user = min(users, key=lambda u: (-users[u], u))
            print(f"    {len(users)} direct clients, {sum(users.values())} entries, largest {user} ({users[user]})")
        edges = [e for e in row["edges"] if e["head"] not in seen and e["entries"]]
        if not edges:
            break
        # A changed dependency takes priority on a regression. Otherwise follow
        # the largest exclusive contribution, breaking ties by entry count.
        edges.sort(key=lambda e: (e["head"] not in changes, -(e["exclusive"] or 0),
                                  -e["entries"], e["head"], e["side"]))
        for edge in edges[:2]:
            print(f"    {edge['side']} <- {edge['head']}  {edge['entries']} entries, "
                  f"{edge['uses']} uses/{edge['distinct']} instances, {edge['exclusive']} exclusive levels")
        name = edges[0]["head"]


def summary(rows, sources, comparison, top, explain, client):
    clients = downstream(rows)
    totals = {n: sum(u.values()) for n, u in clients.items()}
    print(f"Rocq 9.1.1 | {len(sources)} libraries | {len(rows)} declarations | "
          f"{sum(r['kind']=='opaque' for r in rows.values())} opaque proofs excluded from body counts")
    for title, costs in (("parameters", {n: r["levels"] for n, r in rows.items()}),
                         ("body entries", {n: r["body_entries"] or 0 for n, r in rows.items()}),
                         ("entries in direct clients", totals)):
        if not top:
            break
        print(f"Highest {title}")
        for name in sorted(costs, key=lambda n: (-costs[n], n))[:top]:
            print(f"  {costs[name]:>10}  {name}")
    for finding in comparison["findings"][:12]:
        before = finding["before"] if finding["before"] is not None else "new"
        print(f"{finding['status']} {finding['name']} {finding['metric']} {before} -> {finding['after']}")
        if finding["name"] == "*growth*":
            metric = finding["metric"]
            increments = []
            for name, delta in comparison["changes"].items():
                if metric in delta:
                    a, b = delta[metric]
                    if b and b > (a or 0):
                        increments.append((b - (a or 0), name))
            for cost, name in sorted(increments, reverse=True)[:3]:
                print(f"  +{cost} {name}")
    if len(comparison["findings"]) > 12:
        print("  Use --json for all findings.")
    if explain:
        name = resolve(rows, explain)
        propagation(name, rows, clients, client)
        trace(name, rows, sources, clients, comparison["changes"], 8)
    else:
        first = next((f["name"] for f in comparison["findings"] if f["name"] in rows), None)
        if first:
            trace(first, rows, sources, clients, comparison["changes"], 4)
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, default=TESTS / "baseline.tsv")
    parser.add_argument("--candidate", type=Path, help="write a new baseline candidate and stop")
    parser.add_argument("--reason", help="why the proposed costs should be accepted")
    parser.add_argument("--json", type=Path, default=os.environ.get("HOTTM_UNIVERSE_JSON"),
                        help="full deterministic report, including all direct edges")
    parser.add_argument("--explain", metavar="NAME", help="trace contributors to a unique qualified suffix")
    parser.add_argument("--client", metavar="NAME", help="show a shortest downstream path from --explain")
    parser.add_argument("--top", type=int, default=3)
    args = parser.parse_args()
    if bool(args.reason) != bool(args.candidate) or (args.candidate and (args.json or args.explain)):
        parser.error("--candidate requires --reason and is separate from comparison")
    if args.client and not args.explain:
        parser.error("--client requires --explain")
    if args.top < 0:
        parser.error("--top must be nonnegative")
    if args.json and args.json.resolve() in {args.baseline.resolve(), (TESTS / "baseline.tsv").resolve()}:
        parser.error("The report cannot overwrite a baseline")
    start = time.monotonic()
    if "version 9.1.1\n" not in subprocess.check_output(["rocq", "--version"], text=True):
        raise ValueError("Use the project's pinned Rocq 9.1.1 environment")
    build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
    prefix = Path(os.environ["TROCQ_PREFIX"])
    sources, info = inventory(build, prefix)
    if not args.candidate:
        libraries, previous, digest = baseline(args.baseline)
        missing = libraries - sources.keys()
        if missing:
            raise ValueError(f"Missing baseline libraries {sorted(missing)}. Check the build or review removals.")
    with tempfile.TemporaryDirectory(prefix="hottm-universes-") as tmp:
        work = Path(tmp)
        build_plugin(work, "hottm-costs", TESTS / "costs.mlg")
        loaded = time.monotonic()
        rows = scan(work, build, sources, info)
        scanned = time.monotonic()
    if args.candidate:
        candidate(args.candidate, args.reason, sources, rows)
        print(f"Wrote {len(rows)} declarations for review. No comparison performed.")
        return 0
    result = compare(previous, rows)
    totals = summary(rows, sources, result, args.top, args.explain, args.client)
    if args.json:
        with args.json.open("w") as out:
            json.dump(dict(schema=1, rocq="9.1.1", baseline=digest, libraries=sources,
                           declarations=rows, distribution=distribution(rows), direct_client_entries=totals,
                           **result), out, sort_keys=True, separators=(",", ":"))
            out.write("\n")
    errors = sum(f["status"] == "fail" for f in result["findings"])
    print(f"{len(result['changes'])} changes, {errors} failures, {len(result['findings'])-errors} for review. "
          f"Prepare {loaded-start:.2f}s, scan {scanned-loaded:.2f}s, total {time.monotonic()-start:.2f}s.")
    return int(bool(errors))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Universe audit unavailable: {error}")
