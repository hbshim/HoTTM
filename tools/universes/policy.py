"""Deterministic budgets. See docs/universe-audit.md for calibration and review."""
from collections import defaultdict
import hashlib

# New warning/failure, relative growth floors, absolute growth caps, pooled drift.
# Relative review starts at +25%, failure at +50%. Caps also cover large incumbents.
LIMITS = {
    "levels":          ((64, 256), (16, 64), (128, 512), (512, 2048)),
    "constraints":     ((96, 384), (24, 96), (192, 768), (768, 3072)),
    "interface":       ((32, 128), (8, 32), (64, 256), (256, 1024)),
    "body_only":       ((32, 256), (16, 64), (128, 512), (512, 2048)),
    "constraint_only": ((4, 16), (2, 8), (8, 32), (32, 128)),
    "type_entries":    ((256, 1024), (64, 256), (512, 2048), (2048, 8192)),
    "body_entries":    ((2048, 16384), (512, 4096), (4096, 32768), (16384, 131072)),
}
HEADER = "HoTTM universe costs v1\tRocq 9.1.1\tkind\t" + "\t".join(LIMITS)


def candidate(path, reason, sources, rows):
    if not reason or len(reason.strip()) < 12 or len(reason.splitlines()) != 1:
        raise ValueError("Supply a single-line --reason explaining the mathematical or build change")
    groups = defaultdict(list)
    for name, row in sorted(rows.items()):
        library = row["library"]
        counts = ["-" if row[m] is None else str(row[m]) for m in LIMITS]
        groups[library].append("\t".join([name[len(library)+1:], row["kind"], *counts]))
    lines = [HEADER, reason.strip()]
    for lib in sorted(sources):
        lines.append("@" + lib)
        lines.extend(groups[lib])
    payload = ("\n".join(lines) + "\n").encode()
    # A candidate must be a new file. Only human review replaces the tracked baseline.
    with path.open("xb") as out:
        out.write(hashlib.sha256(payload).hexdigest().encode() + b"\n" + payload)


def baseline(path):
    digest, _, payload = path.read_bytes().partition(b"\n")
    if digest.decode() != hashlib.sha256(payload).hexdigest():
        raise ValueError(f"Edited or truncated baseline {path}. Generate a separate, reasoned candidate.")
    header, reason, *lines = payload.decode().splitlines()
    if header != HEADER or len(reason.strip()) < 12:
        raise ValueError(f"Unknown baseline format or missing reason in {path}")
    libraries, rows = set(), {}
    for line in lines:
        if line.startswith("@"):
            library = line[1:]
            if library in libraries:
                raise ValueError(f"Duplicate library {library}")
            libraries.add(library)
        else:
            suffix, kind, *counts = line.split("\t")
            name = library + "." + suffix
            if name in rows:
                raise ValueError(f"Duplicate declaration {name}")
            row = dict(zip(LIMITS, (None if x == "-" else int(x) for x in counts), strict=True))
            rows[name] = dict(row, kind=kind)
    if not libraries or not rows:
        raise ValueError("Empty baseline")
    return libraries, rows, digest.decode()


def severity(before, after, limits):
    new, floors, caps, _ = limits
    for i, status in ((1, "fail"), (0, "review")):
        if before is None:
            if after >= new[i]:
                return status
        else:
            delta = after - before
            if delta >= caps[i] or (delta >= floors[i] and delta * (4, 2)[i] >= before):
                return status


def compare(previous, current):
    findings, changes = [], {}
    drift = dict.fromkeys(LIMITS, 0)
    for name in sorted(previous.keys() | current.keys()):
        old, row = previous.get(name), current.get(name)
        if not row:
            changes[name] = {"removed": True}
            continue
        change = {} if old else {"new": True}
        if old and old["kind"] != row["kind"]:
            change["kind"] = [old["kind"], row["kind"]]
            findings.append(dict(name=name, metric="kind", before=old["kind"], after=row["kind"],
                                 status="fail" if old["kind"] == "transparent" else "review"))
        for metric, limits in LIMITS.items():
            before, after = old[metric] if old else None, row[metric]
            if before == after:
                continue
            change[metric] = [before, after]
            if after is None:
                continue
            drift[metric] += max(0, after - (before or 0))
            status = severity(before, after, limits)
            if status:
                findings.append(dict(name=name, metric=metric, before=before, after=after, status=status))
        if change:
            changes[name] = change
    for metric, total in drift.items():
        warn, fail = LIMITS[metric][-1]
        if total >= warn:
            findings.append(dict(name="*growth*", metric=metric, before=0, after=total,
                                 status="fail" if total >= fail else "review"))
    findings.sort(key=lambda f: (f["status"], f["name"], f["metric"]))
    return dict(findings=findings, changes=changes, positive_drift=drift)


def distribution(rows):
    out = {}
    for metric in LIMITS:
        values = sorted(r[metric] for r in rows.values() if r[metric] is not None)
        out[metric] = {"count": len(values), "total": sum(values)}
        for p in (50, 95, 99, 100):
            out[metric][f"p{p}"] = values[round((len(values) - 1) * p / 100)] if values else None
    return out
