"""Exercise editor data protocols without contacting a running editor or a vault."""
from pathlib import Path
import base64
import gzip
import hashlib
import json
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
NAMES = "00112233445566778899aabbccddeeff"
TYPES = "99887766554433221100aabbccddeeff"


def discovery(compile_one, work, graph):
    keys = ["Demo.Discover.probe_graph"]
    client = """From HoTTM.Infra Require Import TrocqBridge.
Declare ML Module "HoTTM.discovery".
Trocq Map Category.quiver as probe_graph.
"""
    if graph:
        client += """From HoTTM.Infra Require Import TrocqHITTranslation.
Higher Inductive RecordEdge := | src : RecordEdge | dst : RecordEdge; join : src = dst.
"""
        keys.append("Demo.Discover.RecordEdge_HIT.RecordEdge_rect_beta_join")
    client += f"""HoTTMInventory "{NAMES}".
HoTTMTypes "{TYPES}" "{' '.join(keys)}".
Trocq Check Isolation.
"""
    (work / "Demo/Discover.v").write_text(client)
    output = compile_one("Demo/Discover.v")

    def records(token, kind):
        marker = rf"(?m)^HMI {token} {kind} (\d+) ([0-9a-f]{{32}})\n([A-Za-z0-9+/=\n]+)\nEND {token}$"
        [(size, digest, body)] = re.findall(marker, output)
        raw = base64.b64decode(body.replace("\n", ""), validate=True)
        rows = [row.split("\t") for row in raw.decode().splitlines()]
        if len(rows) != int(size) or hashlib.md5(raw).hexdigest() != digest:
            raise ValueError(f"Corrupt {kind} response")
        return rows

    names = records(NAMES, "names")
    types = records(TYPES, "types")
    if not set(keys) <= {row[1] for row in names} or [k for k, t in types if t] != keys:
        raise ValueError("Discovery omitted a graph or its generated computation")
    print(f"Verified {len(names)} completion rows and {len(types)} requested signatures.", flush=True)


def outlines(root, graph):
    sys.path.insert(0, str(ROOT / "tools/mathematical-reference"))
    import collect

    clients = [("Infra/Transfer/Common.v", "Trocq.Common", "Fun.toParam"),
               ("Infra/TrocqBridge.v", "HoTTM.Infra.TrocqBridge", "id_to_param"),
               ("Tests/Trocq/MapLifecycle.v", "HoTTM.Tests.Trocq.MapLifecycle", "cat_graph")]
    if graph:
        clients.append(("Tests/HIT/Walkthrough.v", "HoTTM.HITTests.Walkthrough", "Family_HIT.Family"))
        clients.extend([
            ("Tests/HIT/WordBoundary.v", "HoTTM.HITTests.WordBoundary", "WordBoundary_HIT.WordBoundary_rect_beta_γ"),
            ("Tests/HIT/Recursive.v", "HoTTM.HITTests.Recursive", "Multiple_HIT.Multiple_rect_beta_edge"),
            ("Tests/HIT/Routes.v", "HoTTM.HITTests.Routes", "Routes_HIT.Routes_rect_beta_film"),
            ("Tests/HIT/Branches.v", "HoTTM.HITTests.Branches", "packs"),
            ("Tests/HIT/Decomposition.v", "HoTTM.HITTests.Decomposition", "TableLayer.equality"),
            ("Tests/HIT/PublicSyntax.v", "HoTTM.HITTests.PublicSyntax", "Stretch_HIT.Stretch_rect_beta_line"),
            ("Tests/HIT/DeclaredLevels.v", "HoTTM.HITTests.DeclaredLevels", "small_edge"),
            ("Tests/HIT/Predicative.v", "HoTTM.HITTests.Predicative", "codes"),
            ("Tests/HIT/Mixed.v", "HoTTM.HITTests.Mixed", "Loom_HIT.Loom_rect_beta_thread"),
            ("Mathematics/Arithmetic/IntegerComparison.v", "HoTTM.Mathematics.Arithmetic.IntegerComparison",
             "SignedRing.graph_weakened_to_00"),
            ("Mathematics/Arithmetic/EuclideanDomain.v", "HoTTM.Mathematics.Arithmetic.EuclideanDomain",
             "FormalDivision.result_graph_weakened_to_00"),
        ])
    with tempfile.TemporaryDirectory(prefix="native-outline-") as tmp:
        work = Path(tmp)
        collect.compile_reader(work)
        for src, lib, name in clients:
            output = work / (lib + ".json.gz")
            collect.capture(src, lib, work, None, None, output, native_root=root)
            with gzip.open(output, "rt") as f:
                item = json.load(f)
            declarations = {r[1] for r in item["rows"] if r[0] == "declaration"}
            expected = lib + "." + name
            if expected not in declarations or item["expected_failure"] is not None:
                raise ValueError(f"Missing outline for {expected}")
            if "_weakened_to_" in name:
                expected_count = 36 if name.startswith("SignedRing.") else 37
                if sum("_weakened_to_" in n for n in declarations) != expected_count:
                    raise ValueError(f"Incomplete weakening inventory for {lib}")
            print(f"Regenerated {src} with {len(declarations)} declarations.", flush=True)


if __name__ == "__main__":
    outlines(Path(sys.argv[1]).resolve(strict=True), "--graph" in sys.argv[2:])
