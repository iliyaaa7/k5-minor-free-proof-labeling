"""Compile the Wagner dependency closure against prebuilt mathlib."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys

IMPORT = re.compile(r"^(?:(?:public|meta) )*import (\S+)", re.MULTILINE)


def module_sources(*roots):
    """Collect the local dependency graph and the mathlib package roots."""
    graph = {}
    cached_roots = set()

    def visit(mod):
        if mod.startswith("Mathlib."):
            cached_roots.add(mod)
            return
        if mod in graph:
            return
        source = Path(*mod.split(".")).with_suffix(".lean")
        if not source.is_file():
            return
        imports = IMPORT.findall(source.read_text(encoding="utf-8"))
        graph[mod] = source, imports
        for dependency in imports:
            visit(dependency)

    for root in roots:
        visit(root)
        if root not in graph:
            raise FileNotFoundError(f"{root}.lean")
    return graph, cached_roots


def compile_modules(graph):
    output = Path(".wagner-bridge-build").resolve()
    output.mkdir(exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join((str(output), env["LEAN_PATH"]))
    done = set()

    def build(item):
        mod, (source, _) = item
        target = output / source.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(
            ["lean", "-o", str(target), str(source)],
            env=env,
            capture_output=True,
            text=True,
        )
        return mod, result

    with ThreadPoolExecutor(max_workers=6) as executor:
        while len(done) < len(graph):
            ready = [
                (mod, details)
                for mod, details in graph.items()
                if mod not in done
                and all(dep not in graph or dep in done for dep in details[1])
            ]
            if not ready:
                raise RuntimeError("unexpected cycle in Lean imports")
            for mod, result in executor.map(build, ready):
                print(mod, flush=True)
                if mod in {"WagnerExistence", "WagnerObstructionSource", "ContourInterlacement",
                           "EulerTreeIntervals", "TriangleClosure", "UnifiedK5"} or result.returncode:
                    print(result.stdout + result.stderr, end="", flush=True)
                result.check_returncode()
                if "sorryAx" in result.stdout:
                    raise RuntimeError(f"{mod} depends on sorryAx")
                if mod == "UnifiedK5":
                    match = re.search(
                        r"'K5Audit\.Local\.logarithmicK5PLS' depends on axioms: \[([^]]*)\]",
                        result.stdout,
                    )
                    allowed = {"propext", "Classical.choice", "Quot.sound"}
                    if not match or not set(match.group(1).split(", ")) <= allowed:
                        raise RuntimeError("The final theorem failed the axiom audit")
                done.add(mod)
    print(f"Built {len(done)} Lean modules successfully.", flush=True)


if __name__ == "__main__":
    args = set(sys.argv[1:])
    if not args <= {"--cache", "--unified"}:
        sys.exit("Usage: verify.py [--cache] [--unified]")
    roots = ["WagnerObstructionSource", "ContourInterlacement"]
    if "--unified" in args:
        roots += ["UnifiedK5", "RotationDegree"]
    graph, cache = module_sources(*roots)
    if "--cache" in args:
        subprocess.run(["lake", "exe", "cache", "get", *sorted(cache)], check=True)
    else:
        compile_modules(graph)
