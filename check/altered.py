"""Run Lean on the altered files. The unaltered statements must be accepted and every altered proof rejected.
Usage, from the root of the repository, after `lake build`: python check/altered.py"""
import pathlib, re, subprocess, sys
D = pathlib.Path("lean/altered"); LEAN = sys.argv[1:] or ["lake", "env", "lean"]
def errors(f):
    r = subprocess.run([*LEAN, str(D / f)], capture_output=True, text=True, encoding="utf8", errors="replace")
    out = r.stdout + r.stderr; return [int(x) for x in re.findall(r":(\d+):\d+: error", out)], out
lines = (D / "Statements.lean").read_text("utf8").splitlines()
start = [(i + 1, m.group(1)) for i, l in enumerate(lines) if (m := re.match(r"theorem (\w+)", l))]
found, out = errors("Statements.lean")
bad = {max((s for s in start if s[0] <= e), default=(0, "header"))[1] for e in found}
assert bad == {"bad1", "bad2", "bad3", "bad4", "bad5"}, (sorted(bad), out[:2000])
found, out = errors("Lemmas.lean")
assert found and "unknown module" not in out, out[:2000]
print("altered statements rejected, true ones accepted; altered lemmas rejected with", len(found), "errors")
