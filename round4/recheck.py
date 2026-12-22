"""Run in lean/ with lake env python -X utf8 ../round4/recheck.py."""
import concurrent.futures as cf
import datetime, hashlib, os, re, subprocess, tempfile, zipfile
from pathlib import Path

here = Path(__file__).resolve().parent
base = here.parent / "lean"
arc = here.parent / "PST-Lean4-第三轮.zip"
digest = lambda b: hashlib.sha256(b).hexdigest()
print("Start", datetime.datetime.now().astimezone().isoformat(), flush=True)
if not __debug__:
    raise ValueError("Please run without -O")
assert Path.cwd().resolve() == base
assert digest(arc.read_bytes()) == "bf4e82ebabf23e0960b44054a4be3bfb1e94908122dee7376fc0c527623adb9e"
print("Archive", arc.name, digest(arc.read_bytes()))
paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
deps = [p for p in paths if (base/".lake/packages") in p.parents]
assert len(deps) == 9
with tempfile.TemporaryDirectory(prefix="recheck-", dir=here) as folder:
    tmp = Path(folder)
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=os.pathsep.join(map(str,[tmp,*deps])))
    env.pop("LEAN_SRC_PATH",None)
    def run(*cmd):
        p = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        if p.stdout.strip():
            print(p.stdout.strip(),flush=True)
        if p.returncode or 'warning:' in p.stdout:
            raise RuntimeError(f"Failed {cmd} ({p.returncode})")
    with zipfile.ZipFile(arc) as z:
        pairs = re.findall(r"^([0-9A-F]{64})  (\S+)$", z.read("lean/verification.txt").decode().replace("\r",""), re.M)
        assert len(pairs) == 38
        for expected, name in pairs:
            raw = z.read("lean/"+name)
            assert digest(raw).upper()==expected and (base/name).read_bytes()==raw
            if name.endswith(".lean") or name=="lean-toolchain":
                path = (tmp / name).resolve()
                assert tmp in path.parents
                path.parent.mkdir(exist_ok=True,parents=True)
                path.write_bytes(raw)
    print("All 38 recorded hashes matched. Only 9 external package directories on LEAN_PATH besides new build.",flush=True)
    run("lean","--version")
    files = [*tmp.glob("PST/*.lean"),tmp/"PST.lean",tmp/"Paper.lean"]
    modules = {".".join(p.relative_to(tmp).with_suffix("").parts):p.relative_to(tmp) for p in files}
    needed = {n:set(re.findall(r"^import ((?:PST|Paper)[\w.]*)", (tmp/f).read_text(encoding="utf-8"),re.M))
              for n,f in modules.items()}
    assert len(modules)==32
    def compile_one(n):
        file = modules[n]
        run("lean", "-o", str(file.with_suffix(".olean")),str(file))
        print("Checked",n,flush=True)
    done=set()
    with cf.ThreadPoolExecutor(max_workers=3) as executor:
        while len(done)<len(needed):
            ready=sorted(n for n,ds in needed.items() if n not in done and ds<=done)
            if not ready:
                raise RuntimeError("Unresolved dependencies")
            list(executor.map(compile_one, ready))
            done.update(ready)
    print("PASS 32 mathematical modules via direct Lean elaboration from the archive.",flush=True)
    run("lean","Audit.lean")
    run("lean","--run","Replay.lean")
    extra = here/"Specification.lean"
    source = extra.read_bytes()
    (tmp/extra.name).write_bytes(source)
    print("Supplement",extra.name,digest(source),flush=True)
    run("lean",extra.name)
    print("PASS specification and non-vacuity checks",datetime.datetime.now().astimezone().isoformat())
