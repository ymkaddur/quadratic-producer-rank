"""Build the entire checked-out project in WSL with one existing, pinned package cache."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import tomllib

PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
TC = "leanprover/lean4:v4.33.1"
MODULE = "PaidPageAcquisition"


def verify(project, evidence, cache):
    config=(project/"lakefile.toml").read_text()
    settings=tomllib.loads(config)
    packages=cache/".lake/packages"
    lock=json.loads((cache/"lake-manifest.json").read_text(encoding="utf-8-sig"))
    if evidence.exists() or settings["require"][0]["rev"]!=PIN or MODULE not in settings["defaultTargets"]:
        raise ValueError("Expected fresh evidence and pinned default targets")
    if any((p/"lean-toolchain").read_text().strip()!=TC for p in (cache,project)):
        raise ValueError("Toolchain mismatch")
    for entry in lock["packages"]:
        rev=subprocess.check_output(["git","-C",packages/entry["name"],"rev-parse","HEAD"],text=True).strip()
        if rev!=entry["rev"] or (entry["name"]=="mathlib" and rev!=PIN):
            raise ValueError("Unexpected cached revision")
        if entry["name"]=="mathlib":
            entry["scope"],entry["inputRev"]="",PIN
    lock["name"]=settings["name"]
    source=(project/(MODULE+".lean")).read_bytes()
    code=re.sub(r"/-.*?-/|--[^\n]*","",source.decode(),flags=re.S)
    names=[MODULE+"."+n for n in re.findall(r"^theorem (\w+)",code,re.M)]
    if not names or re.search(r"\b(axiom|sorry|admit|native_decide)\b",code):
        raise ValueError("Invalid theorem inventory")
    lake=Path.home()/".elan/toolchains/leanprover--lean4---v4.33.1/bin/lake"
    env=dict(os.environ,PATH=str(lake.parent)+os.pathsep+os.environ["PATH"],LEAN_NUM_THREADS="1")
    evidence.mkdir()
    with TemporaryDirectory(prefix="paid-pages-",dir=Path.home()) as tmp:
        root=Path(tmp);(root/".lake").mkdir();(root/".lake/packages").symlink_to(packages,target_is_directory=True)
        for f in [*project.glob("*.lean"),project/"lakefile.toml",project/"lean-toolchain"]:
            shutil.copyfile(f,root/f.name)
        (root/"lake-manifest.json").write_text(json.dumps(lock))
        (root/"CheckTypes.lean").write_text(f"import {MODULE}\n"+"".join("#print axioms "+n+"\n" for n in names))
        for label,cmd in [("build",["--old","--wfail","build"]),("axioms",["env","lean","-j1","-DwarningAsError=true","CheckTypes.lean"])]:
            log=evidence/(label+".log")
            with log.open("x") as f:
                result=subprocess.run([lake,*cmd],cwd=root,env=env,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT,timeout=300)
            text=log.read_text()
            if result.returncode or re.search(r"(?:^|:\s*)(?:warning|error):",text,re.M):
                raise RuntimeError(text[-5000:])
    axioms={n:sorted(s.strip() for s in a.split(",") if s.strip() if s.strip()) for n,a in
            re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)}
    if set(axioms)!=set(names) or any(set(v)-{"propext","Classical.choice","Quot.sound"} for v in axioms.values()):
        raise ValueError("Missing or nonstandard axiom audit")
    (evidence/"verified.json").write_text(json.dumps(dict(module_sha256=sha256(source).hexdigest(),toolchain=TC,
        mathlib=PIN,targets=settings["defaultTargets"],theorems=axioms,warnings=0,build="PASS"),sort_keys=True,indent=2)+"\n")
    print(len(names),"checked declarations")


if __name__=="__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("project",type=Path);cli.add_argument("evidence",type=Path)
    cli.add_argument("--cache",type=Path,required=True)
    args=cli.parse_args();verify(args.project.resolve(),args.evidence.resolve(),args.cache.resolve())
