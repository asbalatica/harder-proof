"""Set up the pinned Lean environment in THIS checkout.

--check (default) reads the three lock files only. No network or Lean.
--install provisions Elan if absent, installs the exact Lean toolchain,
gets the mathlib cache and checks the compiler, imports and dependency commits.
--verify repeats the checks for an existing installation.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
ELAN_RELEASE = "v4.5.0"
# Digests advertised for the official leanprover/elan release assets.
ASSETS = {
    ("Windows", "x86_64"): ("x86_64-pc-windows-msvc.zip",
        "299606d5465efeb44be5601366c4867e668ca0bad96cf3d4e25654f8e271853c"),
    ("Darwin", "x86_64"): ("x86_64-apple-darwin.tar.gz",
        "bc2d0b6e303237480fe03080469f758748775a3f84d84c979e6ecce0517f425e"),
    ("Darwin", "arm64"): ("aarch64-apple-darwin.tar.gz",
        "168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6"),
    ("Linux", "x86_64"): ("x86_64-unknown-linux-gnu.tar.gz",
        "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4"),
    ("Linux", "arm64"): ("aarch64-unknown-linux-gnu.tar.gz",
        "bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695"),
}


def require(cond, message):
    if not cond:
        raise ValueError(message)


def check():
    def read(file):
        return (ROOT / file).read_text(encoding="utf-8")
    require(read("lean-toolchain").strip() == TOOLCHAIN, "Unexpected lean-toolchain")
    toml = read("lakefile.toml")
    require(hashlib.sha256(toml.encode()).hexdigest() ==
            "896083648ee4a64968b0ac08606165068ea463c937d01d543165466ddde0f36a",
            "Unexpected lakefile.toml. Compare with main.")
    raw = read("lake-manifest.json")
    require(hashlib.sha256(raw.encode()).hexdigest() ==
            "0d4e670042ff558da8a9f37b8ae745daa0f2ea3bbafcb25c312d84a20f80cb30",
            "Unexpected lake-manifest.json. Compare with main.")
    meta = json.loads(raw)
    pins = {p["name"]: p["rev"] for p in meta["packages"]}
    require(len(pins) == 9 and pins["mathlib"] == MATHLIB and meta["fixedToolchain"],
            "Unexpected dependency set")
    print("Project pins:", TOOLCHAIN, "mathlib", MATHLIB, flush=True)
    return pins


def install_elan():
    machine = platform.machine().lower()
    arch = {"amd64": "x86_64", "aarch64": "arm64"}.get(machine, machine)
    config = ASSETS.get((platform.system(), arch))
    require(config, "Install Elan from https://lean-lang.org/install/ for this platform.")
    asset, digest = config
    url = ("https://github.com/leanprover/elan/releases/download/" +
           ELAN_RELEASE + "/elan-" + asset)
    print("Installing Elan for this user from", url, flush=True)
    with urllib.request.urlopen(url, timeout=120) as reply:
        content = reply.read(16 * 1024 * 1024)
    require(hashlib.sha256(content).hexdigest() == digest, "Elan archive digest mismatch")
    if asset.endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(content)) as z:
            name = "elan-init.exe"
            binary = z.read(next(entry for entry in z.namelist()
                                 if entry in (name, "./"+name)))
    else:
        with tarfile.open(fileobj=io.BytesIO(content), mode="r:gz") as t:
            name = "elan-init"
            entry = next(m for m in t.getmembers() if m.isfile() and m.name in (name, "./"+name))
            binary = t.extractfile(entry).read()
    with tempfile.TemporaryDirectory(prefix="harder-elan-") as tmp:
        installer = Path(tmp)/name
        installer.write_bytes(binary)
        installer.chmod(0o700)
        subprocess.run([str(installer), "-y", "--default-toolchain", "none", "--no-modify-path"],
                       cwd=ROOT, check=True)


def setup(install):
    pins = check()
    require(shutil.which("git"), "Git is required")
    home = Path(os.environ.get("ELAN_HOME") or Path.home()/".elan").expanduser()
    os.environ["PATH"] = str(home / "bin") + os.pathsep + os.environ.get("PATH", "")
    if install and not shutil.which("elan"):
        install_elan()
    elan = shutil.which("elan")
    require(elan, "Elan unavailable. Run setup.py --install.")
    print("Elan:", elan, flush=True)
    if install:
        subprocess.run([elan, "toolchain", "install", TOOLCHAIN], cwd=ROOT, check=True)
    lake = [elan, "run", TOOLCHAIN, "lake"]
    # The committed manifest fixes all revisions. Do not run lake update.
    if install:
        subprocess.run(lake + ["exe", "cache", "get"], cwd=ROOT, check=True)
    else:
        require((ROOT/".lake"/"packages"/"mathlib").is_dir(), "Run --install in this checkout first.")
    version = subprocess.check_output(lake + ["env", "lean", "--version"], cwd=ROOT,
                                      encoding="utf-8")
    require(re.search(r"\bversion 4\.34\.1(?:\s|,|$)", version), "Wrong Lean version: "+version)
    print(version.strip())
    for pkg, rev in pins.items():
        directory = ROOT / ".lake" / "packages" / pkg
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory,
                                         encoding="utf-8").strip()
        require(actual == rev, f"Unexpected {pkg} revision: {actual}")
    check()
    code = "import Mathlib\n#check Matrix.det_succ_row\n#check MvPowerSeries.coeff_mul\n"
    subprocess.run(lake + ["env", "lean", "--stdin"], cwd=ROOT, check=True,
                   input=code, encoding="utf-8")
    print("Environment ready. Open the Lean/ directory of this worktree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for action in ("check", "install", "verify"):
        modes.add_argument("--"+action, action="store_true")
    args = parser.parse_args()
    try:
        if args.install or args.verify:
            setup(args.install)
        else:
            check()
    except (ValueError, OSError, subprocess.CalledProcessError, KeyError,
            zipfile.BadZipFile, tarfile.TarError, StopIteration) as e:
        sys.exit("Setup did not complete: "+str(e))

