#!/usr/bin/env python3
"""Build the pinned Core VerifyScript oracle and install its Python test helpers."""

import argparse
import hashlib
import re
import shutil
import subprocess
import tarfile
import tempfile
from pathlib import Path

REVISION = "f13ae519de94394314cd63a27924b0998ac65d45"
ARCHIVE_SHA256 = "ba3b879322fef8f94fce01985885acce12dbe8d5bba6cf327159dab9aa494dd1"
DEFAULT_OUTPUT = Path(".lake/core-differential")


def build(args, work):
    archive = args.archive
    if archive is None:
        archive = work / "core.tar.gz"
        subprocess.run(["curl", "--fail", "--location", "--retry", "3", "--output", archive,
                        f"https://codeload.github.com/bitcoin/bitcoin/tar.gz/{REVISION}"], check=True)
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise SystemExit(f"Expected the pinned {REVISION} source archive")
    with tarfile.open(archive) as tar:
        tar.extractall(work, filter="data")
    core = work / f"bitcoin-{REVISION}"
    src = core / "src"
    shutil.copyfile(Path(__file__).with_name("reference.cpp"), src / "reference.cpp")
    # Core fixtures spell SIG_NULLFAIL as NULLFAIL. The remaining verdicts
    # use their enum suffix, including Taproot errors absent from script_tests.
    errors = re.findall(r"^\s+(SCRIPT_ERR_\w+)(?: = 0)?,", (src / "script/script_error.h").read_text(), re.M)
    cases = []
    for name in errors:
        label = name.removeprefix("SCRIPT_ERR_")
        if label == "SIG_NULLFAIL":
            label = "NULLFAIL"
        cases.append(f'case {name}: return "{label}";')
    (src / "script_error_names.inc").write_text(
        "static const char* ErrorName(ScriptError error) { switch (error) {\n" +
        "\n".join(cases) + '\ndefault: throw std::logic_error("unknown ScriptError"); } }\n')
    with (src / "CMakeLists.txt").open("a") as cmake:
        cmake.write("\nadd_executable(core_reference reference.cpp)\n"
                    "target_link_libraries(core_reference PRIVATE core_interface bitcoin_consensus bitcoin_util)\n")
    build_dir = work / "build"
    subprocess.run(["cmake", "-S", core, "-B", build_dir, "-DCMAKE_BUILD_TYPE=Release",
                    "-DBUILD_SHARED_LIBS=OFF", "-DBUILD_TESTS=OFF", "-DENABLE_WALLET=OFF",
                    "-DENABLE_IPC=OFF", "-DBUILD_DAEMON=OFF", "-DBUILD_BITCOIN_BIN=OFF",
                    "-DBUILD_CLI=OFF"], check=True)
    subprocess.run(["cmake", "--build", build_dir, "--target", "core_reference",
                    "--parallel", str(args.jobs)], check=True)
    args.output.mkdir(parents=True, exist_ok=True)
    shutil.copy2(build_dir / "bin/core_reference", args.output / "core_reference")
    shutil.copytree(core / "test/functional/test_framework", args.output / "test_framework",
                    dirs_exist_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="use an already downloaded codeload archive")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--jobs", type=int, default=4)
    with tempfile.TemporaryDirectory(prefix="miniscript-core-") as scratch:
        build(parser.parse_args(), Path(scratch))
