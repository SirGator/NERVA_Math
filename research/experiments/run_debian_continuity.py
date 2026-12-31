"""Run E-14 or the native E-15 probe inside the project Debian Live ISO."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


SOURCE = Path(__file__).resolve().parent
VM = SOURCE.parents[2] / "VM" / "debian13"
ISO = VM / "debian-live-13.8.0-amd64-xfce.iso"
BOOT_FILES = VM / "o01"
QEMU = VM / "tools" / "usr"
PAYLOAD_FILES = (
    "intrinsic_synapse.py",
    "overlapping_cues.py",
    "tissue_specialization.py",
    "debian_continuity.py",
)
RESULT_PREFIX = "NERVA_E14_RESULT "
EXIT_PREFIX = "NERVA_E14_EXIT "

INSTALL = """#!/bin/sh
set -eu
dest=${rootmnt:?}
mkdir -p "$dest/opt/nerva"
cp -R /nerva-e14/. "$dest/opt/nerva/"
"""

ORDER = """#!/bin/sh
/scripts/init-bottom/nerva-e14 "$@"
/scripts/init-bottom/udev "$@"
[ -e /conf/param.conf ] && . /conf/param.conf
/scripts/init-bottom/plymouth "$@"
[ -e /conf/param.conf ] && . /conf/param.conf
"""

LAUNCH = r"""#!/bin/sh
export PATH=/usr/sbin:/usr/bin:/sbin:/bin
export LC_ALL=C.UTF-8
exec </dev/null >/dev/ttyS0 2>&1
printf 'NERVA_E14_BEGIN\n'
if [ -x /opt/nerva/native-evidence ]; then
    result=$(/opt/nerva/native-evidence)
    status=$?
    if [ "$status" -eq 0 ]; then
        printf 'NERVA_E14_RESULT %s\n' "$result"
    fi
elif [ -f /opt/nerva/midpoint.json ]; then
    /usr/bin/python3 -B /opt/nerva/debian_continuity.py \
        --guest-resume /opt/nerva/midpoint.json --output /run/nerva-stage6
    status=$?
else
    /usr/bin/python3 -B /opt/nerva/debian_continuity.py --guest --output /run/nerva-stage6
    status=$?
fi
printf 'NERVA_E14_EXIT %s\n' "$status"
sync
/sbin/poweroff -f
while true; do sleep 60; done
"""


def build_initrd(directory, source, checkpoint=None, native_evidence=None):
    stage = directory / "stage"
    payload = stage / "nerva-e14"
    hooks = stage / "scripts" / "init-bottom"
    payload.mkdir(parents=True)
    hooks.mkdir(parents=True)
    if native_evidence is None:
        for name in PAYLOAD_FILES:
            shutil.copyfile(source / name, payload / name)
    else:
        executable = payload / "native-evidence"
        shutil.copyfile(native_evidence, executable)
        executable.chmod(0o755)
    if checkpoint is not None:
        shutil.copyfile(checkpoint, payload / "midpoint.json")
    for path, content in (
        (hooks / "nerva-e14", INSTALL),
        (hooks / "ORDER", ORDER),
        (payload / "launch", LAUNCH),
    ):
        path.write_text(content)
        path.chmod(0o755)
    paths = sorted(path.relative_to(stage) for path in stage.rglob("*"))
    archive_names = b"".join(os.fsencode(path) + b"\0" for path in paths)
    initrd = directory / "initrd"
    shutil.copyfile(BOOT_FILES / "initrd", initrd)
    with initrd.open("ab") as image:
        subprocess.run(
            ["cpio", "--quiet", "--null", "-o", "-H", "newc", "--owner=0:0"],
            cwd=stage,
            input=archive_names,
            stdout=image,
            check=True,
        )
    return initrd


def read_result(console):
    lines = console.read_text(encoding="utf-8", errors="replace").splitlines()
    results = [line[len(RESULT_PREFIX):] for line in lines if line.startswith(RESULT_PREFIX)]
    exits = [line[len(EXIT_PREFIX):] for line in lines if line.startswith(EXIT_PREFIX)]
    if exits != ["0"] or len(results) != 1:
        raise RuntimeError(f"guest result missing or failed (exit markers {exits!r}); see {console}")
    result = json.loads(results[0])
    if not isinstance(result, dict):
        raise RuntimeError(f"guest result must be a JSON object; see {console}")
    return result


def save_result(output, result):
    stored = dict(result)
    if "midpoint_checkpoint" in stored:
        checkpoint = stored.pop("midpoint_checkpoint")
        if not isinstance(checkpoint, str):
            raise RuntimeError("guest midpoint checkpoint is not serialized text")
        checkpoint_bytes = checkpoint.encode("utf-8")
        if sha256(checkpoint_bytes).hexdigest() != stored.get("midpoint_sha256"):
            raise RuntimeError("guest midpoint checkpoint failed SHA-256 verification")
        (output / "midpoint.json").write_bytes(checkpoint_bytes)
    (output / "result.json").write_text(json.dumps(stored, indent=2, allow_nan=False) + "\n")
    return stored


def run_debian(output, timeout, source=SOURCE, checkpoint=None, native_evidence=None):
    for path in (ISO, BOOT_FILES / "vmlinuz", BOOT_FILES / "initrd", QEMU / "bin/qemu-system-x86_64"):
        if not path.is_file():
            raise FileNotFoundError(path)
    if checkpoint is not None and not checkpoint.is_file():
        raise FileNotFoundError(checkpoint)
    if native_evidence is not None and not native_evidence.is_file():
        raise FileNotFoundError(native_evidence)
    if checkpoint is not None and native_evidence is not None:
        raise ValueError("the E-14 checkpoint cannot be used with the native E-15 probe")
    output.mkdir(mode=0o700, parents=True, exist_ok=False)
    console = output / "serial.log"
    qemu_log = output / "qemu.log"
    environment = os.environ.copy()
    environment["QEMU_MODULE_DIR"] = str(QEMU / "lib/qemu")
    environment["LD_LIBRARY_PATH"] = os.pathsep.join(
        value for value in (str(QEMU / "lib"), environment.get("LD_LIBRARY_PATH")) if value
    )
    accelerator = "kvm" if os.access("/dev/kvm", os.R_OK | os.W_OK) else "tcg"
    with TemporaryDirectory(prefix="nerva-e14-") as temporary:
        initrd = build_initrd(Path(temporary), source, checkpoint, native_evidence)
        command = [
            str(QEMU / "bin/qemu-system-x86_64"),
            "-L", str(QEMU / "share/qemu"),
            "-accel", accelerator,
            "-m", "2048",
            "-smp", "2",
            "-no-user-config",
            "-nodefaults",
            "-display", "none",
            "-monitor", "none",
            "-nic", "none",
            "-no-reboot",
            "-serial", "file:serial.log",
            "-cdrom", str(ISO),
            "-kernel", str(BOOT_FILES / "vmlinuz"),
            "-initrd", str(initrd),
            "-append", "boot=live components console=ttyS0,115200 init=/opt/nerva/launch",
        ]
        with qemu_log.open("wb") as log:
            try:
                completed = subprocess.run(
                    command,
                    cwd=output,
                    env=environment,
                    stdin=subprocess.DEVNULL,
                    stdout=log,
                    stderr=subprocess.STDOUT,
                    timeout=timeout,
                )
            except subprocess.TimeoutExpired as exc:
                raise RuntimeError(f"guest timed out after {timeout} seconds; see {console}") from exc
    if completed.returncode != 0:
        raise RuntimeError(f"QEMU exited with status {completed.returncode}; see {qemu_log}")
    return save_result(output, read_result(console))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="new directory for guest logs and result")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--checkpoint", type=Path, help="midpoint.json to resume in a fresh guest")
    mode.add_argument("--native-evidence", type=Path, help="E-15 executable for the Debian guest")
    parser.add_argument("--timeout", type=int, default=900, help="QEMU time limit in seconds")
    arguments = parser.parse_args()
    if arguments.timeout <= 0:
        parser.error("--timeout must be positive")
    try:
        run_debian(
            arguments.output.resolve(),
            arguments.timeout,
            checkpoint=arguments.checkpoint,
            native_evidence=arguments.native_evidence,
        )
    except (OSError, RuntimeError, subprocess.CalledProcessError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    print(arguments.output.resolve() / "result.json")


if __name__ == "__main__":
    main()
