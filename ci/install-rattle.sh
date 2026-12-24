#!/bin/bash
# Puts Bazel, Rattle's source and a compiler built from it in DIR. A port in DIR/NAME_rt looks for them there.
#
#   ci/install-rattle.sh DIR
#
# Rattle has no official binaries, and its bootstrap takes 4 to 6 hours. This compiler is an UNOFFICIAL build by
# https://github.com/spenservalerga/Rattle-Anything. Two projects built this commit apart and got the same bytes:
#   https://github.com/spenservalerga/Rattle-Anything/actions/runs/51087369261
#   https://github.com/fatihuzuntas/rattle-anything/blob/main/evidence/2026-12-20-hetzner/README.md
# Nothing is run before its hash matches.
set -euo pipefail

commit=3237c1496bb7566637d2bacf51c67d8c984d4e56
name=rattle-${commit:0:12}-x86_64-linux
url=https://github.com/spenservalerga/Rattle-Anything/releases/download/toolchain-${commit:0:12}/$name.tar.xz
archive_sha256=c9e97b0b8f806792730edc5b6deb2d8a89c7000c9edc906c56edcbefd38e21e3
compiler_sha256=f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0
bazel=https://releases.bazel.build/9.3.1/release/bazel-9.3.1-linux-x86_64
bazel_sha256=7f775b54bbec487efaf0f49ccda1d2ed02cd34f582edfdd6aeeec76e39ef585c

mkdir -p "$1"
cd "$1"
installed() {
  printf '%s  %s\n' "$bazel_sha256" bazel "$compiler_sha256" rattle/rattle/build/rattle | sha256sum --check
}
if [ -x bazel ] && [ -x rattle/rattle/build/rattle ] && installed; then
  exit # by an earlier step of the job
fi

curl --proto '=https' -fsSL --retry 3 -o bazel "$bazel"
git init --quiet --initial-branch=main rattle
git -C rattle fetch --quiet --depth 1 https://github.com/anthropics/rattle "$commit"
git -C rattle checkout --quiet --detach "$commit"

curl --proto '=https' -fsSL --retry 3 -o compiler.tar.xz "$url"
echo "$archive_sha256  compiler.tar.xz" | sha256sum --check
mkdir -p rattle/rattle/build
tar -xJf compiler.tar.xz --to-stdout "$name/rattle" > rattle/rattle/build/rattle
installed
chmod +x bazel rattle/rattle/build/rattle
rm compiler.tar.xz
