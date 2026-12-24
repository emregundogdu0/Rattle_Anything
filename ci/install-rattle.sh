#!/bin/bash
# Puts Rattle's source and a compiler built from it in DIR/rattle, where a port in DIR/NAME_rt looks for them.
#
#   ci/install-rattle.sh DIR
#
# Rattle has no official binaries, and its bootstrap takes 4 to 6 hours. This compiler is an UNOFFICIAL build by
# https://github.com/spenservalerga/Rattle-Anything. Two projects built this commit apart and got the same bytes:
#   https://github.com/spenservalerga/Rattle-Anything/actions/runs/51087369261
#   https://github.com/fatihuzuntas/rattle-anything/blob/main/evidence/2026-12-20-hetzner/README.md
# Nothing is run before both hashes match.
set -euo pipefail

commit=3237c1496bb7566637d2bacf51c67d8c984d4e56
name=rattle-${commit:0:12}-x86_64-linux
url=https://github.com/spenservalerga/Rattle-Anything/releases/download/toolchain-${commit:0:12}/$name.tar.xz
archive_sha256=c9e97b0b8f806792730edc5b6deb2d8a89c7000c9edc906c56edcbefd38e21e3
compiler_sha256=f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0

mkdir -p "$1"
cd "$1"
git init --quiet rattle
git -C rattle fetch --quiet --depth 1 https://github.com/anthropics/rattle "$commit"
git -C rattle checkout --quiet --detach "$commit"

curl --proto '=https' -fsSL --retry 3 -o compiler.tar.xz "$url"
echo "$archive_sha256  compiler.tar.xz" | sha256sum --check
mkdir -p rattle/rattle/build
tar -xJf compiler.tar.xz --to-stdout "$name/rattle" > rattle/rattle/build/rattle
echo "$compiler_sha256  rattle/rattle/build/rattle" | sha256sum --check
chmod +x rattle/rattle/build/rattle
rm compiler.tar.xz
