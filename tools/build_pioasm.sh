#!/bin/sh
# Build Raspberry Pi’s pioasm from the pico-sdk commit used for tools/pio/pioasm/*.json.
# The converter and tests look for it at tools/build/pioasm/pioasm.
#
# This needs git, cmake 3.13 or later and a C++11 compiler, about 3 seconds and 200 MB.
set -eu
commit=079c6f39023649b154152db30f1d781e884879bc
here=$(cd "$(dirname "$0")" && pwd)
sdk=$here/build/pico-sdk
if [ ! -d "$sdk/.git" ]; then
    mkdir -p "$sdk"
    git init -q "$sdk"
    git -C "$sdk" remote add origin https://github.com/raspberrypi/pico-sdk
fi
git -C "$sdk" fetch -q --depth 1 origin "$commit"
git -C "$sdk" checkout -q --detach FETCH_HEAD
version=$(sed -n 's/^ *set(PICO_SDK_VERSION_\(MAJOR\|MINOR\|REVISION\) \([0-9]*\))/\2/p' \
    "$sdk/pico_sdk_version.cmake" | paste -sd. -)
cmake -S "$sdk/tools/pioasm" -B "$here/build/pioasm" -DPIOASM_VERSION_STRING="$version" > /dev/null
cmake --build "$here/build/pioasm" --parallel 8 > /dev/null
"$here/build/pioasm/pioasm" --version
