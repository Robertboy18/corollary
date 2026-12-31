#!/bin/bash
# Fetch the sigrok decoders pinned in ../SIGROK.md and build decode.c to run them.
#
#   library.sh <directory>
#
# This needs git, gcc, and the headers of glib 2 and Python 3 (on Debian and Ubuntu: libglib2.0-dev
# python3-dev). The library is under the GPL, so it stays outside this repository, and we don't
# change anything in it. PYTHON names the pkg-config package of the Python to embed, if it isn't
# python3-embed.
set -eu
COMMIT=71f451443029322d57376214c330b518efd84f88
HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; cd "$1"
if [ ! -d libsigrokdecode ]; then
  git init -q libsigrokdecode
  git -C libsigrokdecode fetch -q --depth 1 https://github.com/sigrokproject/libsigrokdecode "$COMMIT"
  git -C libsigrokdecode checkout -q FETCH_HEAD
fi
[ "$(git -C libsigrokdecode rev-parse HEAD)" = "$COMMIT" ]
L=libsigrokdecode; mkdir -p build
sed 's/^#undef \(SRD_[A-Z_]*STRING\)/#define \1 "0"/; s/^#undef \(SRD_[A-Z_]*\)/#define \1 0/' "$L/version.h.in" > build/version.h
printf '#define PACKAGE_TARNAME "libsigrokdecode"\n#define CONF_HOST "unknown"\n' > build/config.h
FLAGS=$(pkg-config --cflags --libs glib-2.0 "${PYTHON:-python3-embed}")
# shellcheck disable=SC2086
gcc -O1 -w -Ibuild -I"$L" -o decode "$HERE/decode.c" "$L"/*.c $FLAGS
# shellcheck disable=SC2086
gcc -O1 -w -shared -fPIC -o build/libirmp.so "$L"/irmp/irmp-main-sharedlib.c $FLAGS      # the decoder ir_irmp calls this one
echo "built $PWD/decode"
