#!/bin/bash
# Fetch the three cell library files these scripts need.
#
#     pdk.sh <directory>
#
# They come from IHP's open PDK (the factory's files about its process, Apache 2.0), at the commit
# that our layout was made with. Each file has to have the checksum below. If you have the whole
# PDK, the same files are in ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell/{lib,verilog}.
set -eu
COMMIT=e73adb4045731ddec21634146d536380057f6a26
URL=https://raw.githubusercontent.com/IHP-GmbH/IHP-Open-PDK/$COMMIT/ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell
mkdir -p "$1"; cd "$1"
for f in lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib verilog/sg13cmos5l_stdcell.v verilog/sg13cmos5l_udp.v; do
  [ -f "${f##*/}" ] || curl -sSfL -o "${f##*/}" "$URL/$f"
done
sha256sum -c <<END
34163f3e7de9f854afac57332ba06f1739b78e7ac35660a8a5ddd39c570124ad  sg13cmos5l_stdcell_typ_1p20V_25C.lib
485945f1b167daa68354548f46c95bdbff7d931516fc5b4edd47f2e2cd555735  sg13cmos5l_stdcell.v
5491a3edf7468792b5222e7abe057e0583a407c01b2086d4fd44a55b6cf88055  sg13cmos5l_udp.v
END
