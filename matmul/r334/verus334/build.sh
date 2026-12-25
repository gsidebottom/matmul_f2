#!/bin/sh
# Verify the crate with Verus.
#
#   sh build.sh                      verify every module, with --no-cheating
#   NT=2 sh build.sh                 on 2 threads (default 4)
#   sh build.sh --verify-module m    one module (any further option goes to Verus)
#
# Needs Verus 0.2026.11.22.1ce6a59 and the Rust toolchain it pins.  Set VERUS
# to the verus binary if it is not at the default path below.  --no-cheating
# makes Verus reject assume, admit, external_body and assume_specification
# anywhere in the verified code; the specifications of vstd itself (for
# example of u64::count_ones) are trusted.
set -e
cd "$(dirname "$0")"
VERUS=${VERUS:-$HOME/tools/verus/verus-arm64-macos/verus}
"$VERUS" src/lib.rs --crate-type=lib --crate-name mm334_verified --no-cheating --triggers-mode silent \
  --num-threads "${NT:-4}" "$@"
