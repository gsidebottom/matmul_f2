#!/bin/sh
# Verify the pilot with Verus.
#
#   sh build.sh                            verify every module, with --no-cheating
#   sh build.sh --cfg 'feature="wide"'     the same for the build with sets of 512 elements in the IP search
#                                          (src/ip_bits.rs; the search at rank 22, src/main_search.rs)
#
# Needs Verus 0.2026.11.22.1ce6a59 (the release of ../../../../and_i_try/verus)
# and the Rust toolchain it pins.  Set VERUS to the verus binary if it is not
# at the default path below.  --no-cheating makes Verus reject assume, admit,
# external_body and assume_specification anywhere in the verified code; the
# specifications of vstd itself (for example of u64::count_ones) are trusted.
set -e
cd "$(dirname "$0")"
VERUS=${VERUS:-$HOME/tools/verus/verus-arm64-macos/verus}
"$VERUS" src/lib.rs --crate-type=lib --crate-name ckern_verified --no-cheating --triggers-mode silent "$@"
