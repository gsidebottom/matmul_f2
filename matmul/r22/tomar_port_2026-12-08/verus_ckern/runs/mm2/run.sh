#!/bin/bash
# <2,2,2> with the verified kernel alone: examples/mm2.rs runs refute_all (src/top.rs) on every multiset of 1 to 6
# nonzero 2x2 first factors, and Kern::solve on every multiset of 7.  See the header of examples/mm2.rs.
#   bash run.sh        build first: cargo build --release --example mm2
# Output: the lines of mm2, then the time.
R=$(cd "$(dirname "$0")" && pwd)
P=$(cd "$R/../.." && pwd)
/usr/bin/time -p "$P/target/release/examples/mm2"
