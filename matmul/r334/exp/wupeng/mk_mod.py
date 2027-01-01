#!/usr/bin/env python3
"""mk_mod.py WP_VERIFIER OUT : a copy of Wu and Peng's verify_rectangular_bootstrap.py (MIT license) in which the
projected multiplicities of the <3,4,4> witness check (1, 6, 2, 2 for the ranks 0 to 3 in their file) are the module
variable RECT_MULT.  One line changes; the script fails when that line is not found exactly once."""
import sys
from pathlib import Path

src = Path(sys.argv[1]).read_text()
old = "and w <= wh[0] + 6 * wh[1] + 2 * (wh[2] + wh[3])):"
new = "and w <= sum(RECT_MULT[j] * wh[j] for j in range(4))):"
assert src.count(old) == 1, src.count(old)
out = src.replace(old, new)
mark = "COMMIT = "
assert out.count(mark) == 1
out = out.replace(mark, "RECT_MULT = (1, 6, 2, 2)   # changed copy: see mk_mod.py\n" + mark)
Path(sys.argv[2]).write_text(out)
print("wrote", sys.argv[2])
