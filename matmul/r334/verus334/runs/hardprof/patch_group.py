# patch_group.py: on top of patch_share.py.  cst[2]: lastdead tests where the tested term t has the first factor of
# the child's term l (one group of equal first factors); cst[3]: those of them that end the child.
s = open('ccore.rs').read()
a = """            if pc == 0 { self.cst[1].set(self.cst[1].get() + 1); self.restore(sbase); return; }"""
assert s.count(a) == 1
s = s.replace(a, """            if self.a[t] == self.a[l] { self.cst[2].set(self.cst[2].get() + 1); if pc == 0 { self.cst[3].set(self.cst[3].get() + 1); } }
""" + a)
open('ccore.rs', 'w').write(s); print('patched')
