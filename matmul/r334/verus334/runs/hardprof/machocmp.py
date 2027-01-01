# machocmp.py A B : where do two Mach-O files of equal size differ?  Every differing byte must lie in the payload
# of LC_UUID (the build identifier) or in the code signature (its hash of the page that holds the identifier).
import sys, struct
a = open(sys.argv[1], 'rb').read(); b = open(sys.argv[2], 'rb').read()
assert len(a) == len(b), (len(a), len(b))
diff = [i for i in range(len(a)) if a[i] != b[i]]
runs = []
for i in diff:
    if runs and i == runs[-1][1] + 1: runs[-1][1] = i
    else: runs.append([i, i])
magic, cpu, sub, ftype, ncmds, sizeofcmds, flags, res = struct.unpack_from('<IiiIIIII', a, 0)
assert magic == 0xfeedfacf, hex(magic)
off = 32; uuid = None; sig = None; segs = []
for _ in range(ncmds):
    cmd, size = struct.unpack_from('<II', a, off)
    if cmd == 0x1b: uuid = (off + 8, off + 24)
    if cmd == 0x1d: dataoff, datasize = struct.unpack_from('<II', a, off + 8); sig = (dataoff, dataoff + datasize)
    if cmd == 0x19:
        name = a[off + 8:off + 24].rstrip(b'\0').decode(); fileoff, filesize = struct.unpack_from('<QQ', a, off + 40)
        segs.append((name, fileoff, fileoff + filesize))
    off += size
print('bytes that differ:', len(diff), 'in runs', [(r[0], r[1] - r[0] + 1) for r in runs])
print('LC_UUID payload at', uuid, '; code signature at', sig, '; segments', segs)
inu = sum(1 for i in diff if uuid[0] <= i < uuid[1]); ins = sum(1 for i in diff if sig[0] <= i < sig[1])
print(f'in the identifier: {inu}; in the code signature: {ins}; elsewhere: {len(diff) - inu - ins}')
print('identifier A', a[uuid[0]:uuid[1]].hex(), 'B', b[uuid[0]:uuid[1]].hex())
sys.exit(0 if len(diff) == inu + ins else 1)
