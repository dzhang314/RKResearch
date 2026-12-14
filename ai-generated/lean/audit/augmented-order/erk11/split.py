from pathlib import Path
import json, re
p=Path('core/RKCert/ReviewedNative')
base=p/'ERK11AugmentedData.lean'
s=base.read_text()
i=s.index('\ndef branches1 :'); j=s.index('\ndef rawBranches :')
ns=re.search(r'^namespace ([^\n]+)',s,re.M).group(1)
head=f"""module

public import RKCert.ReviewedNative.ERK11AugmentedData

@[expose] public section

namespace {ns}
"""
tail=f'end {ns}\n'
bases = re.findall(r'^def branches(\d+) :.*?(?=^def branches|\Z)',s[i:j],re.M|re.S)
assert list(map(int,bases))==list(range(1,12))
parts=[s.index(f'\ndef branches{n} :',i) for n in (1,5,8,10,11)] + [j]
for k,(a,b) in enumerate(zip(parts,parts[1:]),1):
 (p/f'ERK11AugmentedBranches{k}.lean').write_text(head+s[a:b]+tail)
hd='module\n\n'+'\n'.join(f'public import RKCert.ReviewedNative.ERK11AugmentedBranches{k}' for k in range(1,6))
(p/'ERK11AugmentedTransforms.lean').write_text(hd+f'\n\n@[expose] public section\n\nnamespace {ns}\n'+s[j:])
base.write_text(s[:i]+tail)
for f in p.glob('ERK11AugmentedChecks*.lean'):
 f.write_text(f.read_text().replace('ERK11AugmentedData','ERK11AugmentedTransforms'))
