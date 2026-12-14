from pathlib import Path
import json,re,sys
sys.set_int_max_str_digits(0)
order=int(sys.argv[1])
path=Path(sys.argv[2])/'RKCert/ReviewedNative'
pname=f'ERK{order}Augmented'
def enc(xs):
    width=max(1,max(map(abs,xs),default=0).bit_length()+1)
    base=1<<width
    packed=sum((x%base)<<(i*width) for i,x in enumerate(xs))
    def get(i):
        z=(packed>>(i*width))%base
        return z-base if z>=base//2 else z
    assert [get(i) for i in range(len(xs))] == xs
    return f'({width}, {packed})'
def rows(m):
    vals=json.loads(m[2].replace('#[','['))
    return f'def {m[1]} : Array PackedRow := #[\n  '+',\n  '.join(map(enc,vals))+'\n]'
def vector(m):
    vals=json.loads(m[2].replace('#[','['))
    return f'def {m[1]} : PackedRow := '+enc(vals)
for f in path.glob(pname+'*.lean'):
 s=f.read_text()
 if f.name.endswith('Data.lean'):
  s=s.replace('\ndef D : ℤ', '''
-- A row is stored as signed, fixed-width digits in one natural number.
abbrev PackedRow := ℕ × ℕ

def read (x : PackedRow) (i : ℕ) : ℤ :=
  let base := (1 : ℕ) <<< x.1
  let c := (x.2 >>> (i * x.1)) % base
  if c < base / 2 then c else (c : ℤ) - base

def D : ℤ''')
  s=re.sub(r'def (rawb) : Array ℤ := (.*)$',vector,s,flags=re.M)
  s=s.replace('(rawB[i.val]!)[j.val]!', 'read rawB[i.val]! j.val')
  s=s.replace('rawb[i.val]!','read rawb i.val')
  s=s.replace('makeCol (v : Array ℤ)', 'makeCol (v : PackedRow)')
  s=re.sub(r'\(fun i => v\[i.val\]!, v\[(\d+)\]!\)',r'(fun i => read v i.val, read v \1)',s)
 if f.name.endswith(('Data.lean','Transforms.lean')) or 'Branches' in f.name:
  s=re.sub(r'def (rawB|rows\d+|branches\d+) : Array \(Array ℤ\) := (#\[\n.*?^\])',rows,s,flags=re.S|re.M)
  s=s.replace('rawBranches : ℕ → Array (Array ℤ)','rawBranches : ℕ → Array PackedRow')
  if 'noncomputable section' not in s:
   s=re.sub(r'^(namespace .+)$',r'\1\n\nnoncomputable section',s,count=1,flags=re.M)
   s=re.sub(r'^(end RKResearch.+)$',r'end\n\1',s,count=1,flags=re.M)
 f.write_text(s)
