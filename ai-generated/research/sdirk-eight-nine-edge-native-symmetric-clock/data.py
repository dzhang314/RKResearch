"""Write one independently addressable integer block for each pi exponent."""
from pathlib import Path
import os,sys,tempfile
import symmetric
n='SDIRK8ValuationClock';ns='RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource';d=Path(sys.argv[1]);source=list(map(Path,sys.argv[2:]));S=symmetric.check(source,Path(os.environ['RK_RESEARCH_DIR'])).to_dict()
def write(l,im,s):
 (d/(n+l+'.lean')).write_text('module\n\n'+''.join('public import RKCert.ReviewedNative.'+a+'\n'for a in im)+'\n@[expose] public section\nnamespace '+ns+'\nopen IntegerPolyRootReplay\n\n'+s+'\n\nend '+ns+'\n')
# All nineteen pi blocks. The optional single-block audit checks a separate 214-bit boundary example.
def block(k):
 a=[]
 for j in range(19-k):
  f=[int(S.get((i,j,k),0))for i in range(43)]
  while f and not f[-1]:f.pop()
  a.append('['+','.join(map(str,f))+']')
 return '['+',\n  '.join(a)+']'
for k in range(19):
 lab=f'P{k:02d}';write(lab,['IntegerPolyRootReplay'],'def q'+str(k)+' : List ZP:=\n  '+block(k));
def body(k):return [sum(int(v)*pow(71,j) for (i,j,l),v in S.items() if i==a and l==k)for a in range(43)]
a=body(0);write('P00Pilot',[n+'P00','IntegerPackedExprEquality'],'''/-- A single worst-scale coefficient check, not the whole symmetric identity. -/
def q0At71 : ZP := ['''+','.join(map(str,a))+''']

def nested (s : Int) : List ZP → Packing.Expr
  | []=>.atom []
  | a::r=>.plus (.atom a) (.coeff s (nested s r))

set_option maxRecDepth 2048 in
theorem q0Bound : 2^213 ≤ Packing.bound (nested 71 q0)+Packing.bound (.atom q0At71) ∧
    Packing.bound (nested 71 q0)+Packing.bound (.atom q0At71)<2^214 := by decide

set_option maxRecDepth 2048 in
theorem q0Check : Packing.equalCheck (2^224) (nested 71 q0) (.atom q0At71)=true:=by decide

theorem q0Correct {R : Type*} [CommRing R] (g : R) :
    Packing.read g (nested 71 q0)=eval q0At71 g:=Packing.eq_of_packed g q0Check''')
z=[(p.name,p.stat().st_size)for p in d.glob('*.lean')];print('20 proposed sources',sum(x for _,x in z),'bytes; largest',max(z,key=lambda p:p[1]),'pilot',[(name,x)for name,x in z if 'P00' in name]);print('Data regeneration is distinct from the native certificate.')
