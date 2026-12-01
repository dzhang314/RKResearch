"""Both finite physical separating vectors and eight exact common-ratio units, in stock Init."""
from flint import fmpz_poly as Z,nmod_poly as S
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;data=json.loads((D/'controls.json').read_text());n='SDIRK8DepthEightCentralEqualRatio';s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+n+'\n\n';base=10**9
def pack(x):
 v=0
 for a in reversed(list(x)):v=v*base+int(a)
 return '0x'+format(v,'x')
for j,(p,f,h)in enumerate(data['units']):
 a,b=S(f,p),S(h,p);g,aa,bb=a.xgcd(b);assert g.is_one();z=Z(list(map(int,aa)))*Z(f)+Z(list(map(int,bb)))*Z(h)+Z([p-1]);assert all(0<=c<base and c%p==0 for c in z)
 s+='def ratio'+str(j)+' : Bool := ('+pack(a)+'*'+pack(aa)+'+'+pack(b)+'*'+pack(bb)+'+'+str(p-1)+' : Nat) == '+str(p)+'*'+pack(z//p)+'\n'
s+='''
def add (p x y : Nat) : Nat := (x%p+y%p)%p + p*((x/p+y/p)%p)
def mul (p A B x y : Nat) : Nat :=
  let a := x%p; let b := x/p; let c := y%p; let d := y/p
  let v := (a*c+p-(A*b*d)%p)%p
  let w := (a*d+b*c+p-(B*b*d)%p)%p
  v+p*w
def cut (p A B : Nat) (s : List Nat) (cols : List (List Nat)) : Bool :=
  let vals := cols.map (fun c => (s.zipWith (mul p A B) c).foldl (add p) 0)
  s.length==5 && cols.length==5 && cols.all (fun c => c.length==5) &&
    (vals.take 4).all (fun x => x==0) && vals[4]! != 0
'''
for i,c in enumerate(data['sites']):
 p=c['p'];A,B,_=c['central'];enc=lambda l:sum(v*p**j for j,v in enumerate(l));s+='def square'+str(i)+' : Bool := cut '+str(p)+' '+str(A)+' '+str(B)+' '+str(list(map(enc,c['w'])))+' '+str([[enc(x)for x in v]for v in c['cols']])+'\n'
s+='\ntheorem everyEqualEndArithmetic : ('+' && '.join(['ratio'+str(i)for i in range(8)]+['square0','square1'])+') = true := by decide\n\nend RKCert.Portable.'+n+'\n\n#print axioms RKCert.Portable.'+n+'.everyEqualEndArithmetic\n'
dest=D.parents[1]/'lean/RKCert/ReviewedNative'/(n+'.lean')
if '--emit'in sys.argv:dest.write_text(s)
else:assert dest.read_text()==s
print('eight complete ratio-unit and two original quadratic-extension five-row nonmembership receipts')
