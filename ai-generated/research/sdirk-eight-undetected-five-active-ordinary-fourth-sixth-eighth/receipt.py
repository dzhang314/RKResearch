import json,os,itertools
from pathlib import Path
from hashlib import sha256
from flint import nmod_poly,fmpz_poly
def emit(dest,s):
 if os.environ.get('RK8_EMIT')=='1':dest.write_text(s)
 else:assert dest.read_text()==s
def crt(f,values):
 p=f.modulus();C=nmod_poly([],p);M=C+1
 for h,a in values:
  g,b,_=M.xgcd(h);assert g==1 and a%p;C+=M*((b*(nmod_poly([a],p)-C))%h);M*=h
 assert M==f
 return (f.derivative()*C)%f
def vec(A,B):
 g,c,d=A.xgcd(B);assert g==1 and c*A+d*B==1;p=A.modulus();v=[[int(x) for x in j.coeffs()] for j in (A,B,c,d)];a,b,c,d=map(fmpz_poly,v);n=a*c+b*d-1;assert all(i>=0 and i%p==0 for i in n.coeffs());v.append([int(i//p) for i in n.coeffs()]);return v
PLACES=[(20353,(2922,17431)),(25873,(11447,14426))]
CONTROL=[(28921,(6095,22826)),(38833,(11785,27048))]
def run(ROOT,NAME,head,selector):
 from fibers import irreducible,monic4fr
 rec={}
 for fr in ('star','arithmetic'):irreducible(fr)
 for p,vs in PLACES:
  for v,fr,re in itertools.product(vs,('star','arithmetic'),('star','arithmetic')):
   roots=sorted((int(s),int(e)) for s,e in monic4fr(p,v,fr).roots());assert len(roots)==3 and all(e==1 for s,e in roots)
   for j,(s,e) in enumerate(roots):
    F,rows=selector(fr,re,p,v,s);key=fr+re.capitalize()+'V'+str(v)+'S'+str(s)+'At'+str(p);rec[key]=(p,vec(F,crt(F,rows)))
 assert len(rec)==48;emit(ROOT/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 t='''module

public import Init

/-! '''+head+''' -/
@[expose] public section
namespace RKCert.Portable.'''+NAME+'''
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => if n == 0 then true else decide (n % base < l) && bounded k l (n >>> 40)
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 80*(p-1)^2 < base) &&
  bounded 40 p f && bounded 40 p h && bounded 40 p u && bounded 40 p v &&
  bounded 80 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for k,(p,ls) in sorted(rec.items()):
  for tag,arr in zip('fhuva',ls):
   assert len(arr)<=(80 if tag=='a' else 40) and all(0<=a<2**40 for a in arr);n=sum(a<<(40*i) for i,a in enumerate(arr));assert [((n>>(40*i))%2**40) for i in range(len(arr))]==arr;t+='def '+k+tag+' : Nat := '+hex(n)+'\n'
  t+='theorem '+k+' : gate '+str(p)+' '+' '.join(k+s for s in 'fhuva')+' = true := by decide\n';print('48-section bounded arithmetic receipt',k,sha256(repr(ls).encode()).hexdigest(),flush=True)
 t+='end RKCert.Portable.'+NAME+'\nend\n';emit(ROOT.parents[1]/'lean/RKCert/ReviewedNative'/(NAME+'.lean'),t)
