from transfer import transfer
from pathlib import Path
import sys,hashlib,json,sympy as sy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'sdirk-eight-undetected-five-active-ordinary-fourth-sixth-eighth'))
from receipt import vec,emit
from flint import nmod_poly
name='SDIRK8AffineQuarticGaussFreeStarArithmetic'
def verify():
 Y,u,B,R=sy.symbols('Y u b omega');k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3
 a0=2*u*u*(u-1);a1=-2*u*(u-2)*(2*u-1);a2=(u-2)*(u-1)**2
 zz=lambda t:a0+a1*t+a2*t*t
 assert all(sy.expand(z)==0 for z in [zz(1)-H,zz(1+u)-H*k,zz(1+2*u)+k*J])
 m0=(Y-1)*B;m1=(Y*Y/2-Y)*B+R/2;m2k=k*(Y**3/3-Y*Y)*B+2*k*R/3+(1+k)*(Y-1)*R/3
 W=(3*H-a2*(1+k))*(Y-1)-k*(3*a1/2+2*a2)
 S=3*a0*(Y-1)+a1*(3*Y*Y/2-3*Y)+a2*(Y**3-3*Y*Y)
 assert sy.expand(3*H*(Y-1)*R-3*(k*a0*m0+k*a1*m1+a2*m2k)-(W*R-k*S*B))==0
 print('exact literal arithmetic donor interpolation and homogeneous reverse-fourth mask')
def main():
 verify();rec={}
 for br in (0,1):
  for p in (30119,30137):
   a,b=transfer(br,p);rec['law'+str(br)+'At'+str(p)]=(p,vec(a,b))
 emit(root/'receipts.json',json.dumps(rec,sort_keys=True,separators=(',',':'))+'\n')
 T='''module

public import Init

/-! Fully retained Gauss-free star-front/arithmetic-rear diagonal gates. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuarticGaussFreeStarArithmetic
set_option maxRecDepth 2000
def base : Nat := 1099511627776
def bounded : Nat → Nat → Nat → Bool
  | 0, _, n => n == 0
  | k+1, l, n => n == 0 || (decide (n % base < l) && bounded k l (n >>> 40))
def gate (p f h u v a : Nat) : Bool :=
  decide (2 ≤ p ∧ 512*(p-1)^2 < base) && bounded 256 p f && bounded 256 p h &&
  bounded 256 p u && bounded 256 p v && bounded 512 ((base-2)/p+1) a && (f*u+h*v == 1+p*a)
'''
 for nm,(p,vs) in sorted(rec.items()):
  out=[]
  for j,row in enumerate(vs):
   assert len(row)<=(512 if j==4 else 256) and all(0<=a<2**40 for a in row);out.append(hex(sum(a<<(40*i) for i,a in enumerate(row))))
  T+='theorem '+nm+' : gate '+str(p)+' '+' '.join(out)+' = true := by decide\n';print('exact remaining star/arithmetic diagonal pair',nm,hashlib.sha256(repr(vs).encode()).hexdigest())
 emit(root.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean'),T+'end RKCert.Portable.'+name+'\nend\n')
if __name__=='__main__':main()
