"""Original quotient-field fourth null-feature construction, on all three generators of the full second pencil."""
from pathlib import Path
import importlib.util
from math import comb,factorial
from flint import fmpq
f=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-second-slack-third-dirty-fourth-excluded'/'certify.py'
s=importlib.util.spec_from_file_location('s9simplefield',f);o=importlib.util.module_from_spec(s);s.loader.exec_module(o)
K,ev,add,sc,mul=o.K,o.ev,o.add,o.sc,o.mul
def exact():
 q=K(o.Xq);T=7*q+2;c=3*q;a=4*q;one=[K(1)];X=[K(),K(1)];G=[K(-1),K(-2),K(1)]
 def mu(n,f):
  return sum((v*sum((K(fmpq(comb(n,i)*comb(j,k)*(-1)**(n-i+j-k)*factorial(k),factorial(i+k+1)))*T**(i+k)for i in range(n+1)for k in range(j+1)),K())for j,v in enumerate(f)),K())
 L3=[K(fmpq(i,6))for i in (4,3,-6,1)];L4=[K(fmpq(i,24))for i in (-15,4,30,-12,1)]
 la=mu(7,one);m0=mu(3,mul([-c,K(1)],L3));m1=mu(3,mul([K(),-c,K(1)],L3));dt=la*(a*m0-m1)
 assert dt*dt.iv()==1 and mu(3,L4)==la and mu(3,mul(X,L4))==a*la
 cols=[]
 for j in range(3):
  U=[K()]*j+G;s=mu(4,U)/la;r0=-mu(3,U)+s*mu(3,L3);r1=-mu(3,mul(X,U))+s*mu(3,mul(X,L3))
  slope=(a*r0-r1)/(a*m0-m1);const=(r0-m0*slope)/la
  J=[-s-c*slope,slope];k=add(add(U,mul(J,L3)),sc(L4,const))
  assert ev(J,c)==-s and not mu(3,k) and not mu(3,mul(X,k))
  cols.append([mu(2,[K()]*i+k)for i in range(3)])
 rows=list(map(list,zip(*cols)));assert not any(rows[0]) and not any(r[0]for r in rows)
 z=rows[1][1]*rows[2][2]-rows[1][2]*rows[2][1];assert z*z.iv()==1
 return dt,rows,z
def run(pr=True):
 from hashlib import sha256
 dt,rows,z=exact()
 if pr:
  h=sha256(''.join(str(v.v)+'\n'for v in [dt]+sum(rows,[])+[z]).encode()).hexdigest()
  print('original K: all three first R2 residuals zero; the U=G column vanishes at all three R2 marks; the XG/X²G lower minor is a unit; eleven K coefficients digest',h)
 out=[]
 for p,q in ((191,138),(233,35)):
  def red(k):
   return sum(int(v.p)*pow(int(v.q),-1,p)*pow(q,i,p)for i,v in enumerate(k.v))%p
  A=[[red(k)for k in r]for r in rows];v=red(z);t=red(dt);assert v and t and (A[1][1]*A[2][2]-A[1][2]*A[2][1])%p==v
  if pr:print('checked simple diagonal place',p,q,'fourth calibration determinant',t,'three full-pencil mark rows',A,'signed 2x2 determinant',v)
  out.append((p,t,A,v))
 return out
if __name__=='__main__':run()
