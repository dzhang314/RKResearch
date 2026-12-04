import hashlib,sys
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from flint import arb as A, arb_poly as P
packs={'fixed':('dirk14-six-consecutive-rough-independent-pole-order-thirteen','7d6edf4b8d623b7bb32766d8e993b7eb67fcc5fac064b9eb54aebcb41402c151'),'moving':('dirk14-moving-scalar-nine-adjoint-real-order-thirteen','77873c705f717f0b546c7592a845088a230c26407f678f6fc2de549abd131b0b'),'matched':('dirk14-six-before-measured-matched-compensator-order-thirteen','6dc4c0c52d607962b91555a7bb1e1ad212cbb4dd6906602586dd669eb0f3716d'),'seventh':('dirk14-seventh-rough-pearson-reduction-and-real-contact','efc68a6a6de43791227d21db48b45cd7c71ae8491c33339dc823041c53074c3f')}
def load0(name):
 p,pin=packs[name];prev=Path(__file__).resolve().parents[1]/p;assert hashlib.sha256((prev/'SHA256SUMS').read_bytes()).hexdigest()==pin
 for line in(prev/'SHA256SUMS').read_text().splitlines():
  dg,f=line.split();assert hashlib.sha256((prev/f).read_bytes()).hexdigest()==dg
 sys.path.insert(0,str(prev))
 if name=='fixed':
  with redirect_stdout(StringIO()):import completion as c
  return c.mm6,c.r,c.v,c.N
 if name=='moving':
  import closure as c
  with redirect_stdout(StringIO()):q=c.jet(c.sds,['.4818374478534893','.5722868734280101','-.8551644175781475','.23712602896792054'],0,True)
  return q['M6'],q['r'],q['v'],q['N']
 if name=='matched':
  import ninejoint as c
  U=c.proof()[0];q=c.model(c.D(c.a0),list(map(c.D,U)),True)
 else:
  import ninegate as c
  U=c.cert()[0];q=c.sy(list(map(c.D,U)),True)[0]
 N=[t.v for t in q['N']];N=N+[q['e'].v*N[-1]+q['M5'][6].v];return N,q['r'].v,q['v'].v,(1-q['n'].v)/q['d'].v
def run(case):
 M,r,v,N=load0(case);z=A(0);one=A(1);X=P([z,one]);h=X**2*(X-v)**2;R=X-r;ev=lambda p:sum((a*b for a,b in zip(p.coeffs(),M)),z);F=[ev(R*(h*X**j).derivative())for j in range(4)];P3=P([-F[3],3*F[2],-3*F[1],F[0]]);d,c,b,a=P3.coeffs();disc=18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d;assert 0 not in a and 0 not in disc
 f=P([F[2],-2*F[1],F[0]]);g=P([F[3],-2*F[2],F[1]]);assert all(0 in x for x in(P3-X*f+g).coeffs()) and all(0 in x for x in(P3.derivative()-3*f).coeffs())
 t=F[1]**2-F[0]*F[2];print(case,'coefficients ascending',*[x.str(9)for x in P3.coeffs()],'cubic discriminant',disc.str(11),'quarter derivative discriminant after dividing derivative by 3',t.str(10),'fixed-clock residuals',P3(N).str(8),f(N).str(8))
if __name__=='__main__':
 if len(sys.argv)>1:run(sys.argv[1])
 else:
  import subprocess
  for name in packs:subprocess.run([sys.executable,'-B',__file__,name],check=True)

