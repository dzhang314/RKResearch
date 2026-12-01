"""A polynomial raw fourth-row tap solve and a rank-nine multiplication test on the actual pair of cubics."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F,fq_default_ctx as FF,fmpz_mod_poly_ctx as PC,fq_default_poly_ctx as FP
import json
R=Path(__file__).resolve().parent;m=SourceFileLoader('rooted',str(R.parent/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent/direct.py')).load_module()
def rank(M):
 M=[list(r)for r in M];n=len(M)
 for i in range(n):
  j=next(j for j in range(i,n)if not M[j][i].is_zero());M[i],M[j]=M[j],M[i];p=M[i][i]
  for j in range(i+1,n):
   q=M[j][i]/p;M[j]=[a-q*b for a,b in zip(M[j],M[i])]
 return n
def site(z):
 p=z['p'];g=z['g'];u=F([0,1],p);q=m.qco(g,u,u);h=g**4*u**6*(u-1)**4*(u-2)**2;S,r=divmod(q[0]*q[3]-q[1]*q[2],h**3*168955354770571264);assert r.is_zero()and S.degree()==36 and list(map(int,S))==z['S']
 fs=sorted(S.factor()[1],key=lambda t:(t[0].degree(),list(map(int,t[0]))))
 for(f,e),w in zip(fs,z['parts']):
  assert list(map(int,f))==w['factor']and e==w['mult']and all((h%f).is_zero()for h in q)==w['lost']
  if f.degree()==1:K=FF(p,1);u=K(-int(f[0])*pow(int(f[1]),-1,p)%p)
  else:K=FF(modulus=PC(p)(list(map(int,f))),var='u');u=K.gen()
  P=FP(K);G=K(g);Y=P.gen();one=K(1);zero=K(0);x=Y/G;b=1+2*u-u*u;k=4*u-b*(2-u);tap=2*u*(3*u-2)/k;d=[one,b,1+4*u-4*u*u+2*u*tap];cs=[G,G*(1+u),G*(1+2*u)]
  L=lambda y:70*y**4-140*y**3+90*y**2-20*y+1
  def lag(v):
   p=P.zero()
   for j,c in enumerate(cs):
    tt=P.one()
    for i,c0 in enumerate(cs):
     if i!=j:tt=tt*(Y-c0)/(c-c0)
    p+=tt*v[j]
   return p
  pf,df=lag([L(c)/h for c,h in zip(cs,d)]),lag(d);pr=pf(1-Y);dr=df(1-Y)
  # Raw reflection even and odd coefficients, in a shifted basis evaluated by polynomial composition.
  pe=pf(Y+one/2);de=df(Y+one/2);assert not (pe[0]*de[2]-pe[2]*de[0]).is_zero()and not de[1].is_zero()
  B=pe[1]/de[1];A=pf-B*df;assert pr-B*dr==A and list(map(int,B.to_list()))==w['B']
  # The C2 value at the fourth stage from three genuine normalized taps, without interpolating the defect primitive.
  H=[zero,u,2*u];YY=[zero,zero,u*tap];off=x-1;MM=[[P.one()]*3,[2*z*z-y-off*z for z,y in zip(H,YY)],[off*z-b*dd/2 for z,dd in zip(H,d)]]
  rhs=[off,P.zero(),-off*(one/2+off-off**2/2)];D=m.det(MM);N=(1+2*off-off**2)*D
  for j,h in enumerate(H):N+=2*h*m.det([list(row[:j])+[rhs[i]]+list(row[j+1:])for i,row in enumerate(MM)])
  raw=L(Y)*D**2-A*N*D-B*N**2;early=(Y-cs[0])*(Y-cs[1])*(Y-cs[2]);Q,r=divmod(raw,early);assert r.is_zero()and Q.degree()==3 and D.gcd(early).is_one() and D.gcd(Q).is_one();Q=Q.monic();enc=lambda f:[list(map(int,c.to_list()))for c in f]
  assert enc(Q)==w['Q']
  raw0=[m.coefficients(g,u,u,a,d)[0]for a,d in [(0,0),(1,0),(0,1),(1,1)]]
  t0,t1,t2,t3=raw0;t1,t2,t3=t1-t0,t2-t0,t3-t1-t2+t0
  mat=[]
  for i in range(3):
   for j in range(3):
    a=Y**i;b0=Y**j;axy=(a*Y)%Q;bxy=(b0*Y)%Q
    mat.append([t0*a[ci]*b0[cj]+t1*axy[ci]*b0[cj]+t2*a[ci]*bxy[cj]+t3*axy[ci]*bxy[cj]for ci in range(3)for cj in range(3)])
  assert rank(mat)==9
 print('literal rooted degree-36 complete place',p,g,'all true fourth tap cubics, and raw bilinear multiplication invertible on all nine ordered cubic pairs including the rank-lost sector')
if __name__=='__main__':
 for z in json.loads((R/'controls.json').read_text()):site(z)
