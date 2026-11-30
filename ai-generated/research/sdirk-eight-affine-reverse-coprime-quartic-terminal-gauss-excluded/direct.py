"""Independent: reconstruct the full missing cubic from the terminal derivative and three other Gauss rows."""
from flint import nmod_poly,fq_default_ctx,fq_default_poly_ctx
from itertools import product
from math import lcm,prod
from collections import Counter
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**j*z*det([r[:j]+r[j+1:] for r in M[1:]]) for j,z in enumerate(M[0])),M[0][0]*0)
def sol(M,r):
 z=det(M);assert not z.is_zero()
 return [det([[r[j] if k==i else x for k,x in enumerate(row)] for j,row in enumerate(M)])/z for i in range(len(M))]
def hor(cs,t):
 z=t*0
 for c in list(cs)[::-1]:z=z*t+c
 return z
def run(p,v,x,front,rear,gg0):
 I=lambda z:pow(z,-1,p);g=(1-x)%p;A=(2+2*v)%p;B=(2-2*v if front else 3+4*v)%p;m=(0 if front else (1+6*v)*I(2))%p;ha=(A-1)*I(2)%p;hb=(B-1-m)*I(2)%p
 z=nmod_poly([0,1],p);pol=[1,-20,90,-140,70];ll=lambda X:hor(pol,X);l=ll(z);slope=(ll(g*B)*I(hb)-ll(g*A)*I(ha))*I(g*(B-A))%p;q=lambda X:(ll(g*A)*I(ha))%p+slope*(X-g*A)
 M=[[z*0+1,z*0+1,z*0+1],[z*0+1,z*0+A,z*0+B],[z*0+2*I(3),z*0+A*A,z*0+B*B]]
 e4=[z-1,z*z*I(2)-z,z**3*I(3)-z*z];DM=det(M);f4=det([[e4[i],row[1],row[2]] for i,row in enumerate(M)])*I(int(DM[0]));S,r=divmod(f4*q(g*z)*I(2)-ll(g*z),(z-A)*(z-B));assert not r and S.degree()==2
 c=x-g*z;d=x-g*(2-z if rear else 2*z);k=1+2*z-z*z;H=-2+z+4*z*z-z**3;J=2+3*z-12*z*z+4*z**3;n,mr=(z*0+1,k) if rear else (H,-k*J)
 m3=[[z*0+1,z*0+x,z*0],[k*q(c),k*c*q(c),ll(c)],[mr*q(d),mr*d*q(d),n*ll(d)]]
 T,r=divmod(det(m3),k*(c-x)*(d-x)*(z-1 if rear else z));assert not r and T.degree()==(2 if rear else 5)
 out=Counter()
 for (fs,ns),(fu,nu) in product(S.factor()[1],T.factor()[1]):
  h=lcm(fs.degree(),fu.degree());K=fq_default_ctx(p,h,var='t');U=fq_default_poly_ctx(K);Z=U.gen();O=K(1);zz=K(0);sk=U(list(map(int,fs.coeffs()))).roots();uk=U(list(map(int,fu.coeffs()))).roots()
  for (s,_),(u,_) in product(sk,uk):
   aa,bb,ah,bh=map(K,(A,B,ha,hb));hs=ll(g*s)/q(g*s);c=x-g*u;d=x-g*(2-u if rear else 2*u);k=1+2*u-u*u;rho0=ll(c)/(q(c)*(c-x)*k);pegs=[g*aa,g*bb,g*s,c,d];rows=[];rhs=[]
   for j in gg0:
    t=K(j);ww=sum((K(pol[n])/(n-i)*t**i for i in range(4) for n in range(i+1,5)),zz);W=ww*prod((t-r for r in pegs),start=O);F=q(t)*(-rho0*q(t)+(int(l.derivative()(j)) if j==x else 0));rows.append([W,W*t,W*t*t,-F]);rhs.append(-W*t**3)
   d0,d1,d2,_=sol(rows,rhs);B3=U([d0,d1*K(g),d2*K(g)**2,K(g)**3]); assert B3.degree()==3
   M0,M1=s-1-2*hs,s*s/2-s-2*hs;sa=(bb*M0-M1)/(bb-aa);sb=M0-sa
   def evalrow(y,h,t,a,b):return [h,y*h,y**3-y**4/4+2*h+sum((q*x**3 for q,x in zip(a,t)),y*0),h+sum((q*x for q,x in zip(a,b)),y*0)]
   base=[evalrow(aa,ah,[],[],[]),evalrow(bb,bh,[aa],[K(m)],[ah]),evalrow(s,hs,[aa,bb],[sa,sb],[ah,bh])];nodes=(aa,bb,s);MM=[[t**i for t in nodes] for i in range(3)]
   def ex(HH):
    MY=[Z-1-2*HH,Z*Z/2-Z-2*HH,Z**3/3-Z*Z-4*HH/3];co=sol(MM,MY);return det(base+[evalrow(Z,HH,nodes,co,(ah,bh,hs))])
   E0,E1=ex(zz),ex(O);E=q(g*Z)*E0+ll(g*Z)*(E1-E0);assert B3.gcd(E).degree()==0;out['four-row Cramer cubic vs literal uncut fifth',E.degree()]+=1
 print('independent physical three-missing-peg solve',p,v,x,front,rear,sorted(out.items()),flush=True)
if __name__=='__main__':
 for p in (15233,15289):
  ga=sorted(int(x) for x,n in nmod_poly([1,-20,90,-140,70],p).roots());vv=[i for i in range(p) if 2*i*i%p==1]
  for v,x,f,re in product(vv,ga,(True,False),(True,False)):run(p,v,x,f,re,ga)
