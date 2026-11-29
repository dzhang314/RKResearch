"""Either selected terminal row, together with the literal noncubic fifth, has rank two."""
import sys
from pathlib import Path
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-unique-shape-rank'))
from rank import *
from time import monotonic
from math import gcd
def pgdiv(A,B):
 assert all(not (k[3] or k[4]) for k in B.to_dict())
 n=B.degrees()[2];lc=inv_constant(coeff(B,2,n));Q0=zero
 while A and A.degrees()[2]>=n:
  k=A.degrees()[2];v=red(coeff(A,2,k)*lc)*g**(k-n);Q0+=v;A=red(A-v*B)
 assert not A
 return Q0
def cubic(Y,Q, exact=True):
 n=Q.degrees()[4];assert Y.degrees()[4]==3 and n>=2
 a,b,c,d=[coeff(Y,4,j) for j in (3,2,1,0)]
 h,l,m=[coeff(Q,4,j) for j in (n,n-1,n-2)];pow0=one
 for j in reversed(range(n-2)):
  pow0=red(pow0*a);h,l,m=red(a*l-b*h),red(a*m-c*h),red(pow0*coeff(Q,4,j)-d*h)
 U=red(h*s*s+l*s+m);assert U.degrees()[4]==2; p0=syl(Y,U,4);den=red(pow0*pow0)
 if exact:
  v=pgdiv(p0,den);assert red(v*den)==p0;return v
 return p0,den
def get(j):
 M,gs,_,D,E,P=cal()
 Y=reduced(mat_minor(M[4],[coeff(v,3,0) for v in M[j]],[coeff(v,3,1) for v in M[j]]),'Y'+str(j))
 def line(pair):
  i,k=pair;return reduced(red(M[j][i]*M[4][k]-M[j][k]*M[4][i]),'line'+str((j,i,k)))
 pair0=line((0,1));pair1=line((0,2))
 other=1-j
 def mm(tag):return reduced(mat_minor(*(M[i] for i in sorted(tag))),str(tag))
 p2=mm((other,2,4));p3=mm((other,2,3))
 V=[reduced(syl(a,b,3),'projection '+str(i)) for i,(a,b) in enumerate(((pair0,p2),(pair0,p3),(pair1,p3),))]
 return Y,V
def mod2(F,p,tt,uu):
 ctx=nmod_mpoly_ctx.get(('g','s'),p);d={}
 for (t,u,g,z,s),a in F.to_dict().items():
  assert z==0 and int(a.q)%p
  k=g,s;d[k]=(d.get(k,0)+int(a.p)*pow(int(a.q),-1,p)*pow(tt,t,p)*pow(uu,u,p))%p
 return ctx.from_dict(d)
def uni(f,p):return nmod_poly([f.to_dict().get((i,0),0) for i in range(f.degrees()[0]+1)],p)
def check(j):
 Y,V=get(j)
 assert Y.degrees()[2:]==(9,0,3) and [v.degrees()[2:] for v in V]==[(34,0,17),(57,0,25),(69,0,33)]
 H=cubic(Y,V[0]);G,st0=rankzero()[0];gf=lft(G);sg=lft(st0)
 K,rem=divmod(H,g**10*gf**3)
 assert not rem and red(K*g**10*gf**3)==H and K.degrees()[2]==209 and coeff(K,2,0) and H.degrees()[2]==255
 co,rem=divmod(Y-at(Y,4,sg),s-sg);assert not rem and not red(at(Y,4,sg)%gf)
 co=red(co%gf);assert co.degrees()[4]==2 and not red((Y-(s-sg)*co)%gf)
 print('terminal',j,'exact degree-255 parent = gamma^10 * G0^3 * K209; fixed s degrees 3 and 17,25,33; residual quadratic identity proved')
 for p,tt,uu in [(1129,203,238),(1783,79,191)]:
  m=lambda P:mod2(P,p,tt,uu);k=uni(m(K),p);G0=uni(m(gf),p);CC=m(co);yy=m(Y)
  assert k.degree()==209 and G0.degree()==12 and yy.degrees()[1]==3 and CC.degrees()[1]==2
  P0=[];gcd12=G0
  for i,Q0 in enumerate(V):
   U=m(Q0);assert U.degrees()[1]==Q0.degrees()[4]
   P=uni(yy.resultant(U,1),p);R=uni(CC.resultant(U,1),p)
   if i==0:
    assert uni(m(H),p)==P
    T12=R%G0
   P0.append(P);gcd12=gcd12.gcd(R)
  assert [v.degree() for v in P0]==[255,396,504] and k.gcd(P0[1]).degree()==24 and k.gcd(P0[1]).gcd(P0[2])==1 and T12.gcd(G0)==1
  for lam in range(1,p):
   T=(P0[1]+lam*P0[2])%k
   if T.gcd(k)==1:break
  else:raise AssertionError
  for tag,X,XX in [('regular',k,T),('residual',G0,T12)]:
   h,a,b=X.xgcd(XX);assert h==1 and a*X+b*XX==1
   seq=[[int(q) for q in z.coeffs()] for z in (X,XX,a,b)]
   dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
   print('  terminal',j,p,tt,uu,tag,'lambda',lam if tag=='regular' else '-','degrees,LC',[(f.degree(),int(f.leading_coefficient())) for f in (X,XX)],'digest',dig)
   if p==1129 and args.vectors:print('VECTOR',residues(seq,p))
  print('  projected fixed-degree gamma probes', [v.degree() for v in P0],
        'regular joint degrees 209,24,0; residual 12,0')
if __name__=='__main__':
 for j in (0,1):check(j)
