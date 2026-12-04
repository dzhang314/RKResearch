"""Exact cleared Bezout cofactors for the single even-minor projection."""
import argparse,hashlib,json,os,sys
from pathlib import Path
from flint import fmpq_poly as Q, fmpz_poly as Z
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path);a=p.parse_args()
native=Path(os.environ['RK_NATIVE_DIR']);r=native.parent.parent.parent/'research';sys.path.insert(0,str(r/'sdirk-eight-depth-nine-equal-lost-eight-candidates'));import algebraic
G,U,D,_,M=algebraic.build(0,1);E=M['parE']//(16*G*U**4);assert E*(16*G*U**4)==M['parE']
P=D.resultant(E,1);data=P.to_dict();J=Z([int(data.get((i,0),0))for i in range(P.degrees()[0]+1)]);x=Z([0,1]);Q0,rem=divmod(J,x**6);assert not rem and Q0[0] and Q0.degree()==70
c=int(Q0.content());R=Q0//c;assert c and J==c*x**6*R

def coefficients(f):
    d=f.to_dict();x,y=f.degrees();return [Z([int(d.get((i,j),0))for i in range(x+1)])for j in range(y+1)]
D0=coefficients(D);E0=coefficients(E);m=len(D0)-1;n=len(E0)-1
assert (m,n)==(6,8)
points=[];vals=[];base=Q([1]); XD=Q([0,1]); C=[Q([])for i in range(n+m)]
# Degree bounds follow by deleting one D or one E column in the Sylvester matrix.
bound=max((n-1)*D.degrees()[0]+m*E.degrees()[0],n*D.degrees()[0]+(m-1)*E.degrees()[0]);assert bound==81
for g in range(1,200):
    rv=J(g);F=Q([int(z(g))for z in D0]);H=Q([int(z(g))for z in E0]);
    if not rv or F.degree()!=m or H.degree()!=n:continue
    e,A,B=F.xgcd(H);assert e==1
    A*=int(rv);B*=int(rv);assert A*F+B*H==int(rv)
    V=[A[i]for i in range(n)]+[B[i]for i in range(m)];assert all(v.denominator==1 for v in V)
    scale=base(g);assert scale
    for t,v in enumerate(V):C[t]+=base*((v-C[t](g))/scale)
    points.append(g);base*=XD-g
    if len(points)==bound+1:break
assert len(points)==bound+1 and all(x.denominator==1 for q in C for x in q)
Qd=sum(int(e)*G**i*U**j for j,q in enumerate(C[:n])for i,e in enumerate(q))
Qe=sum(int(e)*G**i*U**j for j,q in enumerate(C[n:])for i,e in enumerate(q))
assert Qd*D+Qe*E==P
# Independent plain-integer coefficient check of the whole projection identity.
V={}
for d,q in ((D,Qd),(E,Qe)):
 for (i,j),a0 in d.to_dict().items():
  for (k,l),a1 in q.to_dict().items():V[(i+k,j+l)]=V.get((i+k,j+l),0)+int(a0)*int(a1)
assert {ij:z for ij,z in V.items()if z}=={ij:int(z)for ij,z in P.to_dict().items()}
pack=lambda f:[[int(i),int(j),int(z)]for(i,j),z in sorted(f.to_dict().items())]; L=lambda f:sum(abs(int(z))for z in f.coeffs())
guard=L(D)*L(Qd)+L(E)*L(Qe)+L(P)
blob=json.dumps({'strict_deflated_projection':[int(z)for z in R],'content':c,'g_power':6,'quotD':pack(Qd),'quotE':pack(Qe),'number_of_interpolation_nodes':len(points),'coefficient_absolute_sum_bound':guard},sort_keys=True,separators=(',',':'))+'\n'
if a.output:a.output.write_text(blob)
print('exact integer identity Q_D·D+Q_E·E*=163840 g^6 R_70; interpolation points',len(points),'multiplier bidegrees',Qd.degrees(),Qe.degrees())
print('coefficient L1 bit bound',guard.bit_length(),'witness sha256',hashlib.sha256(blob.encode()).hexdigest())
