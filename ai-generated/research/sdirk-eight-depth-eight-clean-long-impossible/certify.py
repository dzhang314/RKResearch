"""Monic divisor, actual signed height two, and both complete places of the original quadratic/degree-42 field."""
from math import prod
from itertools import combinations
from functools import reduce
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import nmod_poly as F,nmod_mpoly_ctx as MC
import sys,json
R=Path(__file__).resolve().parent;prev=SourceFileLoader('cleanLongCollision',str(R.parent/'sdirk-eight-depth-eight-clean-long-donor-collisions/certify.py')).load_module()
def determinant(z):
 a,b,c=z;return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def matrix(p,v,g,cs,n):
 K=MC.get(('s','m'),p);s,m=K.gens();I=K.constant(1);O=K.constant(0);inv=lambda a:pow(int(a),-1,p);T=(2-4*g)%p;c=cs[-1];J=F([0,1],p);P=prod((J-r for r in cs),start=F([1],p));pe=[int(P.derivative()(r))for r in cs];js=list(range(6));M=[[r**i for r in cs[:-1]]for i in js];u,vs,ms=[prev.lins(M,b,p)for b in ([inv(j+3)-T*inv(j+2)for j in js],[inv(j+1)for j in js],[-c**j for j in js])]
 w=[a+b*s+d*m for a,b,d in zip(u,vs,ms)]+[m];q=[s+r*r-T*r for r in cs];integ=lambda f:sum(int(a)*inv(i+1)for i,a in enumerate(f))%p;k0=integ(P);k1=integ(J*P);W=sum((int(P[i])*sum((J**(i-1-j)*inv(j+1)for j in range(i)),F([],p))for i in range(1,8)),F([],p));lr=m*pe[-1]-q[-1]*int(W(c))-k0*c
 assert all((b*e-qi*int(W(r))-k0*r-lr).is_zero()for b,e,r,qi in zip(w,pe,cs,q))
 rt=[O]*4
 for i,r in enumerate(cs[:4]):
  pi=prod((J-z for z in cs[:4]if z!=r),start=F([1],p));factor=w[i]*(pe[i]*n[i]*inv(pi(r)));rt=[b+int(pi[j])*factor for j,b in enumerate(rt)]
 t=[sum((a*r**i for i,a in enumerate(rt)),O)*inv(h)for r,h in zip(cs,pe)];quo=[rt[2]+T*rt[3],rt[3]];r0=rt[0]-s*quo[0];r1=rt[1]+T*quo[0]-s*quo[1];be=1+q[-1]*inv(g*g)
 H=[[lr,c*lr+k0*s,r0],[K.constant(k0),k0*(c-T)-lr,r1],[m,O,be*t[-1]]]
 UU=prod(w[4:],start=I)
 for j in (0,1):
  fac=[ni*UU*inv(e)*z**j for ni,e,z in zip(n,pe,cs)]+[tt*(UU//wi)*inv(e)*z**j for tt,wi,e,z in zip(t[4:],w[4:],pe[4:],cs[4:])]
  H.append([sum((-int(W(z))*h for h,z in zip(fac,cs)),O),sum(((k0-int(W(z))*(c-z))*h for h,z in zip(fac,cs)),O),-sum(((quo[0]+quo[1]*z)*h for h,z in zip(fac,cs)),O)])
 x=(c-cs[5])*inv(g)%p;Kx=(4+be)*x-4*be;Jx=2*x*(be-1-2*x+x*x);D=-x**3+6*x*x-3*x-4;assert (Kx*(1+2*x-x*x)+2*Jx-be*D).is_zero()
 H.append([D*w[5],(c-cs[5])*D*w[5],Kx*t[5]])
 return H,(T*c-c*c-g*g)%p
def specialize(f,s,p):
 return F([sum(int(a)*pow(s,i,p)for(i,j),a in f.to_dict().items()if j==k)for k in range(f.degrees()[1]+1)],p)
def controls(p,H,bs):
 indices=((0,1,2),(0,1,5),(0,1,3),(0,2,5));A,B,C,D=[determinant([H[i]for i in ij])for ij in indices]
 assert all(t.total_degree()==4 and t.degrees()==(4,3)for t in (A,B,D));assert C.total_degree()==5
 rr=[specialize(A.resultant(t,0),0,p)for t in (B,C,D)];gg=rr[0].gcd(rr[1]);assert [r.degree()for r in rr]==[15,20,15]and gg.degree()==5 and gg.gcd(rr[2]).is_one()
 r=[specialize(H[i][1]*H[j][2]-H[j][1]*H[i][2],bs,p)for(i,j)in ((0,1),(0,3),(0,4))];assert r[0].degree()==2 and r[0].gcd(r[1]).is_one()and r[0].gcd(r[2]).is_one()
 print('place',p,'nonzero short coefficient: integral sink/product guards',rr[0].degree(),int(rr[0][15]),int(A.to_dict()[(4,0)]),'projected gcd degrees',[15,5,0]);print('zero short coefficient: product',bs,'integral quadratic',list(map(int,r[0])),'independent square gcds 0,0')
 job=lambda a,b:[p,list(map(int,a)),list(map(int,b))]
 return {'m':[list(map(int,f))for f in rr],'eta0':[list(map(int,f))for f in r],'units':[job(gg,rr[2]),job(r[0],r[1]),job(r[0],r[2])]}
def go():
 out={}
 for p,v,g in ((1009,571,895),(1031,474,292)):out[str(p)]=controls(p,*matrix(p,v,g,*prev.head(p,v,g)))
 return out
if __name__=='__main__':
 dat=json.dumps(go(),separators=(',',':'))+'\n';f=R/'controls.json'
 if '--emit'in sys.argv:f.write_text(dat)
 else:assert f.read_text()==dat
