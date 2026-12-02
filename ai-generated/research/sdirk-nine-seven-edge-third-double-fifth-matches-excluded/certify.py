from hull import *
from field import C,z,q,u,N,one,coef,dg
from original import redtext
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
from itertools import combinations
from hashlib import sha256
import json
PL=[(271,192),(1009,277)]
def det(A):
 if len(A)==1:return A[0][0]
 return sum((-1)**k*x*det([a[:k]+a[k+1:]for a in A[1:]])for k,x in enumerate(A[0]))
class Pair:
 F=None;s=None;v=None
 def __init__(self,a=0,b=0):
  if isinstance(a,Pair):self.a,self.b=a.a,a.b
  else:self.a=self.F(a)if isinstance(a,int)else a;self.b=self.F(b)if isinstance(b,int)else b
 def __add__(self,o):o=Pair(o);return Pair(self.a+o.a,self.b+o.b)
 __radd__=__add__
 def __neg__(self):return Pair(-self.a,-self.b)
 def __sub__(self,o):return self+-Pair(o)
 def __rsub__(self,o):return Pair(o)+(-self)
 def __mul__(self,o):o=Pair(o);return Pair(self.a*o.a-self.v*self.b*o.b,self.a*o.b+self.b*o.a+self.s*self.b*o.b)
 __rmul__=__mul__
 def norm(self):return self.a*(self.a+self.s*self.b)+self.v*self.b*self.b
 def __truediv__(self,o):o=Pair(o);n=o.norm();assert n!=0;return self*Pair((o.a+self.s*o.b)/n,-o.b/n)
 def __pow__(self,n):
  a=Pair(1);b=self
  while n:
   if n%2:a=a*b
   b=b*b;n//=2
  return a
def value(p,q0,up,z,F,ci,tau):
 O,one=F(0),F(1);(i,j)=ci;_,cfg=hull(F(q0),F(up),z,F,lambda k:one/k);old,D,Y,bb,L,m,c,I=cfg['old'],cfg['D'],cfg['Y'],cfg['B'](tau),cfg['L'],cfg['m'],cfg['old'][-1],cfg['I'];Fc=cfg['Fc_num']/cfg['sc'];assert D!=0 and all(a!=b for a,b in combinations(old,2))and Fc!=0
 S=[tau,-Y,D];L3=L(3);psi=lambda f:m(2,mul(S,f))-m(3,mul(bb,f));dc=psi(L3)/Fc;dd=[]
 for l in range(4):
  a=fac(old[:l]+old[l+1:4]);dd.append((psi(a)-dc*ev(a,c))/ev(a,old[l]))
 dd+=[dc]
 def blocks(sig,prod):
  E=[prod,-sig,one];ac=m(3,mul(E,L3))/Fc;A=[]
  for l in range(4):
   a=fac(old[:l]+old[l+1:4]);A.append((m(3,mul(a,E))-ac*ev(a,c))/ev(a,old[l]))
  A+=[ac];V=[ev(bb,h)*w+ev(E,h)*d for h,w,d in zip(old,A,dd)];return E,A,V
 if j<5:
  f=lambda a,b:[blocks(a,b)[2][l]for l in(i,j)];base=f(O,O);va=[r-v for r,v in zip(f(one,O),base)];vb=[r-v for r,v in zip(f(O,one),base)];piv=va[0]*vb[1]-va[1]*vb[0];assert piv!=0;s=(vb[0]*base[1]-vb[1]*base[0])/piv;t=(va[1]*base[0]-va[0]*base[1])/piv
 elif i<5:
  r=Y/D-old[i];f=lambda b:blocks(r+b,r*b)[2][i];piv=f(one)-f(O);assert piv!=0;s2=-f(O)/piv;s,t=r+s2,r*s2;assert ev(bb,r)==0
 else:s,t=Y/D,tau/D;assert bb[0]==bb[1]==0
 E,A,V=blocks(s,t);assert s*s!=4*t and all(ev(E,h)!=0 for h in old)
 W3=[u/ev(E,x)for u,x in zip(A,old)];W2=[u/ev(E,x)for u,x in zip(V,old)];m0=m(3,[one])-sum(W3);m1=m(3,[O,one])-sum(h*w for h,w in zip(old,W3));f0=m(3,L3)-Fc*W3[4];f1=m(3,[O]+L3)-c*Fc*W3[4]
 Pair.F=F;Pair.s=s;Pair.v=t;r=Pair(0,1);v=Pair(s)-r;pr=lambda f:[Pair(u)for u in f];wr=(Pair(m1)-v*m0)/(r-v);fr=(Pair(f1)-v*f0)/(r-v);wv=Pair(m0)-wr;fv=Pair(f0)-fr
 rows=[]
 for k,h,w,sw,gprod in [(k,Pair(h),Pair(w),Pair(v),Pair(v)*Pair((Fc if k==4 else O)-ev(L3,h)))for k,(h,w,v)in enumerate(zip(old,W3,W2))]+[(k,h,we,ev(pr(bb),h)*we,ev(pr(bb),h)*(ff-ev(pr(L3),h)*we))for k,h,we,ff in ((5,r,wr,fr),(6,v,wv,fv))]:
  l=Pair(I)-h;lp=ev(pr(L(2)),l);sp=ev(pr(S),h)
  wG=Pair(W3[k]*((Fc if k==4 else O)-ev(L3,old[k])))if k<5 else (fr if k==5 else fv)-ev(pr(L3),h)*w
  mark=(2*l-(l-4)*lp)*sw+3*lp*sp*w;rows.append([mark,l*mark,4*l*gprod,(l-4)*gprod-3*sp*wG])
 for ix in combinations(range(7),4):
  res=det([rows[k]for k in ix]).norm()
  if res!=0:return dict(s=list(map(int,s.polynomial())),t=list(map(int,t.polynomial())),ix=ix,unit=list(map(int,res.polynomial())))
 raise AssertionError("surviving original quartic signed rank")
def run(emit=False):
 root=Path(__file__).resolve().parent;forms,_=hull(C(q),C(u),z,C,lambda k:one/k);pp=[];data={};sha=sha256()
 for p,qp in PL:
  up=min(int(y)for y,e in P([-1,-2,1],p).roots());alpha=(qp+up)%p;dn=P([int(k.p)*pow(int(k.q),-1,p)%p for k in N],p);assert dn.degree()==16 and not dn(alpha) and dn.derivative()(alpha);pp.append((p,alpha));data[str(p)]=dict(q=qp,u=up,charts=[])
 for ci in cases():
  i,j=ci;pol,tau=forms(i,j);A=coef(pol);B=coef(tau);expected=(2 if 3 in(i,j)else 1)if j<5 else (5 if i==3 else 2)if i<5 else 1;assert len(A)==expected+1
  F,T=([redtext(repr(a),pp)for a in X]for X in(A,B));sha.update(repr(([repr(x)for x in A],[repr(x)for x in B])).encode())
  for l,(p,qv)in enumerate(PL):
   P0=P([v[l]for v in F],p);P1=P([v[l]for v in T],p);assert P0.degree()==expected and P0.gcd(P0.derivative()).is_one();parts=[];u0=data[str(p)]['u']
   for f,e in P0.factor()[1]:
    K=FC(modulus=PC(p)(list(map(int,f))),fq_type='FQ_NMOD');z0=K(list(map(int,P([0,1],p)%f)));t0=K(list(map(int,P1%f)));ob=value(p,qv,u0,z0,K,ci,t0);parts.append(dict(f=list(map(int,f)),tau=list(map(int,P1%f)),**ob))
   parts.sort(key=lambda a:(len(a['f']),a['f']));data[str(p)]['charts'].append(dict(ci=ci,cover=list(map(int,P0)),parts=parts));print('complete fifth collision stratum',p,ci,'original z degree',expected,'nonzero individual signed minor norm on fields',[len(t['f'])-1 for t in parts])
 out=json.dumps(data,sort_keys=True,separators=(',',':'))+'\n';f=root/'double-fifth.json';print('original equations coefficient digest',sha.hexdigest(),'archive',sha256(out.encode()).hexdigest())
 if emit:f.write_text(out)
 else:assert f.read_text()==out
if __name__=='__main__':run('--emit'in sys.argv)
