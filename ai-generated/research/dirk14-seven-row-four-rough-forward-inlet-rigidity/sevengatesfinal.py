from flint import fmpq_mpoly_ctx
from math import prod
ctx=fmpq_mpoly_ctx.get(['r','x','y','z','e']);c=ctx.constant
class K:
 __slots__=('n','d')
 def __init__(k,n=0,d=None):
  if isinstance(n,K)and d is None:k.n=n.n;k.d=n.d;return
  if not hasattr(n,'gcd'):n=c(n)
  if d is None:d=c(1)
  elif not hasattr(d,'gcd'):d=c(d)
  h=n.gcd(d);n=n//h;d=d//h;u=d.leading_coefficient();k.n=n/u;k.d=d/u
 def __add__(a,b):
  b=K(b);return K(a.n*b.d+b.n*a.d,a.d*b.d)
 __radd__=__add__
 def __neg__(a):return K(-a.n,a.d)
 def __sub__(a,b):return a+(-K(b))
 def __rsub__(a,b):return K(b)-a
 def __mul__(a,b):
  b=K(b);return K(a.n*b.n,a.d*b.d)
 __rmul__=__mul__
 def __truediv__(a,b):
  b=K(b);return K(a.n*b.d,a.d*b.n)
 def __rtruediv__(a,b):return K(b)/a
 def __pow__(a,n):return K(a.n**n,a.d**n)
 def __repr__(a):return str(a.n)+'/('+str(a.d)+')'
r,x,y,z,e=map(K,ctx.gens());one=K(1);zero=K(0)
def hull(xs):
 p=[one]
 for z in xs:p=[a-b*z for a,b in zip([zero]+p,p+[zero])]
 return p
def ev(p,x):return sum((z*x**j for j,z in enumerate(p)),zero)
def mom(p,x):return sum((z*x**(j+1)/(j+1)for j,z in enumerate(p)),zero)
def interp(xs,ys):
 q=[zero]*len(xs)
 for i,z in enumerate(xs):
  if ys[i].n.is_zero():continue
  p=hull([t for j,t in enumerate(xs)if j!=i]);v=ys[i]/ev(p,z)
  q=[a+k*v for a,k in zip(q,p)]
 return q
def quad(xs,x,k0=0,k1=0):
 q=[]
 for j,t in enumerate(xs):
  p=hull([k for i,k in enumerate(xs)if i!=j]);q.append((mom(p,x)+(p[3]*k0 if len(p)>3 else 0)+(p[4]*k1 if len(p)>4 else 0))/ev(p,t))
 return q
def lin(ys,y):return ys[0]+(ys[1]-ys[0])*(y-1)/(x-1)
def prodv(s,t):return sum((a*b for a,b in zip(s,t)),zero)
def early():
 h=r**3/6;fr=h*r/2;ns=[zero,r,one];w1=quad(ns,one);f1=h*w1[1];ka=(prodv(w1,[u**3 for u in ns])-one/4)/f1
 nd=ns+[x];p=hull([zero,one,x]);fx=mom(p,x)/(ev(p,r)/h-ka);w2=quad(nd,x,ka*fx)
 b1=(prodv(w1,[u**4 for u in ns])-one/5)/f1;b2=(prodv(w2,[u**4 for u in nd])-x**5/5)/fx
 l1=prodv(w1,[zero,fr,f1])/f1;l2=prodv(w2,[zero,fr,f1,fx])/fx
 return h,fr,f1,fx,ka,[b1,b2],[l1,l2]
h,fr,f1,fx,ka,bb,ll=early()
def gate5(y):
 B=lin(bb,y);L=lin(ll,y);p=hull([zero,one,x,y]);T=ev(p,r)/h-B+(one+x+y)*ka;fy=mom(p,y)/T
 ns=[zero,r,one,x,y];q=interp(ns,[zero,fr,f1,fx,fy]);U=mom(q,y)+fy*(ka*q[3]+B*q[4]-L)
 return fy,U,T
fy,U,T=gate5(y);facs=U.n.factor()[1]
S=[v for v,k in facs if k==2 and v.degrees()[2]==1];assert len(S)==1;S=S[0];ys=K(-S.subs({'y':0}),S.derivative('y'));fy,uz,TT=gate5(ys);assert uz.n.is_zero()
def gate6(z,F):
 B=lin(bb,z);L=lin(ll,z);q=interp([zero,one,x,ys,z],[zero,f1,fx,fy,F]);return mom(q,z)+F*(ka*q[3]+B*q[4]+(fr-ev(q,r))/h-L)
g0=gate6(z,zero);u1=gate6(z,one);u2=gate6(z,-one);ga=(u1+u2)/2-g0;gb=(u1-u2)/2;disc=gb**2-4*ga*g0
weights=quad([zero,one,x,ys,z,e],e)
ffx=fx/f1;ffy=fy/f1;w1,wx,wy,wz=weights[1:5];F=-(w1+wx*ffx+wy*ffy)/wz
clean=w1*(1-z)+wx*ffx*(x-z)+wy*ffy*(ys-z)
six=ga*f1*F**2+gb*F+g0/f1
def show(title,v):
 print(title,'coef, factors',[(str(k)if len(k)<72 else (len(k),k.degrees()),m)for k,m in v.n.factor()[1]],flush=True)
G=[u for u,v in clean.n.factor()[1]if u.degrees()[3]==1][0];zs=K(-G.subs({'z':0}),G.derivative('z'))
def rat_sub(v,z,jj):
 def ee(q):
  out=zero; vv=q.to_dict()
  for tup,a in vv.items():
   pp=one*a
   for k,p in enumerate(tup):
    if p:pp=pp*(z if k==jj else K(ctx.gen(k)))**p
   out=out+pp
  return out
 return ee(v.n)/ee(v.d)
def polynomial_evaluate(q,u,j):
 dp=q.degrees()[j];dct=q.to_dict();coef=[ctx.constant(0)for _ in range(dp+1)]
 for t,k in dct.items():
  t=list(t);v=t[j];t[j]=0;coef[v]+=ctx.from_dict({tuple(t):k})
 pol=sum((p*u.n**i*u.d**(dp-i)for i,p in enumerate(coef)),ctx.constant(0))
 return K(pol,u.d**dp)
def subrat(v,u,j):return polynomial_evaluate(v.n,u,j)/polynomial_evaluate(v.d,u,j)
sred=subrat(six,zs,3);wred=subrat(weights[-1],zs,3)

def fact_set(q):return {str(u):m for u,m in q.n.factor()[1]}
assert all(v.n.degrees()[0]==0 and v.d.degrees()[0]==0 for v in(ga*f1,gb,g0/f1,ffx,ffy,F))
assert (ys+x*(x+1)/(x*x-4*x+1)).n.is_zero()
assert all(k==1 and (v==ctx.gen(2)-1 or v==ctx.gen(1)-ctx.gen(2)) or (k,v.degrees())in ((2,(0,2,1,0,0)),(2,(1,0,0,0,0)),(3,(0,0,1,0,0))) for v,k in facs)
# After excluding endpoint zero and alias z=0,1,x,y, all four simple factors disappear.
pairs=sred.n.factor()[1];C4=[u for u,k in pairs if k==2];assert len(C4)==1;C4=C4[0]
assert str(C4) in fact_set(wred)
alias=[zs,zs-1,zs-x,zs-ys]
assert {str(v) for v,k in pairs}=={str(C4),str(ctx.gen(4))}|{str(v) for q in alias for v,k in q.n.factor()[1]}
assert str(C4) not in {str(v) for q in alias for v,k in q.n.factor()[1]}
def two_terms(p):return [(i[1],i[4],str(b))for i,b in p.to_dict().items()]
def get_formulas():
 vals=[(ys.n,ys.d),(zs.n,zs.d),(ffx.n,ffx.d),(ffy.n,ffy.d),(C4,c(1))]
 return [(two_terms(a),two_terms(b))for a,b in vals]
if __name__=='__main__':
 print('fifth new-site intrinsic numerator: multiplicities',[(v.degrees(),k)for v,k in facs]);print('sixth substituted numerator: four aliases, endpoint zero, clean diagonal squared:',[(v.degrees(),k)for v,k in pairs]);print('regular seventh row proved explicit; normalized marked shape independent of hidden clock')
