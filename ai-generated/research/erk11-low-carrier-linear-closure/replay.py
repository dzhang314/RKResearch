from flint import fmpq_poly as P,fmpq as F,arb,ctx
from itertools import permutations
assert __debug__
ctx.prec=384
def R4(x):return 42*x**4-84*x**3+56*x*x-14*x+1
def R5(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
rp=P([0,1]);A=R4(rp);D=R5(rp)
g=A*R5(rp-F(1,2))-D*R4(rp-F(1,2))
h=A*R5(F(2,3)*rp)-D*R4(F(2,3)*rp)
assert g.degree()==8 and g.gcd(h)==1
prim=P([545,-9282,59756,-200700,394626,-471744,337680,-133056,22176])
assert g*prim.leading_coefficient()==prim*g.leading_coefficient()
print("Primitive degree-eight Jacobi calibration; exact no-contact gcd 1.")
pairs=g.complex_roots()
assert len(pairs)==8 and all(m==1 and z.imag.is_zero() for z,m in pairs)
rr=sorted([z.real for z,m in pairs],key=lambda z:z.mid())
assert all(a<b for a,b in zip(rr,rr[1:]))
def zn(x):return int(x>0)-int(x<0)
def coefprod(roots):
 out=[arb(1)]
 for r in roots:out=[-r*out[0]]+[out[j-1]-r*out[j] for j in range(1,len(out))]+[out[-1]]
 return out
def divlin(cc,a):
 r=[arb(0)]*(len(cc)-1);r[-1]=cc[-1]
 for j in range(len(r)-2,-1,-1):r[j]=cc[j+1]+a*r[j+1]
 return r
def ev(p,x):
 out=arb(0)
 for a in p[::-1]:out=out*x+a
 return out
def iso(p):
 prev=None;ret=[]
 for k in range(-4000,4001):
  q=F(k,1000);z=zn(ev(p,arb(q)))
  if not z:continue
  if prev and z!=prev[1]:
    a,b=prev[0],q;za=prev[1]
    for _ in range(200):
      m=(a+b)/2;zm=zn(ev(p,arb(m)))
      if not zm:break
      if zm==za:a=m
      else:b=m
    ret.append(arb(arb((a+b)/2),arb((b-a)/2)))
  prev=(q,z)
 assert len(ret)==3 and all(a<b for a,b in zip(ret,ret[1:]))
 return ret

count=0
for ir,r in enumerate(rr,1):
 th=r-F(1,2);alpha=2*r/3
 assert zn(r) and zn(R4(r)) and zn(1-th)
 v=R5(r)/R4(r)
 J=[(-1-v)/132,(20+14*v)/132,(-120-56*v)/132,(300+84*v)/132,(-330-42*v)/132,arb(1)]
 more=iso(divlin(divlin(J,r),th))
 Q=[-alpha,arb(1)]
 def I(j,x):return sum(c*x**(i+j+1)/(i+j+1) for i,c in enumerate(Q))
 def Jm(j,x):return I(j,1)-I(j,x)
 for j,(s,u,v) in enumerate(permutations(more),1):
  xs=(arb(0),r,s,u,v,th,arb(1))
  assert all(zn(x-y) for i,x in enumerate(xs) for y in xs[:i])
  assert all(zn(x-alpha) for x in xs)
  H=coefprod(xs)
  KK=[sum(H[k]/(k-i) for k in range(i+1,8)) for i in range(7)]
  f0=ev(KK,r)*(-I(2,r))/r
  f1=ev(KK,s)*(r*I(1,s)-I(2,s))/s
  g0=ev(KK,th)*(Jm(0,th)-Jm(2,th))/(th-1)
  g1=ev(KK,v)*((th+1)*Jm(1,v)-th*Jm(0,v)-Jm(2,v))/(v-1)
  a,b=[ev(divlin(divlin(H,0),a),alpha) for a in (r,s)]
  c,d=[ev(divlin(divlin(H,1),a),alpha) for a in (th,v)]
  e0,e1=b*f0-a*f1,f1-f0
  f0,f1=d*g0-c*g1,g1-g0
  Z=e0*f1-e1*f0
  assert zn(Z)
  print(ir,j,'+' if zn(Z)>0 else '-',Z.str(8),flush=True)
  count+=1
assert count==48
print('Rejected all 48 chronological real fibres.')
