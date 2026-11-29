from flint import fmpq_poly as P, fmpq as F, arb,ctx
from itertools import permutations
from pathlib import Path
from math import prod
ctx.prec=512
from mixed_projection import FACTORS,CONTACT
assert __debug__
rp=P([0,1])
def R4(x):return 42*x**4-84*x**3+56*x*x-14*x+1
def R5(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
line=R4(rp)*R5(rp-F(1,2))-R5(rp)*R4(rp-F(1,2))
cont=CONTACT
def rtype(a):
 if line%a==0:return "linear-shaped"
 if cont%a==0:return "contact-shaped"
 return "other"

def zn(x):return int(x>0)-int(x<0)
def ev(p,x):
 out=arb(0)
 for a in p[::-1]:out=out*x+a
 return out
def coefprod(roots):
 out=[arb(1)]
 for r in roots:out=[-r*out[0]]+[out[j-1]-r*out[j] for j in range(1,len(out))]+[out[-1]]
 return out
def divlin(cc,a):
 r=[arb(0)]*(len(cc)-1);r[-1]=cc[-1]
 for j in range(len(r)-2,-1,-1):r[j]=cc[j+1]+a*r[j+1]
 return r
def iso(p):
 cb=2+int(max(float(abs(x).upper()) for x in p[:-1]))
 assert all(v<cb-1 for v in map(abs,p[:-1]))
 cb=max(4,cb)
 for vox in (1024,4096,16384):
  prev=None;ret=[]
  grid=[F(-cb)]+[F(k,vox) for k in range(-vox,2*vox+1)]+[F(cb)]
  for q in grid:
   z=zn(ev(p,arb(q)))
   if not z:continue
   if prev and z!=prev[1]:
    a,b=prev[0],q;za=prev[1]
    for _ in range(250):
      m=(a+b)/2;zm=zn(ev(p,arb(m)))
      if not zm:break
      if zm==za:a=m
      else:b=m
    ret.append(arb(arb((a+b)/2),arb((b-a)/2)))
   prev=(q,z)
  if len(ret)==4 and all(a<b for a,b in zip(ret,ret[1:])):return ret
 raise AssertionError('four clean roots not enclosed')

def Qc(r,th):
 y=1-th;A=6*r*r-16*r+12;d=A-6*y*y;n=2*A+6*y*(2*r-3)
 q2=12*(2*r+2*y-3)
 return [q2+3*d-n*y,-2*q2-3*d,q2],d

roots=[]
for pol,n in FACTORS:
 if pol.degree()>72:continue
 rr=[]
 isolated=pol.complex_roots()
 assert len(isolated)==pol.degree()
 assert all(not a.overlaps(b) for i,(a,_) in enumerate(isolated) for b,_ in isolated[i+1:])
 for z,m in isolated:
  assert m==1
  if z.imag.is_zero():rr.append(z.real)
  else:assert zn(z.imag)
 print(rtype(pol),pol.degree(),len(rr),flush=True)
 for x in sorted(rr,key=lambda x:x.mid()):roots.append((rtype(pol),x))

assert len(roots)==28
count={'linear':0,'contact':0,'mixed':0,'chrono':0,'open':0}
for ii,(rt,r) in enumerate(roots,1):
 assert zn(R4(r)) and zn(r) and zn(r-1)
 vj=R5(r)/R4(r)
 J=[(-1-vj)/132,(20+14*vj)/132,(-120-56*vj)/132,(300+84*vj)/132,
    (-330-42*vj)/132,arb(1)]
 roots4=iso(divlin(J,r))
 pointContact=None
 pointLinear=None
 if rt=="contact-shaped":
  poss=[(i,j) for i,j in permutations(range(4),2)
        if not zn(ev(Qc(r,roots4[i])[0],roots4[j]))]
  assert len(poss)==1
  pointContact=poss[0][0]   # both available beta/a labels allocated among other roots
 if rt=="linear-shaped":
  poss=[i for i,z in enumerate(roots4) if z.overlaps(r-F(1,2))]
  assert len(poss)==1
  pointLinear=poss[0]
 row=[]
 for jj,(it,is_,iu,iv) in enumerate(permutations(range(4)),1):
  th,s,u,v=map(lambda t:roots4[t],(it,is_,iu,iv))
  if it==pointLinear:
    count['linear']+=1;row.append("L");continue
  if it==pointContact:
    count['contact']+=1;row.append("C");continue
  xs=(arb(0),r,s,u,v,th,arb(1))
  assert all(zn(x-y) for i,x in enumerate(xs) for y in xs[:i])
  Q,d=Qc(r,th)
  assert zn(d) and zn(Q[2])
  if not all(zn(ev(Q,x)) for x in xs):
   print("UNGUARDED",ii,rt,jj,(it,is_,iu,iv),[zn(ev(Q,x)) for x in xs],flush=True)
   count['open']+=1;row.append("?");continue
  H=coefprod(xs)
  K=[sum(H[k]/(k-i) for k in range(i+1,8)) for i in range(7)]
  def Rem(p):
    p=list(p)
    for i in range(len(p)-1,1,-1):
     b=p[i]/Q[2]
     for j in range(3):p[i+j-2]-=b*Q[j]
    return p[:2]
  def I(k,x):return sum(q*x**(j+k+1)/(j+k+1) for j,q in enumerate(Q))
  def JB(k,x):return I(k,1)-I(k,x)
  a,b=[Rem(divlin(divlin(H,0),a)) for a in (r,s)]
  c,e=[Rem(divlin(divlin(H,1),a)) for a in (th,v)]
  m0=ev(K,r)*(-I(2,r))/r
  m1=ev(K,s)*(r*I(1,s)-I(2,s))/s
  n0=ev(K,th)*(JB(0,th)-JB(2,th))/(th-1)
  n1=ev(K,v)*((th+1)*JB(1,v)-th*JB(0,v)-JB(2,v))/(v-1)
  E=[b[1]*m0-a[1]*m1,a[0]*m1-b[0]*m0]
  G=[e[1]*n0-c[1]*n1,c[0]*n1-e[0]*n0]
  W=E[0]*G[1]-E[1]*G[0]
  if zn(W):
   count['mixed']+=1;row.append("M+" if W>0 else "M-");continue
  def test(leave):
    B=coefprod([arb(0),r,s,leave])
    q=Rem(B);t=Rem([arb(0)]+B)
    a=sum(e*z for e,z in zip(E,t));b=-sum(e*z for e,z in zip(E,q))
    return [a*B[0]]+[a*B[i]+b*B[i-1] for i in range(1,len(B))]+[b*B[-1]]
  Pu,Pv=test(v),test(u)
  def ir(x):return [sum(a*x**i/(i+1) for i,a in enumerate(P)) for P in (Pu,Pv)]
  a,b=ir(r);c,d=ir(s);e,f=ir(u)
  h,j,k=R4(r),R4(s),R4(u)
  Z=a*(d*k-j*f)-b*(c*k-j*e)+h*(c*f-d*e)
  if zn(Z):
    count['chrono']+=1;row.append("G+" if Z>0 else "G-");continue
  count['open']+=1
  row.append('?')
  print('OPEN',ii,rt,jj,(it,is_,iu,iv),r.str(14),th.str(14),flush=True)
 print(ii,' '.join(row),flush=True)
assert count=={'linear':48,'contact':120,'mixed':504,'chrono':0,'open':0}
print("672 tested marked orders: 48 linear matches, 120 contact matches, "
      "504 strictly signed nonzero mixed determinants, 0 unresolved.")
