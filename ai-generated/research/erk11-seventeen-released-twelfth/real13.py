"""Exact thirteen-stage positive β4 prefix. Builds the physical tableau over
a checked (possibly reducible) cubic quotient of the Stepanov field, then
checks every ordinary rooted derivative against the fourth Beta functional."""
import next as nx
from replant import *
def sgn(v):
 if v==Z:return 0
 arr,d=v
 if not any(arr[1:]):return 1 if arr[0]>0 else -1
 bit=4 if any(arr[4:]) else 2 if any(arr[2:]) else 1
 a=norm([x if i<bit else 0 for i,x in enumerate(arr)],d);b=norm([arr[i+bit] if i<bit else 0 for i in range(8)],d)
 sa,sb=sgn(a),sgn(b);assert sb
 if not sa or sa==sb:return sb
 conj=tuple(-x if i&bit else x for i,x in enumerate(arr)),d;return sa*sgn(mul(v,conj))
def trim(a):
 a=list(a)
 while a and a[-1]==Z:a.pop()
 return a
def padd(a,b):return trim([add(a[i]if i<len(a)else Z,b[i]if i<len(b)else Z)for i in range(max(len(a),len(b)))])
def pneg(a):return [neg(x)for x in a]
def pscale(a,b):return trim([mul(x,b)for x in a])
def pmul(a,b):
 r=[Z]*(len(a)+len(b)-1) if a and b else []
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=add(r[i+j],mul(x,y))
 return trim(r)
def pqrem(a,b):
 a=trim(a);b=trim(b);ib=inv(b[-1]);q=[Z]*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  n=len(a)-len(b);k=mul(ib,a[-1]);q[n]=k;a=padd(a,pneg([Z]*n+pscale(b,k)))
 return trim(q),a
def pgcd(a,b):
 while b:q,r=pqrem(a,b);a,b=b,r
 return pscale(a,inv(a[-1]))
def pval(a,t):
 o=Z
 for a0 in reversed(a):o=add(mul(o,t),a0)
 return o
def divexact(a,b):
 q,r=pqrem(a,b);assert not r;return q
REM,p5,hh,M=nx.next13()
H=trim(REM[0][:7]);G=trim(REM[2][:7]);bb=[z[-1] for z in REM];t=rat(1,2);T0=rat(1,2);Ht=pval(H,t);Gt=pval(G,t);k=mul(bb[2],inv(bb[1]))
assert H==[Z,O,rat(-14),rat(56),rat(-84),rat(42)] and REM[0][-1]==Z and REM[1][:7]==[Z]+H and REM[1][-1]==rat(-1,332640)
assert all(not any(v!=Z for v in z[7:13])for z in REM[:3]) and REM[3][7:13]==H and bb[3]==rat(1,1663200)
X=[Z,O];xt=[neg(t),O]
eq=padd(pscale(G,Ht),pneg(pmul(padd([Gt],pscale(xt,mul(k,Ht))),H)))
oldg=pgcd(eq,H);rem=divexact(divexact(eq,oldg),xt);mod=pscale(rem,inv(rem[-1]));assert len(mod)==4
print('scalar polynomial exact degrees:',len(eq)-1,len(oldg)-1,len(mod)-1,flush=True)
isol=[(rat(370,1000),rat(371,1000)),(rat(675,1000),rat(676,1000)),(rat(880,1000),rat(881,1000))]
print('signs at three real intervals',[(sgn(pval(mod,a)),sgn(pval(mod,b)))for a,b in isol],flush=True);assert all(sgn(pval(mod,a))*sgn(pval(mod,b))==-1 for a,b in isol)
O1=[O];Z1=[];U=X
def lm(a,b):return pqrem(pmul(a,b),mod)[1] if len(a)+len(b)>=5 else pmul(a,b)
def li(a):
 u,v=mod,a;h,j=[],[O]
 while v:q,r=pqrem(u,v);u,v=v,r;h,j=j,padd(h,pneg(pmul(q,j)))
 assert len(u)==1;return pqrem(pscale(h,inv(u[0])),mod)[1]
def lp(a,n):
 o=O1
 for _ in range(n):o=lm(o,a)
 return o
def lv(p,x):
 z=[]
 for c in reversed(p):z=padd(lm(z,x),[c])
 return z
def ld(a,b):
 res=[]
 for x,y in zip(a,b):res=padd(res,lm(x,y))
 return res
HU=lv(H,U);A=lm([bb[1]],li([t,neg(O)]));Wt=pscale(A,inv(Ht));Wu=pneg(lm(A,li(HU)));mu=[mul(bb[3],inv(Ht))];alpha=lm(mu,li(Wu))
# Solve the exact constant 13-column system in all three residue components.
B=[v[:13]for v in M]
rhs=[]
for v in M:
 nt,nu=pval(v[13:20],t),lv(v[13:20],U);st=pval(v[20:26],t)
 r0=padd([v[-1]],pneg(padd(padd(pscale(Wt,nt),lm(Wu,nu)),pscale(mu,st))));rhs.append(r0+[Z]*(3-len(r0)))
sol=solve(B,rhs);fields=[trim(list(z))for z in zip(*sol)];wo=fields[:11];lam=fields[11:];assert len(lam)==2
a12=integrate(p5,F(1,2))
a13=[]
for j in range(11):
 J=lv([Z]+[mul(rat(1,d+1),p[j])for d,p in enumerate(p5)],U)
 ev=pval([p[j]for p in p5],t)
 adj=pscale(alpha,neg(ev))
 for h,z in zip(hh,lam):adj=padd(adj,lm(lm(z,li(Wu)),[h[j]]))
 a13.append(padd(J,adj))
from exact import A as Aold
A13=[[([q]if q!=Z else [])for q in row]for row in Aold[:11]]+[[[q]if q!=Z else []for q in a12],a13+[alpha]]
weights=wo+[Wt,Wu]
V=[];E=[]
for n,ch in zip(ns,T):
 if n>7:break
 v=[O1]*13
 for j in ch:v=[lm(q,w)for q,w in zip(v,E[j])]
 V.append(v);E.append([pscale(ld(row,v),rat(n))for row in A13])
 assert ld(weights,v)==[rat(factorial(n-1),factorial(n+4))], (n,ch)
assert len(V)==85 and all(len(row)<=i for i,row in enumerate(A13)) and len(A13)==13
print('verified all 85 actual fourth-Beta rooted equations through seven in the cubic quotient; three real branches.',flush=True)
print('fifth and sixth genuine tap rows then exact through six/five by unary graft; no full order-eleven claim.')
def ke(y):return [*y[0],y[1]]
def le(x):return [ke(y)for y in x]
import json
literal={'format':'K-basis 1,r,s,rs,t,rt,st,rst followed by denominator; residue vectors ascending in U',
         'r2':3,'s2':7,'t2':'147+42*s','positive_radicals':True,'cubic_ascending':le(mod),
         'root_isolators_1000':[[370,371],[675,676],[880,881]],'A':[[le(x)for x in row]for row in A13],
         'w':[le(x)for x in weights],'weighted_functional':'integral_0^1 (1-x)^4/4! times integrand','through':7}
lbytes=json.dumps(literal,separators=(',',':'))+'\n';lf=Path(__file__).with_name('literal.json')
if '--emit' in sys.argv:lf.write_text(lbytes)
else:assert lf.read_text()==lbytes
