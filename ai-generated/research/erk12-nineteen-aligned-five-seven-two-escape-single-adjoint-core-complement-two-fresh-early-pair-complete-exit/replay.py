
import sympy as S, flint as F, math
x,h,t,jj,R=S.symbols("x h t jj R")
p=2*t;q=1-h
def J(P):
 a=S.Poly(P,x)
 return sum(a.nth(i)*x**(i+1)/S.Integer(i+1) for i in range(a.degree()+1))
f=x*x*(x-p)**2;s=(1-x)**2*(x-h)**2
l=S.integrate(s*J(J(f)),(x,0,1));n=S.integrate(s*J(J(x*f)),(x,0,1))
E=math.lcm(S.Poly(l,h,t).clear_denoms()[0],S.Poly(n,h,t).clear_denoms()[0])
l*=E;n*=E
BB=S.Matrix(5,5,lambda i,j:S.Rational(S.factorial(i+1)*S.factorial(j+1),S.factorial(i+j+4)))
I=BB.inv()
D0=S.diag(2,3,4,5,6);B0=D0*BB+BB*D0
qv=I*S.Matrix([1-R]+[j*q**(j-1)for j in range(2,6)])
Xr=[2*jj**(j-1)/S.Integer(j+1)for j in range(1,6)]
Yr=[sum(jj**(j-k)*k*p**(k-1)for k in range(2,j+1))/S.Integer(j+1)for j in range(1,6)]
def dot(a,b):return sum(a0*b0 for a0,b0 in zip(a,b))
fc=[S.Poly((x-jj)*f,x).nth(j)for j in range(1,6)]
row=[(dot(Xr,v),dot(Yr,v))for v in [fc,qv,I*B0*qv]]
J5=lambda x:x*sum(c*sum(x**i*h**(j-1-i)for i in range(j))for j,c in enumerate([-1,20,-120,300,-330,132])if j)
ph=sum(qv[j]*x**(j+1)for j in range(5))
G0=S.expand(ph.subs(x,jj)*J5(p)-ph.subs(x,p)*J5(jj))
ctx=F.fmpq_mpoly_ctx.get(["h","t","jj","R"])
zctx=F.fmpz_mpoly_ctx.get(["h","t","jj","R"])
h0,t0,j0,r0=ctx.gens()
def ff(P):return ctx.from_dict({k:F.fmpq(int(v.p),int(v.q))for k,v in S.Poly(P,h,t,jj,R).terms()})
def cf(P,j,k):
 return ctx.from_dict({tuple(0 if i==j else a for i,a in enumerate(m)):v for m,v in P.to_dict().items()if m[j]==k})
def hom(P):
 d=P.degrees()[2]
 ll,nn=ff(l),ff(n)
 return sum(cf(P,2,j)*ll**(d-j)*nn**j for j in range(d+1))
AA=[]
for i,k in [(0,1),(0,2),(1,2)]:
  EE=ff(row[i][0])*ff(row[k][1])-ff(row[k][0])*ff(row[i][1])
  HH=ff(G0)
  W=EE.resultant(HH,'R')
  print('Y formal',i,k,EE.degrees(),W.degrees(),flush=True)
  U=hom(W)
  coeffs=U.to_dict()
  d=math.lcm(*(int(v.q)for v in coeffs.values()))
  cc={k:int(v.p)*(d//int(v.q))for k,v in coeffs.items()}
  gg=math.gcd(*cc.values())
  AA.append(zctx.from_dict({k:v//gg for k,v in cc.items()}))
print('proj degrees',[a.degrees()for a in AA],flush=True)

# The three projections have the same exact earned guard, before any
# fixed-host substitution or residue reduction.
field=S.QQ.frac_field(h)
guard=S.Poly(t*t*n*(n-p*l),t,domain=field)
assert guard.degree()==7
quot=[]
for P0 in AA:
 expr=sum(int(v)*h**i*t**j for (i,j,k,m),v in P0.to_dict().items())
 v=S.Poly(expr,t,domain=field)
 q0,rem=v.div(guard)
 assert rem.is_zero
 # In fact all the field-division coefficients are polynomial in h.
 quot.append(S.Poly(q0.as_expr(),h,t,domain=S.QQ))
assert [q0.degree(t)for q0 in quot]==[20,20,33]
print("exact characteristic-zero scale guard t^2 n(n−2tl); quotient degrees 20,20,33")
pr=491
hosts=[45,232,246,260,447]
assert sorted(int(a)for a,k in F.nmod_poly([-1,20,-120,300,-330,132],pr).roots()if k==1)==hosts
for host in [232,246]:
 vv=[]
 for q0 in quot:
  arr=[0]*(q0.degree(t)+1)
  for (i,j),v in q0.terms():
    assert int(v.q)%pr
    u=int(v.p)*pow(int(v.q),-1,pr)*pow(host,i,pr)
    arr[j]=(arr[j]+u)%pr
  vv.append(F.nmod_poly(arr,pr))
 assert [v.degree()for v in vv]==[20,20,33]
 assert vv[0].gcd(vv[1]).gcd(vv[2]).degree()==0
 print(f"p491 host {host}: three original quotient leaders survive; common gcd 1")
print("complete both-fresh complementary early-pair exclusion")
