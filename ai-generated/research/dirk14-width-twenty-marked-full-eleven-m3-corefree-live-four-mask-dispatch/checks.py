"""Physical live-pool rank ledger and the extra zero-origin primitive test."""
import sympy as S
from sys import argv
mode=argv[1]
assert mode in ("standard","direct")
t,e=S.symbols("t e")
Q=S.Rational
K=S.QQ.frac_field(e)
P=lambda v:S.Poly(S.cancel(v),t,domain=K)
U=t**3+(12-156*e)*t*t/(84*e-7)+(84*e-6)*t/(84*e-7)+(4-60*e)/(5*(84*e-7))
u=P(U)
m=[Q(1,j+2)-e for j in range(3)]
N=m[0]*t*t+(m[1]+u.nth(2)*m[0])*t+m[2]+u.nth(2)*m[1]+u.nth(1)*m[0]
f=t*(t-1)*U
def J(p):
    if mode=="standard":
        return P(p).integrate().as_expr()
    return S.integrate(S.expand(p),(t,0,t))
truth=[
(15*e-1)*(120*e-7)/(110250*(12*e-1)**2),
-(15*e-1)*(240*e-13)/(771750*(12*e-1)**2)]
for p,v in zip((f,t*f),truth):
    if mode=="standard":
        R=(P(N)*P(S.cancel(J(p)/t)))%u
    else:
        R=P(N*J(p))*S.invert(P(t),u)%u
    assert S.cancel(R.nth(0)-v)==0
assert S.cancel(truth[1].subs(e,Q(7,120)))!=0
assert S.cancel(truth[0].subs(e,Q(13,240)))!=0
assert u.nth(0).subs(e,Q(1,15))==0
print("Three-donor origin-pair guard: the two required multiplier roots are incompatible under eta != 1/12,1/15.")
survive=[]
for k in range(2,5):
  for m in range(3):
    for n in range(13,20-k-m):
      for f4 in range(2,k+1):
        for f5 in range(f4+1,6):
          if f4==k and f5==f4+1: continue # invariant F4 cannot have unit outgoing gain
          if f5==5:
            if m<=1 or k<4: continue
            # four masks, true refunded single-head theorem
            continue
          if f5==3:
            if k<4: continue # full literal mask or too small
            # four-mask transfer
            continue
          assert f5==4
          # invariant F5 excluded; escape dimension at most one
          silent_min=f5-1-int(m==2)
          if k<silent_min: continue
          if k==4: continue # full transfer in sections 2--5
          survive.append((k,m,19-k-m,n,f4,f5))
expect=[(k,m,19-k-m,n,2,4)
        for k,m in [(2,2),(3,0),(3,1),(3,2)]
        for n in range(13,20-k-m)]
assert survive==expect
assert len(survive)==12 and max(r[3] for r in survive)==16
assert all(f4==2 and f5==4 for k,m,d,n,f4,f5 in survive)
print("Live ledger: four masks excluded; remaining 12 counts have f4=2, f5=4, k=2 or 3; at most 16 dirty labels.")
