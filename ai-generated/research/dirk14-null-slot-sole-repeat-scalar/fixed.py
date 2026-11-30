"""All next physical slots on the exact scalar fixture, independent of read order."""
from contextlib import redirect_stdout
from io import StringIO
from lower import check
from shape import X,Z,I,guard,hull,rat,solve,dp
from circuit import cofactor_quotient,moment

with redirect_stdout(StringIO()):
    F=check()
H=F.H
_,xi,xs,xb=F.xx
Y,G,Hg=H.Y,H.G,H.H
eta=xs
early=[eta*y for y in Y[2:]]
nodes=early+F.fill
P=hull([I,xb,xs])
Dn=hull(nodes).der()
rows=[[p(t)/Dn(t)for t in nodes]for p in [P.der(),P+2*X*P.der(),P]]
r=[[ (dp(H.rows[i],[t**6 for t in Y])-Y[i]**7/7)/Hg[i],
      dp(H.rows[i],[t*t*h for t,h in zip(Y,Hg)])/Hg[i],
      dp(H.rows[i],[t**3*h for t,h in zip(Y,Hg)])/Hg[i] ] for i in range(2,8)]
target=[solve([p[6:]for p in rows],[-dp(p[:6],v) for p in rows])
        for v in zip(*r)]
for k,x in enumerate(F.fill):
    y=x/eta
    h=x*F.U/moment(cofactor_quotient(F.Om,x,13))
    yy,gg,hh=[*Y,y],[*G,Z],[*Hg,h]
    inputs=[[t**j for t in yy]for j in range(6)]+[gg,hh,[t*u for t,u in zip(yy,hh)]]
    a=solve(inputs,H.target(y,Z,h))
    guard(a[-1])
    rhs=[dp(a,[t**6 for t in yy])-y**7/7,
         dp(a,[t*t*u for t,u in zip(yy,hh)]),
         dp(a,[t**3*u for t,u in zip(yy,hh)])]
    diff=[guard(v-h*w[k]) for v,w in zip(rhs,target)]
    print("unused physical label and three strict actual high residuals:",
          x.v.str(11),*(p.str(10)for p in diff))
