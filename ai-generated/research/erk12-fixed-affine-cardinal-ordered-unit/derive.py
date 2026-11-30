from itertools import permutations
from math import lcm
import json
import sympy as S

s,t,x=S.symbols('s t x')
D=lambda y:y**5-330*y**4+(300*132)*y**3-(120*132**2)*y**2+(20*132**3)*y-132**4
q=lambda y:[y*(y*(y*(y-330)+300*132)-120*132**2)+20*132**3,
             y*(y*(y-330)+300*132)-120*132**2,
             y*(y-330)+300*132,y-330]
C=sum(c*s**j for j,c in enumerate(q(t)))+s**4
Q=tuple(map(S.expand,q(t)))
rates=(30,20,15,12)
u=[(d-10)*c for d,c in zip(rates,Q)]
dif=[d*S.cancel((cs-ct)/(s-t)) for d,cs,ct in zip(rates,q(s),Q)]
def xmul(v):
    return [S.expand((v[j-1] if j else 0)-v[3]*Q[j]) for j in range(4)]
columns=(u,xmul(u),dif,xmul(dif))
P=S.Poly(sum((-1)**sum(m[i]>m[j] for i in range(4) for j in range(i+1,4))*
    S.prod(columns[j][m[j]] for j in range(4)) for m in permutations(range(4))),s,t).as_expr()
def reduce(v, coeffs=False):
    vs,rems=S.div(v,C,s,domain=S.ZZ[t])
    vt,r=S.div(rems,D(t),t,domain=S.ZZ[s])
    return (vs,vt,r) if coeffs else r
uP,vP,rem=reduce(P,True)
print('det exact/reduced',len(S.Poly(P,s,t).terms()),len(S.Poly(rem,s,t).terms()),flush=True)
ix=[(i,j) for i in range(4) for j in range(5)]
def listc(e):
    z=S.Poly(e,s,t)
    return [z.coeff_monomial(s**i*t**j) for i,j in ix]
M=S.Matrix([listc(reduce(rem*s**i*t**j)) for i,j in ix]).T
assert M.det(method='domain-ge')%181!=0
rhs=S.Matrix([1]+[0]*19)
v=M.inv(method='DM')*rhs
L=lcm(*(int(c.q) for c in v))
U=sum((c*L)*s**i*t**j for (i,j),c in zip(ix,v))
V,W,zero=reduce(L-rem*U,True)
assert zero==0
assert S.expand(P-uP*C-vP*D(t)-rem)==0
assert S.expand(rem*U+V*C+W*D(t)-L)==0
def terms(e):
    return [[i,j,int(c)] for (i,j),c in S.Poly(e,s,t).terms() if c]
data={key:terms(term) for key,term in dict(det=P,quotS=uP,quotT=vP,reduced=rem,unit=U,relS=V,relT=W).items()}
data['target']=L
data['det_mod181']=int(M.det(method='domain-ge')%181)
for key,ts in data.items():
    if isinstance(ts,list):
        print(key,len(ts),max((len(str(abs(c))) for _,_,c in ts),default=0))
    else:
        print(key,ts)
open('certificate.json','w').write(json.dumps(data,separators=(',',':'))+'\n')
