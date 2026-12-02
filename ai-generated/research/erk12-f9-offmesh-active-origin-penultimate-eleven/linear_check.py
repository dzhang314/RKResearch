"""Independent exact rational reconstruction of the original four-row equations."""
from fractions import Fraction as F
from pathlib import Path
from exact import cubic,parameters
from model import nd,mul,ev,I,solve,dot

W0,S0,*_=map(F,Path(__file__).with_name('centres.txt').read_text().split())
rad=F(1,10**101)

def direct(w,dr):
    T,R,U,b,a,k,dr=parameters(F,dr)
    p=cubic(w,F,dr)
    xs=[F(0),T,R,U,b,k,F(1),w]
    assert not ev(I(mul(nd(xs),p)),1)
    g=[(x-a)*ev(I(mul(nd(xs[:j]+xs[j+1:]),p)),1)for j,x in enumerate(xs)]
    g=[x/g[4]for x in g]
    t,r,v=T/b,R/b,U/b
    dt=t*(t-F(3,2))
    slope=(g[1]*dt+F(1,2))/(t-1)
    D=lambda y:-F(1,2)+slope*(y-1)
    d=[-F(1,2),D(0)/g[0],dt,D(r)/g[2],D(v)/g[3]]
    assert d[1] and d[3]==dr
    y=[F(1),F(0),t,r,v]
    M=[y,[q*q for q in y],d,[q**3 for q in y],[x*e for x,e in zip(y,d,strict=True)]]
    hist=[[d[1]]]
    tgt=lambda i:[y[i]**2/2+d[i],y[i]**3/3+(1-y[i]/3)*d[i],(y[i]-1)*d[i]/2]
    P=tgt(2)
    hist.append([P[0],(P[2]+P[0]/2)/d[1]])
    hist.append(solve([r[:3]for r in M[:3]],tgt(3)))
    for i,h in enumerate(hist,1):
        assert [dot(row,h)for row in M[:3]]==tgt(i)
    coeff=[]
    A=[[s**j for j in range(4)]for s in y[:4]]
    for j in (3,4):
        off=lambda u:u**4/4 if j==3 else F(0)
        Q=[-off(F(1))]+[g[i]*(dot(M[j],h)-off(y[i+1]))for i,h in enumerate(hist)]
        coeff.append(solve(A,Q))
    V=tgt(4)+[v**4/4+ev(coeff[0],v)/g[3],ev(coeff[1],v)/g[3]]
    taps=solve([x[:4]for x in M[:4]],V[:4])
    assert [dot(x,taps)for x in M]==V
for dr in (S0-rad,S0,S0+rad,F(-63,200)):
    direct(W0,dr)
print('Independent rational cardinal integrals, original actual first four equations, and pinned d_r: exact at four actual d_r values')
