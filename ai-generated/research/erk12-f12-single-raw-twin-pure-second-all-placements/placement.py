"""Check the exact physical projections; these fixtures assert no higher RK order."""
from fractions import Fraction as F
def gdot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
for h in range(5):
  for zero in (True,False):
    T=[F(2,7),F(3,5),F(4,9),F(7,6),F(-2,5)]
    T += [T[h],F(0)]
    lam=[F(2),F(-3),F(4),F(5),F(-7)]
    lam += [-lam[h] if zero else 2*lam[h],F(3)]
    eta=[F(0)]*7;eta[5]=-lam[5]*T[5]**2/2;eta[h]=-eta[5]
    N=[[F(0)for i in T]for j in T]
    for i in range(5):
      N[i+1][i]=(lam[i]*T[i]**2/2+eta[i])/(lam[i+1]*T[i+1])
    for i in range(6):
      N[6][i]=(lam[i]*T[i]-sum(lam[k]*N[k][i]for k in range(6)))/lam[6]
    def left(w):return [gdot(w,x)for x in zip(*N,strict=True)]
    assert left(lam)==[x*t for x,t in zip(lam,T,strict=True)]
    assert left([x*t for x,t in zip(lam,T,strict=True)])==[x*t*t/2+v for x,t,v in zip(lam,T,eta,strict=True)]
    gam=left(eta);assert gam[5:]==[0,0] and any(gam)
    f=[F(i+3,11)for i in range(5)]
    z=next(i for i in range(5)if gam[i]);f[z]-=gdot(gam[:5],f)/gam[z]
    full=f+[f[h],F(17,13)];out=[gdot(row,full)for row in N]
    assert out[h]==out[5]
    lead=[gdot(row[:5],f)for row in N[:5]]
    assert lead==out[:5]
    mu=lam[:5];mu[h]+=lam[5]
    for j in (1,2,3,4):
      assert sum(m*t**j*y for m,t,y in zip(mu,T[:5],lead,strict=True))==sum(m*t**j*y for m,t,y in zip(lam,T,out,strict=True))
print("Actual canonical and pure balanced second row, transported support, strict leading-principal output and all four original projected weighted sums checked.")
print("Earlier twin locations 0,1,2,3,4; nonzero and zero ordinary pair pools separately (ten rational fixtures).")
