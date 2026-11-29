from math import prod
from flint import arb, fmpq,ctx
assert __debug__
ctx.prec=384
q=lambda n,d=1:arb(fmpq(n,d))
O=arb(0);E=arb(1)
ex=32
Y=arb(-1,q(1,2**ex))
def nz(v):return v>0 or v<0
den=66*(Y-1)*(21*Y**3-28*Y**2+9*Y-1)
assert nz(den)
Z=(198*Y**4-462*Y**3+363*Y**2-110*Y+12)/den
assert (1-4*Z)>0
p=(1-(1-4*Z).sqrt())/2
Q=[q(3,2)*Y*Y-2*Y,q(3),q(-3)]
def Qx(v):return sum((u*v**i for i,u in enumerate(Q)),O)
def M(k):return sum((u/q(i+k+1) for i,u in enumerate(Q)),O)
def I(k,v):return sum((u*v**(i+k+1)/q(i+k+1) for i,u in enumerate(Q)),O)
xs=(O,Y,p,q(1,2),1-p,1-Y,E)
assert all(nz(xs[i]-xs[j]) for i in range(7) for j in range(i))
assert all(nz(Qx(v)) for v in xs)
H=[prod(v-w for j,w in enumerate(xs) if i!=j) for i,v in enumerate(xs)]
d=[]
for i in range(7):
    h=[E]
    for j,v in enumerate(xs):
        if j!=i:
            h=[-v*h[0]]+[h[k-1]-v*h[k] for k in range(1,len(h))]+[h[-1]]
    d.append(sum((u*M(k) for k,u in enumerate(h)),O)/H[i])
b=[a/Qx(v) for a,v in zip(d,xs)]
M0=1-sum(b,O);M1=q(1,2)-sum((a*v for a,v in zip(b,xs)),O)
M2=-(Q[0]*M0+Q[1]*M1)/Q[2]
D=M0*M2-M1*M1
assert all(z>0 for z in b) and D>0 and M0<0 and b[0]>q(1,36)
r=Y
A=-d[1]*H[1]*I(2,r)/r
for j in (2,3,4):
    s=xs[j]
    B=d[j]*H[j]*(r*I(1,s)-I(2,s))/s
    T=(B-A)/(s-r)
    F=[v*(A+(v-r)*T)/(dd*h) for v,dd,h in zip(xs,d,H)]
    f0=sum((u*v for u,v in zip(b,F)),O);f1=sum((u*v*xx for u,v,xx in zip(b,F,xs)),O)
    norm=D*sum((u*v*v for u,v in zip(b,F)),O)+M2*f0*f0-2*M1*f0*f1+M0*f1*f1
    assert norm>q(1,10**10)
    print(f"Third chronological clean clock = {('p','1/2','1-p')[j-2]}: "
          "strict directed certificate: square numerator > 1/10^10.")
print("All seven clean weights positive, both virtual weights negative, b_origin > 1/36.")
print("Certified real rejection on the symmetric family: |y+1| <= 2^(-32).")
