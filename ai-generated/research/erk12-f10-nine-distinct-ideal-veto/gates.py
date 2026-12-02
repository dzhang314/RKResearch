"""Exact normalized grade-one actual word/generic early closure."""
from itertools import permutations
import sympy as S
from sympy.polys.fields import field
from sympy.polys.rings import ring
F,s,t,k=field('s,t,k',S.QQ)
R,Z=ring('Z',F)
def det(a):
    return sum(((-1)**sum(p[i]>p[j]for i in range(len(p))for j in range(i+1,len(p)))
           *S.prod(a[i][j]for i,j in enumerate(p))for p in permutations(range(len(a)))),F.zero)
def solve(M,b):
    d=det(M)
    return [det([[v if j==c else a for j,a in enumerate(r)]
                for r,v in zip(M,b,strict=True)])/d for c in range(len(M))]
def lag(xs,y):
    z=R.zero
    for i,u in enumerate(xs):
        a=R.one
        for j,v in enumerate(xs):
            if j!=i:a*=(Z-v)/(u-v)
        z+=a*y[i]
    return z
def ev(p,x):
    return sum((a if n==0 else a*x**n for (n,),a in p.items()),F.zero)
def pp(p):return S.factor(p.as_expr())
r1=-F.one;rs=-(1+k*(s-1))/s;a=k*(s-1)
E=lag([F.one,s],[F(1)/2,-a-s*s*rs/2])
L=[[F.one,F.one],[r1,rs]]
u0,v0=solve(L,[k*(t-1),F.one])
u1,v1=solve(L,[F.zero,t])
c0=u0*r1+v0*s*rs-ev(E,t)
c1=u1*r1+v1*s*rs-t*t/2
rt=-c0/c1
u,v=u0+u1*rt,v0+v1*rt

B=2*k*s+(1-k)*t
N=k*k*s*t-k*k*s+k*s*t+k*s-k*t+t
assert c1==t*B/(2*(k-1)) and c0==N/(2*(k-1))
assert rt==-N/(t*B)
ss,tt,kk=S.symbols('s t k')
assert S.factor(N.as_expr().subs(tt,2*kk*ss/(kk-1)))==S.factor(
    kk*ss*(kk+1)*(2*kk*ss-kk+1)/(kk-1))
V=[[r,y*r,F.one]for y,r in [(F.one,r1),(s,rs),(t,rt)]]
assert det(V)==-k*k*(k-1)*(s-1)*(s-t)*(t-1)/(t*B)
P=solve(V,[r1,s*s*rs,t*t*rt])
Q=solve(V,[F.one,s,t])
F4=lag([F.one,s,t],[F(1)/3,-a-s**3*rs/3,u*r1+v*s*s*rs-t**3*rt/3])
H4=lag([F.one,s,t],[F.zero,a,u+s*v])
dot=lambda a,b:sum(u*v for u,v in zip(a,b,strict=True))
A0=[Z,Z**2/2,R.zero];B0=[R.one,E,k*(Z-1)]
aa=dot(P,A0)-Z**3/3;ab=dot(P,B0)-F4
ba=dot(Q,A0);bb=dot(Q,B0)-H4
assert aa*bb-ba*ab==k*s*Z*(Z-s)*(Z-t)**2*(Z-1)/(3*B)
P0=5*k**3*s*s-3*k**3*s*t+3*k*k*s*s-3*k*k*s+3*k*k*t+3*k*s*t+3*k*s-6*k*t+3*t
assert ev(ab,F.zero)==t*P0/(6*k*B)
assert ev(bb,F.zero)==t*(k-1)*(k*s-k*t+t)/(2*k*B)
assert S.factor(P0.as_expr().subs(tt,kk*ss/(kk-1)))==2*kk**3*ss**2
print("Grade-one regular third pivots, fourth collision factor, and true rough-zero coefficients")
# Extra true nonorigin sensor in the grade-two-onset case.
points=(F.one,s,t)
rs2=-2*(1+2*k*(s-1))/(s*s)
N2=2*k*k*s*t-2*k*k*s+2*k*s*t+k*s-2*k*t+t
B2=3*k*s+(1-2*k)*t
ratios=(-F(2),rs2,-2*N2/(t*t*B2))
U=[]
for j in (1,2,3):
    acc=F.zero
    for i,y0 in enumerate(points):
        x1,x2=[w for l,w in enumerate(points)if l!=i]
        acc+=y0**j*ratios[i]/((y0-x1)*(y0-x2))
    U.append(acc)
assert U[0]==2*(2*k-1)*(k*s-2*k*t+t)/(s*t*B2)
assert U[1]==-4*k*(2*k-1)/B2 and U[2]==-12*k*k*s/B2
assert 8*U[0]*U[2]-9*U[1]*U[1]==-48*k*k*(2*k-1)*(4*k*s-2*k*t+t)/(t*B2**2)
rr=3*U[1]/(2*U[0])-t
assert S.factor(rr.as_expr().subs(tt,4*kk*ss/(2*kk-1)))==0
print("Exact grade-two true extra sensor three-donor determinant and forced collision")

# Earlier actual rough zero in the grade-one-onset case.
s,t,z,w=S.symbols('s t z w');a,b=S.symbols('a b');Q=S.Rational; fac=S.factor
def expect(a,b):assert fac(a-b)==0
def interp(x,f):return S.interpolate(list(zip(x,f,strict=True)),t)
for pos,kv,divi in [('second',1,3),('third',0,3),('third',1,6)]:
    if pos=='second':
        E=1-t/2
        taps=S.solve([a+b-(s-1),-a-(s*s*z/2+E.subs(t,s)),
                            -a+w*b-(s*z+1)],(a,b,z))
        rs=fac(taps[z])
        expect(rs,-(w-1)/(s*w+s-2))
        fs=fac(-taps[a]-s**3*rs/3);hs=fac(taps[a])
        f0=S.S.One;h0=-S.S.One
    else:
        rs=-(1+kv*(s-1))/s
        az=kv*(s-1)
        E=interp([1,s],[Q(1,2),-az-s*s*rs/2])
        fs=-az-s**3*rs/3;hs=az
        tap=S.solve([a+b+kv]+([-a+rs*b-1] if kv==0
                    else [-a+s*rs*b-E.subs(t,0)]),(a,b))
        f0=fac(-tap[a]+s*s*rs*tap[b]);h0=fac(tap[a]+s*tap[b])
    P=interp([1,0,s],[Q(1,3),f0,fs]);H=interp([1,0,s],[0,h0,hs])
    V=S.Matrix([[-1,-1,1],[w,0,1],[rs,s*rs,1]])
    if pos=='second':expect(V.det(),(s-1)*(w+1)/(s*w+s-2))
    elif kv==0:expect(V.det(),-(s-1)/s)
    else:expect(V.det(),-(s-1)*(w+1))
    p=V.inv()*S.Matrix([-1,0,s*s*rs])
    h=V.inv()*S.Matrix([1,0,s])
    inp=S.Matrix([t*z+1,t*t*z/2+E,kv*(t-1)])
    e1=fac((p.T*inp)[0]-t**3*z/3-P);e2=fac((h.T*inp)[0]-H)
    val=fac(e1.subs(z,0)*S.diff(e2,z)-e2.subs(z,0)*S.diff(e1,z))
    if pos=='second':expect(val,t*t*(s-t)**2*(t-1)/(3*(s*w+s-2)))
    else:expect(val,t**3*(s-t)*(t-1)/divi)
print("Exact early rough-origin after one/two histories, normalized pivot guards and quartics")
