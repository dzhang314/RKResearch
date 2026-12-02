"""Exact early receiver determinants; observable weighted rows, no scalar fit."""
from itertools import permutations
import sympy as S
from sympy.polys.fields import field
from sympy.polys.rings import ring
Q=S.Rational

F,s,t,k=field('s,t,k',S.QQ)
R,X=ring('X',F)
def det(a):
    return sum(((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
                *S.prod(a[i][j] for i,j in enumerate(p)) for p in permutations(range(len(a)))),F.zero)
def solve(M,b):
    d=det(M)
    return [det([[v if j==c else a for j,a in enumerate(row)]
                 for row,v in zip(M,b,strict=True)])/d for c in range(len(M))]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def lag(points,values):
    z=R.zero
    for i,a in enumerate(points):
        p=R.one
        for j,b in enumerate(points):
            if i!=j:p*=(X-b)/(a-b)
        z+=p*values[i]
    return z
def ev(p,u):
    return sum((v if n==0 else v*u**n for (n,),v in p.items()),F.zero)
def e(p):return p.as_expr()
r1=-F(2)
rs=-2*(1+2*k*(s-1))/s**2
ys=s*rs
bs=k*(s-1)
E=lag([F.one,s],[F(2)/3,bs*r1-s**3*rs/3])
B=3*k*s+(1-2*k)*t
N=2*k*k*s*t-2*k*k*s+2*k*s*t+k*s-2*k*t+t
rt=-2*N/(t*t*B)
assert ys-r1==2*(s-1)*(1-2*k)/s
m=[[F.one,F.one],[r1,ys]]
u,v=solve(m,[k*(t-1),1+t*t*rt/2])
assert u*r1+v*s*s*rs==t**3*rt/3+ev(E,t)
# The undivided third gate is B*t²*r_t + 2*N=0.
rr=S.Symbol("rr")
u0,v0=solve(m,[k*(t-1),F.one])
u1,v1=solve(m,[F.zero,t*t/2])
A=u0*r1+v0*s*s*rs-ev(E,t)
D=u1*r1+v1*s*s*rs-t**3/3
assert D and A*t*t*B==D*2*N
ss,tt,kk=S.symbols('s t k')
assert S.factor(e(N).subs(tt,3*kk*ss/(2*kk-1)))==S.factor(
    2*kk*ss*(kk+1)*(3*kk*ss-2*kk+1)/(2*kk-1))
V=[[y*r,y*y*r,F.one] for y,r in [(F.one,r1),(s,rs),(t,rt)]]
assert det(V)==-8*k*k*(2*k-1)*(s-1)*(s-t)*(t-1)/(t*B)
P=solve(V,[r1,s**3*rs,t**3*rt])
H=solve(V,[F.one,s,t])
C=lag([F.one,s,t],[F(1)/2,bs*r1-s**4*rs/4,u*r1+v*s**3*rs-t**4*rt/4])
D0=lag([F.one,s,t],[F.zero,bs,u+v*s])
a1=dot(P,[X**2/2,X**3/3,R.zero])-X**4/4
b1=dot(P,[R.one,E,k*(X-1)])-C
a2=dot(H,[X**2/2,X**3/3,R.zero])
b2=dot(H,[R.one,E,k*(X-1)])-D0
assert a1*b2-a2*b1==k*s*X**2*(X-1)*(X-s)*(X-t)**2/(4*B)

# A rough reflected-origin second copy after exactly two nonzero donors.
p,q=solve(m,[-k,F.one])
res=p*r1+q*s*s*rs-ev(E,F.zero)
assert res==-2*k*s/3
# A rough reflected-origin second copy after exactly three is overdetermined.
P0=5*k**3*s*s-4*k**3*s*t+2*k*k*s*s-2*k*k*s*t-2*k*k*s+4*k*k*t+2*k*s*t+k*s-4*k*t+t
assert ev(b1,F.zero)==t*P0/(3*k*B)
assert ev(b2,F.zero)==t*(2*k-1)*(k*s-2*k*t+t)/(6*k*B)
assert S.factor(e(P0).subs(tt,kk*ss/(2*kk-1)))==3*kk**3*ss**2
print("Exact normalized nonzero-defect third and fourth receipts, including all live-pivot factors")
print("Exact after-two and after-three rough-origin coefficient gates in chronological rows")

s,t,z=S.symbols("s t z")
def f(x):return S.factor(x)
def expect(a,b):
    assert f(a-b)==0
def cross(a,b):return f(a.subs(z,0)*S.diff(b,z)-b.subs(z,0)*S.diff(a,z))
def line(y1,y2,v1,v2,Y=t):return v1+(v2-v1)*(Y-y1)/(y2-y1)
def quad(z0,z1,z2,y0=0,y1=1,y2=s,Y=t):
    return z0*(Y-y1)*(Y-y2)/((y0-y1)*(y0-y2))+z1*(Y-y0)*(Y-y2)/((y1-y0)*(y1-y2))+z2*(Y-y0)*(Y-y1)/((y2-y0)*(y2-y1))
# After first: k=1/2, the first fresh receiver pays d_s=s(s-3/2).
ds=s*(s-Q(3,2)); a=s*s/2+ds
F0=quad(S.S.One,Q(1,2),(a-s**4/4)/ds)
H0=quad(-Q(1,2),S.S.Zero,-a/(2*ds))
b=(t**3/3+(1-t/3)*z-t**2/2-z)/(s*(s-1));a=t*t/2+z-s*b
expect(cross(a+s**3*b-t**4/4-F0*z,-a/2+s*ds*b-H0*z),
       -t**3*(s-t)**2*(t-1)/(4*(2*s-3)))
# After two: the only possible k choices are 0 and 1/2.
for kv,fac in ((S.S.Zero,8),(Q(1,2),12)):
    ds=-s*s/(2*(1+2*kv*(s-1)))
    bs=s*s/2+ds
    Es=line(1,s,Q(2,3),(bs-s**3/3)/ds)
    bb=(Es.subs(t,0)-1)/(s*(s-1));aa=1-s*bb
    F0=quad(aa+s**3*bb,Q(1,2),(bs-s**4/4)/ds)
    H0=quad(-aa/2+s*ds*bb,S.S.Zero,-bs/(2*ds))
    b=(t**3/3+Es*z-t**2/2-z)/(s*(s-1));a=t*t/2+z-s*b
    expect(cross(a+s**3*b-t**4/4-F0*z,-a/2+s*ds*b-H0*z),
           -t**4*(s-t)*(t-1)/fac)
print("Immediate and two-donor rough-origin quartics reject the next distinct row")

# Single nonorigin anti direction with an actual smooth origin.
# Contiguous copies at 1; first singleton s; second singleton t.
gs=s*s*(3-2*s)/6
fs=s*s/2-s**4/4
i_s=s*s/12-3*gs/2
b=(t**3/3+z-t*t/2)/(s*(s-1));a=t*t/2-s*b
F= line(1,s,Q(3,2),fs/gs)
I= line(1,s,-S.S.One,i_s/gs)
expect(cross(a+s**3*b-t**4/4-F*z,a/6-3*z/2+b*gs-I*z),
       -t*t*(s-t)**2*(t-1)/(4*(2*s-3)))
# Exactly one singleton s before completion. Ordinary masses are not
# used as pivots here: L is the net mass of the pair, t's test is the
# determinant in its mass and its genuine grade-three read.
L=S.Symbol("L")
kh=3/(2*(2*s-3))
pa=L*(3*s-2)/(2*s);pb=-L*(s-1)/s**2
expect(pa+s*pb,L/2)
expect(-pa/2,kh*(pa+s*s*pb-L/3))
g1=f((pa+s*s*pb-L/3)/L)
f1=f((pa+s**3*pb-L/4)/L)
i1=f((-pa/3+pb*gs)/L)
expect(g1,-(2*s-3)*(3*s-2)/(6*s))
F=line(1,s,f1/g1,fs/gs)
I=line(1,s,i1/g1,-s*s/(6*gs))
expect(cross(a+s**3*b-t**4/4-F*z,g1*a+2*(g1+Q(1,3))*kh*z+b*gs-I*z),
       -s*t*t*(s-t)*(t-1)**2/(4*(3*s-2)))
# Singular first singleton at 3/2: the grade-three pure-power defect is
# the anti direction itself, so use the genuine iterated primitive h.
c=Q(3,2); h_s=-c*c/4
pa,pb=5*L/6,-2*L/9
expect(pa+c*pb,L/2);expect(pa+c*c*pb,L/3)
h1=-Q(5,12);f1=-Q(1,6);i1=Q(1,8)
F=line(1,c,f1/h1,(c*c/2-c**4/4)/h_s)
I=line(1,c,i1/h1,0)
b=(t**3/3-t*t/2)/(c*(c-1));a=t*t/2-c*b
expect(cross(a+c**3*b-t**4/4-F*z,h1*a+2*h1*z+b*h_s-I*z),
       3*t*t*(t-1)**2*(2*t-3)/40)

# At least two singleton histories s,t before a first mate, or a sole
# retained-contact direction with no mate. u=1 is the pooled mate case.
u=S.Symbol("u")
gt=t*t*(3-2*s)*(3*s-2*t)/(6*s)
at=-2*kh*gt;bt=(t*t/2-at)/s
ft=at+s**3*bt-t**4/4; it=-at/3+bt*gs
F=line(s,t,fs/gs,ft/gt,u);I=line(s,t,-s*s/(6*gs),it/gt,u)
a=-2*kh*z
b,c0=S.Matrix([[s,t],[s*s,t*t]]).inv()*S.Matrix([u*u/2-a,u**3/3+z-a])
expect(cross(a+s**3*b+t**3*c0-u**4/4-F*z,-a/3+b*gs+c0*gt-I*z),
       -s*u*u*(s-u)*(t-u)**2/(4*(3*s-2*t)))
ht=t*t*(t/3-Q(3,4)); at=-2*ht;bt=(t*t/2-at)/c
ft=at+c**3*bt-t**4/4;it=bt*h_s
F=line(c,t,(c*c/2-c**4/4)/h_s,ft/ht,u);I=line(c,t,0,it/ht,u)
a=-2*z
b,c0=S.Matrix([[c,t],[c*c,t*t]]).inv()*S.Matrix([u*u/2-a,u**3/3-a])
expect(cross(a+c**3*b+t**3*c0-u**4/4-F*z,b*h_s+c0*ht-I*z),
       -3*u*u*(t-u)**2*(2*u-3)/(8*(4*t-9)))
print("Exact one-anti contiguous, interleaved, and live singular stage-4 determinants")
