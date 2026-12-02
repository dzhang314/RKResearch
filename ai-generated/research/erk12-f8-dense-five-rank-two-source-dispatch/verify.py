"""Independently check the exact dirty-label dispatch and its imported local rows."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from os import environ
from pathlib import Path
from runpy import run_path
import sympy as S
Q=S.Rational
fc=S.factor
x,t,r,z,a,b,p=S.symbols('x t r z a b p',nonzero=True)
V=lambda v:S.Matrix(v)
def eq(a,b=0):
    assert fc(a-b)==0,(a,b)
def ez(v):
    for x in v:eq(x)
def mom(P,h):
    return fc(S.integrate(P,(x,0,h)))
eq(mom(x*(x-t)*(x-2*t),r),r*r*(r-2*t)**2/4)
y,w=S.symbols('y w')
k=S.solve([y+p*w-r*r/2,Q(2,3)*p*y+p*p*w-r**3/3],(y,w))
eq((p*p*y/2+p**3*w-r**4/4).subs(k),-r*r*(r-p)**2/4)
P=x*x-Q(6,5)*x+Q(3,10)
J=S.integrate(x*P,x)
eq(J,x*x*(x-1)*(5*x-3)/20)
assert S.gcd(J,P)==1
assert mom(x*P,1)==mom(x*x*P,1)==0
print('Three-label alias and ≥4-label quartic: symbolic hull and Jacobi tests exact')

# Two dirty-label pair and triple chronologies.
for tag in ('ABAB','ABBA'):
    U=3*z*(1-z)/(1 if tag=='ABAB' else 3-2*z)
    D=fc((U-z)/2); PH=(D+z*z/2-z**3/3)/D; SI=-(D+z*z/2)/(2*D)
    c=[S.S(1),z];d=[-Q(1,2),D];A=[[],[D+z*z/2]]
    if tag=='ABAB':
        Btap=-(x+Q(1,2))/(3*z*(z-1))
        eq(((z-1)*D*Btap).subs(x,0),-D/(6*z))
    else:
        Btap=(PH-1)*(x-D)/(z*(z-1))
        Atap=z*z/2+x-z*Btap
        eq(Atap.subs(x,0),z**3/(6*(z-1)))
        eq((SI*x+(1-z)*(-Q(1,2))*Atap).subs(x,0),z**3/12)
    for new,w in zip(tag[2:],[a,b],strict=True):
        E,f,s=(S.S(1),Q(2,3),S.S(0)) if new=='A' else (z,PH,SI)
        M=S.Matrix([c,[j*j for j in c],d]);y=V([E*E/2+w,E**3/3+f*w,s*w])
        sol=list(S.linsolve((M,y)));assert len(sol)==1
        sol=list(map(fc,sol[0]))
        ez(M*V(sol)-y)
        if len(c)==3:
            target=z*(z-1)*(a+(Q(1,2) if tag=='ABAB' else -D))
            eq(M.det()**2,target**2)
        c.append(E);d.append(w);A.append(sol)
    K=[sum(v*x*y for v,x,y in zip(row,c,d)) for row in A]
    G=[sum(v*x**3 for v,x in zip(row,c))-y**4/4 for row,y in zip(A,c)]
    ia,ja=[i for i,s in enumerate(c) if s==1];ib,jb=[i for i,s in enumerate(c) if s==z]
    def df(V):
        return fc((V[ja]/d[ja]-V[ia]/d[ia])/(d[ja]-d[ia])-
                  (V[jb]/d[jb]-V[ib]/d[ib])/(d[jb]-d[ib]))
    if tag=='ABAB':
        eq(df(K),(2*a*z*z-3*a*z+3*b*z-2*b)/(6*a*b))
        bv=-a*z*(2*z-3)/(3*z-2)
        eq(df(G).subs(b,bv),-(z-1)**2/(2*a*(2*z-3)))
    else:
        eq(df(K),(3*a*z-2*a+2*b*z*z-3*b*z)/(6*a*b))
        bv=-a*(3*z-2)/(z*(2*z-3))
        eq(df(G).subs(b,bv),z*(z-1)**2*(2*z-3)/(2*a*(3*z-2)))
print('Two labels: both exact pair chronologies and nonzero triple intercepts')

# One label, unequal, no clean v: reconstruct the literal three donors.
d0=-Q(1,2); yy=a; c=V([1,1,Q(3,2)]); d=V([d0,yy,0]); v=V([0,d0*(yy-d0),0])
W=V([0,0,-Q(9,32)]); G=V([-Q(1,4),yy+Q(1,4),-Q(9,64)])
M=S.Matrix.hstack(c,c.applyfunc(lambda x:x*x),d,v,c.applyfunc(lambda x:x**3)).T
y,w=S.symbols('y w')
D,VV=S.symbols('D VV')
# The genuine clean solves with the prospective clean-p donor included.
# Sum the two dirty taps and read d=0, so the actual W is -sum/4.
k=S.solve([y+Q(3,2)*w-r*r/2,y+Q(9,4)*w-r**3/3],(y,w))
eq((Q(3,2)**3*w+y+y/8-r**4/4).subs(k),-r*r*(2*r-3)**2/16)
# At a dirty fifth its literal needed V is fixed by d^2∈span(d,v).
Vd=fc(d0/yy*D*(D-d0))
m=M[:3,:]
ta=[fc(v)for v in m.inv()*V([Q(1,2)+D,Q(1,3)+Q(2,3)*D-Q(2,3)*Vd,Vd])]
Wr=(M[3,:]*V(ta))[0]
Gr=(M[4,:]*V(ta))[0]-Q(1,4)
eq(Gr-D/2+Vd-Wr/2,(D-yy)*(2*D+1)/(16*yy))
print('One unequal label and zero clean v: exact original fifth-root residuals')

R=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
src=R/'erk-five-real-rank-three-final'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='d7164bd445ebee7a25d09b9b1f9a8dcde1aaf03139d5bca0ae9151c3b4c76097'
with redirect_stdout(StringIO()) as buf:run_path(str(src))
assert buf.getvalue().splitlines()[-1]=='doubled-grid primitive: q**2*(-2*a + q)**2/4'
print('One unequal label and live clean v: pinned two literal chronology replays')

# One label, equal d: exact singular and regular four/five-row identities.
v3=-t*t/4
v4=-r*r*(3*t-2*r)/(4*t)
alpha=t/(3*t-2*r)
a42=r*r*(3*t-2*r)/(2*t)
a43=r*r*(r-t)/t**2
u4=a43*v3
m=t*(r-t)/(3*t-2*r)
g=lambda x:t*t-2+m*(x-t)
eq(u4,alpha*(r-t)*v4)
eq(a42+t**3*a43-r**4/4,g(r)*v4)
M=lambda x:S.Matrix([[1,t,r],[2*t/3,t*t,r*r],
    [alpha*(x-t)/2,v3,v4],[1+g(x)/2,t**3,r**3]])
B=lambda x:V([x*x/2,x**3/3,0,x**4/4])
eq(M(x).row_join(B(x)).det(),-r*t**2*x*x*(x-r)**2*(r-t)*(x-t)/(8*(2*r-3*t)))
for j,v in enumerate([0,t,r]):
    C=M(v)
    target=[-r**3*t**3*(r-t)/(4*(2*r-3*t)),-r*r*t**3*(r-t)/4,
            -r**3*t*t*(r-2*t)*(r-t)/(4*(2*r-3*t))][j]
    eq(C.extract([1,2,3],range(3)).det(),target)
    old=[V([0,0,0]),V([t*t/2,0,0]),V([a42,a43,0])][j]
    ez(C*old-B(v))
C=M(S.S(1))
eq(C.extract([0,1,2],range(3)).det(),
    r*t*(r-t)*(2*r*r-r*t-3*t)/(6*(2*r-3*t)))
eq(C.extract([1,2,3],range(3)).det(),
    -r*r*t*t*(r-t)*(r*t+r-3*t)/(4*(2*r-3*t)))
eq((2*r*r-r*t-3*t).subs(t,r/(3-r)),r*(r-1)*(2*r-3)/(r-3))
ez(C.subs({r:1,t:Q(1,2)})*V([3,-8,1]))
# At r=3t/2 use Av as a separate physical direction.
Rs=3*t/2
C=S.Matrix([[1,t,Rs],[2*t/3,t*t,Rs*Rs],
    [t*t/2,t**3-(t/2)*v3,Rs**3]])
eq(C.det(),3*t**5/32)
Xs=C.inv()*V([x*x/2,x**3/3,x**4/4])
eq(Xs[0],x*x*(2*x-3*t)**2/(2*t*t))
ez(Xs.subs(x,0));ez(Xs.subs(x,t)-V([t*t/2,0,0]))
ez(Xs.subs(x,Rs)-V([0,9*t/8,0]))
print('One equal label: literal fifth gates, guarded minors and r=3t/2 uniform solve')
