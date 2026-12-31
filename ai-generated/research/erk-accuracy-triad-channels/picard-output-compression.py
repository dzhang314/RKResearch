"""Exact quadratic-field terminal quadrature and independent direct-stage replay."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import importlib.util
import sys
sys.dont_write_bytecode=True
import numpy as np
import sympy as S
import mpmath as mp

# Reuse the existing exact rational baseline and rooted-tree enumerator.
spec=importlib.util.spec_from_file_location("picard", Path(__file__).with_name("polynomial-damping-picard.py"))
picard=importlib.util.module_from_spec(spec);spec.loader.exec_module(picard)
dot,trees,order,factorial=picard.dot,picard.trees,picard.order,picard.factorial

p,r=5,1
mu=lambda n:S.Rational(1,n+1) if n<p else S.S.Zero
x=S.symbols("x")
# Terminal nodal polynomial has 0 and two rational roots. The other two
# roots are determined by the two orthogonality equations.
a,b=S.Rational(-4,3),S.Rational(-2,3)
u,v=S.Rational(-27552,10621),S.Rational(15312,10621)
Q=S.Poly(x*(x-a)*(x-b)*(x*x+u*x+v),x)
assert all(sum(Q.nth(i)*mu(i+j)for i in range(6))==0 for j in range(2))
disc=u*u-4*v
assert disc>0
K=S.QQ.algebraic_field(S.sqrt(disc))
R=lambda z:K.from_sympy(S.sympify(z))
O,I=K.zero,K.one
nodes=list(map(R,[0,a,b,(-u-S.sqrt(disc))/2,(-u+S.sqrt(disc))/2]))
assert len(set(nodes))==5
def polmul(a,b):
    z=[O]*(len(a)+len(b)-1)
    for i,f in enumerate(a):
        for j,g in enumerate(b):z[i+j]+=f*g
    return z
def cardinal(nodes,i):
    poly=[I];den=I
    for j,t in enumerate(nodes):
        if j!=i:
            poly=polmul(poly,[-t,I]); den*=nodes[i]-t
    return [z/den for z in poly]
def primitive(poly,x):
    return sum(z*x**(k+1)/R(k+1) for k,z in enumerate(poly[:p]))
def rows(donors,receivers):
    L=[cardinal(donors,j)for j in range(len(donors))]
    return [[primitive(f,t)for f in L]for t in receivers]
out=[primitive(cardinal(nodes,i),I)for i in range(5)]
assert all(dot(out,[t**d for t in nodes])==R(mu(d))for d in range(p+r+1))

def construct(donors):
    assert len(donors)==7 and len(set(donors))==7 and O in donors
    sets=[donors]*3+[nodes]
    nz=[[t for t in st if t!=O]for st in sets]
    starts=[1,7,13,19];s=23
    A=[[O]*s for _ in range(s)]
    def idx(l,t):return 0 if t==O else starts[l]+nz[l].index(t)
    for t in nz[0]:A[idx(0,t)][0]=t
    for l in range(1,4):
        for t,row in zip(nz[l],rows(sets[l-1],nz[l])):
            for z,w in zip(sets[l-1],row):A[idx(l,t)][idx(l-1,z)]=w
    b=[O]*s
    for t,w in zip(nodes,out):b[idx(3,t)]=w
    c=[O]+sum(nz,[])
    assert c==[sum(row)for row in A]
    assert all(A[i][j]==O for i in range(s)for j in range(i,s))
    return A,b,c

def verify(entry):
    A,b,c=entry; s=len(A)
    nz=[[(j,x)for j,x in enumerate(row)if x!=O]for row in A]
    mat=lambda v:[sum((x*v[j]for j,x in row),O)for row in nz]
    @lru_cache(None)
    def phi(t):
        z=[I]*s
        for u in t:z=[x*y for x,y in zip(z,mat(phi(u)))]
        return z
    count=0
    for n in range(1,p+1):
        for t in trees(n):
            assert dot(b,phi(t))*factorial(t)==I
            count+=1
    assert mat(mat(mat(mat(mat([I]*s)))))==[O]*s
    for deg in range(1,p+1):
        for coeff in [(F(1,3),F(-2,7)),(F(-3,5),F(4,9)),(F(7),F(11))]:
            h,t=R(S.Rational(2,7)),R(S.Rational(1,3));slopes=[];y=t**deg
            for ci,row in zip(c,A):
                ti=t+h*ci; Y=y+dot(row,slopes)
                slopes.append(h*deg*ti**(deg-1)+(R(coeff[0])+R(coeff[1])*ti)*(Y-ti**deg))
            assert y+dot(b,slopes)==(t+h)**deg
    return count

def val(x):return float(K.to_sympy(x))
def scores(entry):
    A,b,c=entry
    return (sum(abs(val(x))for x in b),max(sum(abs(val(x))for x in row)for row in A),
        max(abs(val(t))for t in c))

if __name__ == "__main__":
    print("nodal polynomial",Q.as_expr(),"discriminant",disc)
    print("terminal nodes",list(map(val,nodes)),"weights",list(map(val,out)))
    for h in (F(1,2),F(3,5),F(2,3),F(3,4),F(4,5),F(1)):
        e=construct([R(j*S.Rational(h)) for j in range(-3,4)]);print("spacing",h,scores(e))
    entry=construct(nodes+[R(S.Rational(-13,8)),R(S.Rational(3,2))])
    print("selected shared donor grid",scores(entry), "max coefficient", max(abs(val(z))for row in entry[0]for z in row))
    print("tree conditions",verify(entry),"exact tracking cases",15)
    # Terminal four-node rules cannot include zero: the unique nodal
    # polynomial satisfying the three orthogonality equations has nonreal roots.
    Q4=x**4+S.Rational(4,11)*x**3+(S.Rational(57,2)*S.Rational(4,11)-6)*x**2+(S.Rational(36,5)-S.Rational(147,5)*S.Rational(4,11))*x
    assert all(sum(S.Poly(Q4,x).nth(i)*mu(i+j)for i in range(5))==0 for j in range(3))
    assert S.Matrix([[mu(i+j)for i in range(1,4)]for j in range(3)]).det()!=0
    assert S.Poly(Q4,x).count_roots(-S.oo,S.oo)<4
    H=S.Matrix([[mu(i+j)for j in range(4)]for i in range(4)])
    assert H.det()!=0
    print("four-node Hankel determinant",H.det(),"origin-constrained polynomial",Q4)
    # Replay smooth stiff family at 60 digits, and binary32/64 quadratic tracking.
    baseline=picard.construct(5,1,[F(i,2)for i in range(-3,4)])
    mp.mp.dps=60
    def to_mp(z):return mp.mpf(str(K.to_sympy(z).evalf(70)))
    def to_mp_q(z):return mp.mpf(z.numerator)/z.denominator
    def run(e,N,conv):
        A,b,c=e; h=mp.mpf(1)/N;y=mp.mpf(1)
        aa=[[(j,conv(z))for j,z in enumerate(row)if z]for row in A]
        bb=list(map(conv,b));cc=list(map(conv,c))
        for n in range(N):
            t=n*h;Kval=[]
            for ci,row in zip(cc,aa):
                ti=t+h*ci;exact=mp.exp(ti);Y=y+sum(w*Kval[j]for j,w in row)
                Kval.append(h*exact-(1+ti)/2*(Y-exact))
            y+=dot(bb,Kval)
        return abs(y-mp.e)
    def float_run(e,N,dtype,conv):
        A,b,c=e;a=np.array([[conv(z)for z in row]for row in A],dtype=dtype)
        b=np.array([conv(z)for z in b],dtype=dtype);c=np.array([conv(z)for z in c],dtype=dtype)
        h=dtype(1/N);y=dtype(0);one=dtype(1);half=dtype(.5)
        for n in range(N):
            t=dtype(n)*h;v=[]
            for i,row in enumerate(a):
                ti=t+h*c[i];inc=dtype(0)
                for j,z in enumerate(v):inc+=row[j]*z
                v.append(h*ti-(one+ti)*half*(y+inc-ti*ti*half))
            inc=dtype(0)
            for w,z in zip(b,v):inc+=w*z
            y+=inc
        return abs(float(y)-.5)
    for name,e,conv,convf in [("23-stage",entry,to_mp,val),("25-stage",baseline,to_mp_q,float)]:
        last=None
        for N in (16,64,256):
            err=run(e,N,conv)
            print(name,"exp",N,mp.nstr(err,12),"-" if last is None else float(mp.log(last/err,4)))
            last=err
        for N in (63,255,1024):
            print(name,"quadratic",N,float_run(e,N,np.float32,convf),float_run(e,N,np.float64,convf))
