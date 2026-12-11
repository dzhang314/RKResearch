from fractions import Fraction as Q

def trim(a):
    a=list(a)
    while len(a)>1 and not a[-1]:
        a.pop()
    return a

def add(a,b):
    out=[Q(0)]*max(len(a),len(b))
    for i,v in enumerate(a):out[i]+=v
    for i,v in enumerate(b):out[i]+=v
    return trim(out)

def scale(a,b):return trim([v*b for v in a])
def sub(a,b):return add(a,scale(b,-1))
def mul(a,b):
    out=[Q(0)]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):out[i+j]+=u*v
    return trim(out)
def deriv(a):return trim([i*v for i,v in enumerate(a) if i] or [Q(0)])
def integ(a):return [Q(0)]+[v/Q(i+1) for i,v in enumerate(a)]
def rem(a,b):
    a=trim(a);b=trim(b)
    while len(a)>=len(b) and any(a):
        a=sub(a,[Q(0)]*(len(a)-len(b))+scale(b,a[-1]/b[-1]))
    return a
x=[Q(0),Q(1)]
xm=[Q(-1),Q(1)]
V3=[Q(-1,35),Q(3,7),Q(-9,7),Q(1)]
V4=mul(xm,V3)
J0=integ(V3);J1=integ(V4);J2=integ(mul(x,V4))
assert J0==scale(mul(x,deriv(V4)),Q(1,16))
# ODE and coefficient uniqueness: leading cubic cancels and at degrees 2,1,0 diagonal coefficients are nonzero.
def ode(p):return sub(add(mul(mul(x,xm),deriv(deriv(p))),mul([Q(-1),Q(3)],deriv(p))),scale(p,15))
assert ode(V3)==[Q(0)]
for j in range(3):
    mon=[Q(0)]*j+[Q(1)]
    op=ode(mon)
    assert len(op)==j+1 and op[-1]==j*(j+2)-15 and op[-1]!=0
L1=scale(xm,Q(16,15));L2=scale(mul(xm,[Q(-1),Q(15)]),Q(4,45))
assert rem(sub(J1,mul(L1,J0)),V4)==[Q(0)]
assert rem(sub(J2,mul(L2,J0)),V4)==[Q(0)]
assert sub(mul(L1,J2),mul(L2,J1))==scale(mul(mul(x,mul(xm,mul(xm,xm))),V3),Q(-4,45))
print("Exact unanchored cubic ODE, affine/quadratic primitive fits and final factorization verified.")
