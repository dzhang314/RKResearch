"""Exact symbolic identities and rational regular-limit controls for the five-stage pair chart."""
from pathlib import Path
import sys,math,json
from functools import cache
import sympy as S
B=Path(__file__).resolve().parent
for p in (B.parent/'erk-near-order-p-stage-closure',B.parent/'near_order',B.parent.parent/'near_order'):
    if (p/'near_order.py').exists():sys.path.insert(0,str(p));break
from near_order import Q,trees,size,fac,weight
q=S.Rational
x,y,z=S.symbols('x y z')
c=(x,y,z)
def eq(e,f=0):
    assert S.cancel(e-f)==0,(e,f)
def formulas():
    w=[]
    for i,C in enumerate(c):
        X,Y=[v for j,v in enumerate(c) if j!=i]
        w.append(S.factor((q(1,5)-(X+Y)/4+X*Y/3)/(C*C*(C-X)*(C-Y))))
    for k in (2,3,4):eq(sum(W*C**k for W,C in zip(w,c)),q(1,k+1))
    P=(q(1,15)-z/12)/(y-z);R=(q(1,20)-x/12)/(y-x)
    a=y*y/(60*R*x*x);f=R/(w[2]*y*y);e=(q(1,12)-P-R)/(w[2]*x*x)
    eq(w[1]-60*P*R/y**2,x*(z-1)/(12*y**2*(x-y)*(y-z)))
    a,f,e=[S.factor(v.subs(z,1)) for v in (a,f,e)]
    w=[S.factor(v.subs(z,1)) for v in w];cl=S.Matrix([x,y,1]);W=S.Matrix([w]);T=S.Matrix([[0,0,0],[a,0,0],[e,f,0]])
    d=cl.applyfunc(lambda v:v**2)/2-T*cl
    ell=S.factor(q(1,2)-(W*cl)[0]);h=1-sum(w)
    eq(w[0],(5*y-3)/(60*x*x*(x-y)*(x-1)))
    eq(ell,q(1,6)-1/(12*x)-1/(12*y)+1/(20*x*y))
    eq(ell.subs(y,q(3,5)),q(1,36))
    eq((W*T*d)[0],q(1,24)-1/(60*x))
    eq(ell*y/(5*y-3)-(W*T*d)[0],(1-y)/(24*(5*y-3)))
    # Verify all order conditions in the regular limit, including every rooted-tree shape.
    for k in (2,3,4):eq((W*cl.applyfunc(lambda v:v**k))[0],q(1,k+1))
    eq((W*T*cl.applyfunc(lambda v:v*v))[0],q(1,12))
    eq((W*S.diag(*cl)*T*cl.applyfunc(lambda v:v*v))[0],q(1,15))
    eq((W*T*cl.applyfunc(lambda v:v**3))[0],q(1,20))
    eq((W*T*T*cl.applyfunc(lambda v:v*v))[0],q(1,60))
    return T,d,ell,h,w,cl
def example(T,d,ell,h,w,cl,x0,y0,t):
    def eval(v):
        z=S.cancel(v.subs({x:x0,y:y0}));return Q(int(S.numer(z)),int(S.denom(z)))
    T=[[eval(T[i,j])for j in range(i)]for i in range(3)];d=[eval(v) for v in d];ell=eval(ell);h=eval(h);w=[eval(v)for v in w];cl=[eval(v) for v in cl]
    A=[(),(t,)]+[tuple([cl[i]-sum(row)-d[i]/t,d[i]/t]+row)for i,row in enumerate(T)]
    b=[h-ell/t,ell/t]+w
    out=[];Ws=weight(A,b)
    epsmax=Q(0)
    for n in range(1,6):
        v=[fac(tt)*Ws(tt)-1 for tt in trees(n)];peak=max(map(abs,v));epsmax=max(epsmax,peak);out.append([n,len(v),str(peak)])
    M=max(abs(v)for row in [*A,b]for v in row)
    assert epsmax>0 and epsmax<Q(100)*t
    return dict(x=str(x0),y=str(y0),epsilon=str(t),relative_defect_div_epsilon=float(epsmax/t),M_times_epsilon=float(M*t),relative_error_by_grade=out)
def main():
    T,d,ell,h,w,cl=formulas();xs=[(q(9,20),q(3,5)),(q(1,3),q(2,3)),(q(1,4),q(3,4)),(q(-1,3),q(2,3))]
    A=[example(T,d,ell,h,w,cl,xx,yy,Q(1,n))for xx,yy in xs for n in (10**6,10**18)]
    out=dict(scope='separated finite nonzero later clocks, bounded regularized pair coefficients; not universal',symbolic_later_clock_constraint='x*(z−1)/(12*y^2*(x−y)*(y−z))',finite_nonzero_first_tail_weight_obstruction='(1−y)/(24*(5*y−3))',zero_first_tail_weight_clock='3/5',zero_first_tail_weight_ell='1/36',examples=A)
    (B/'first-pair.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n');print('symbolic replay passed, exact rational tree checks',17*len(A))
if __name__=='__main__':main()
