#!/usr/bin/env python3
"""All first clocks with missing second-old label c=a, nonzero response."""
from pathlib import Path
from runpy import run_path
from math import isqrt,factorial
import sympy as sp
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
from witness import Ball,hull,integ,peval,prod,replay_root

import witness
assert __debug__
from json import loads
replay_root(head["packet"]/"root.json")
data=loads((head["packet"]/"root.json").read_text())
scale=1 << (Ball.bits-data["bits"])
center=[Ball(v*scale) for v in data["center"]]
preconditioner=[[Ball(v*scale) for v in row] for row in data["preconditioner"]]
radius=1 << (Ball.bits-300)
box=[Ball(v.lo-radius,v.hi+radius) for v in center]
step=witness.matvec(preconditioner,witness.eq(*center))
assert 2*max(a.bound() for a in step) < radius
jacP=witness.matmul(preconditioner,witness.jac(box))
identity=witness.eye(7,box[0])
assert 2*max(sum((a-b).bound() for a,b in zip(row1,row2))
             for row1,row2 in zip(identity,jacP)) < Ball.unit
_, v, w, p3, gamma, _, _=box
print("Re-enclosed the designated head at radius 2^-300.")
p=hull([1-gamma*x for x in (v,w,p3)])
m=[integ(p,j)/gamma**j for j in range(7)]
zero,one=Ball.fromval(0),Ball.fromval(1)
det=head["det"]
D5=[[m[i+j] for j in range(5)] for i in (0,1,2)] + [[m[i+j+1]/(j+1) for j in range(5)] for i in (0,1)]
d=det(D5);assert not d.contains0()
rhs=[[one,zero,zero,one,zero],[zero,one,zero,zero,one],[zero,zero,one,zero,zero]]
model=[[det([[b[i] if k==j else D5[i][k] for k in range(5)] for i in range(5)])/d for j in range(5)] for b in rhs]
def RT(t):
 return [a+t*b+t*t*c for a,b,c in zip(*model)]
y,c,z=sp.symbols('y c z')
r=sp.symbols('r:5')
ev=lambda t:sp.Matrix([[t**j for j in range(4)]])
mu=lambda t:sp.Matrix([[t**(j+1)/sp.Integer(j+1)-t**j for j in range(4)]])
rows=[mu(y),mu(c),ev(y),ev(c)]
N=[sp.factor(sp.Matrix.vstack(*[mu(z) if j==i else f for j,f in enumerate(rows)]).det()) for i in range(4)]
p0=sp.cancel(-24*N[0]/(c*c*(y-c)*(z-c)))
p1=sp.cancel(24*N[1]/(y*y*(y-c)*(y-z)))
P=sp.cancel(-576*(N[0]*N[3]*(z-y)-N[2]*N[1]*(z-c))/(c*c*y*y*(y-c)**3*(z-c)**2*(y-z)**2))
R=lambda t:sum(a*t**j for j,a in enumerate(r))
H=lambda t:sum(a*t**j for j,a in enumerate(r[:4]))
Am=sp.Poly(sp.cancel((c*c*y*y*(y-c)**3*R(z)+(y-z)*y*y*p1*R(c)-c*c*(z-c)*p0*R(y))/((z-y)*(z-c))),z)
An=sp.Poly(sp.cancel((p0*H(y)-y*y*(y-c)**2*H(z))/(z-y)),z)
P5=sp.Poly(P,z)
def res(P,Q):
 # Q is quadratic; coefficient 2 must be separated
 A=Q[2]; assert not A.contains0()
 rr=P[:]
 while len(rr)>2:
  B=rr[-1]
  rr=[v*A for v in rr[:-1]]
  rr[-2]-=B*Q[0]
  rr[-1]-=B*Q[1]
 q0,q1=rr
 return (A*q0*q0-Q[1]*q0*q1+Q[0]*q1*q1)/(A**4)
def roots(q):
    a,b,c=q
    assert not c.contains0()
    D=b*b-4*a*c
    if D.hi<0:
        return []
    e=Ball(isqrt(max(0,D.lo)*Ball.unit),isqrt(D.hi*Ball.unit)+1)
    return [(-b-e)/(2*c),(-b+e)/(2*c)]
rt=isqrt(2*Ball.unit**2)
assert rt*rt<2*Ball.unit**2<(rt+1)**2
root2=Ball(rt,rt+1)

Fm=sp.Poly(sp.cancel(Am.as_expr()/(y-c)),z)
assert P5.degree()==5 and Fm.degree()==An.degree()==2
assert sp.degree(P5.as_expr(),y)==3
assert sp.degree(Fm.as_expr(),y)==sp.degree(An.as_expr(),y)==4
Binf=z*z-(c+3)*z+c
Cinf=z*z+(2*c-6)*z-2*c+8
assert sp.expand(sp.Poly(P5.as_expr(),y).nth(3)-Binf*Cinf)==0
assert sp.expand(sp.Poly(Fm.as_expr(),y).nth(4)-4*c*c*r[4]*Binf)==0
assert sp.expand(sp.Poly(An.as_expr(),y).nth(4)+4*r[3]*Binf)==0

# Verify the universal y^4(y-c)^8 saturation by truncated exact
# division. At a center t, the first e remainder coefficients
# vanish. Both evaluations on quadratic roots have that factor,
# so the resultant has order at least 2e there.
for F in (Fm,An):
    for t,e in ((0,2),(c,4)):
        pd=[sp.diff(P5.as_expr(),y,j).subs(y,t)/factorial(j) for j in range(e)]
        fd=[sp.diff(F.as_expr(),y,j).subs(y,t)/factorial(j) for j in range(e)]
        assert sp.degree(fd[0],z)==2
        qs=[]
        for j in range(e):
            v=sp.cancel(pd[j]-sum(qs[j-i]*fd[i] for i in range(1,j+1)))
            q,w=sp.div(v,fd[0],z)
            assert sp.cancel(w)==0
            qs.append(sp.cancel(q))
print("Exact saturation and degree-twelve projected budgets checked.")

def interp(eval_at, nodes):
 ans=[zero]*len(nodes)
 for i,x in enumerate(nodes):
  rest=nodes[:i]+nodes[i+1:]
  w=eval_at(x)/prod(x-t for t in rest)
  ans=[a+w*b for a,b in zip(ans,hull(rest))]
 return ans
def compile_F(F,c0,rr):
 def coef(f):
  ans=[zero]*(sp.degree(f,y)+1)
  for ij,v in sp.Poly(f,y,c,*r).terms():
   w=(int(v.p)*one/int(v.q))*c0**ij[1]
   for a,k in zip(rr,ij[2:]):w*=a**k
   ans[ij[0]]+=w
  return ans
 return [coef(F.nth(j)) for j in range(F.degree()+1)]
def bisect(row):
 left,right=[row[0]],[row[-1]]
 while len(row)>1:
  row=[Ball((a.lo+b.lo)//2,(a.hi+b.hi+1)//2) for a,b in zip(row,row[1:])]
  left.append(row[0]);right.append(row[-1])
 return left,right[::-1]
def cover(co, depth=43):
 assert not co[-1].contains0()
 n=len(co)-1
 out=[]
 for sign in (1,-1):
  stack=[([v*(sign**j*factorial(j)*factorial(n-j)) for j,v in enumerate(co)],0,0)]
  while stack:
   row,k,d=stack.pop()
   if all(a.lo>0 for a in row) or all(a.hi<0 for a in row):continue
   if d==depth:
    assert k+1 < 1<<d
    t=Ball(k*(Ball.unit>>d),(k+1)*(Ball.unit>>d))
    out.append(sign*t/(one-t))
   else:
    stack.extend((ch,2*k+i,d+1) for i,ch in enumerate(bisect(row)))
 merged=[]
 for v in sorted(out,key=lambda v:v.lo):
  if merged and merged[-1].hi>=v.lo:
   p=merged.pop(); merged.append(Ball(p.lo,max(p.hi,v.hi)))
  else:merged.append(v)
 return merged

def M(f):
    assert len(f)<=len(m)
    return sum(a*b for a,b in zip(m,f))


def mucheck(s,f):
    return peval([zero]+[a/(j+1) for j,a in enumerate(f)],s)-peval(f,s)


def sep(x):
    assert not x.contains0()
    return x


def me(x):
    return [x**(j+1)/(j+1)-x**j for j in range(4)]


def ee(x):
    return [x**j for j in range(4)]


if __name__ == "__main__":
    projected=early_candidates=terminal_absent=terminal_normalizations=0
    for c0 in (2-root2,2+root2):
        tm=RT(c0)
        rT=[peval(K,c0) for K in model]
        Pc=compile_F(P5,c0,[zero]*5)
        fs=[(Fm,tm,c0,True)]
        terminals=roots(rT)
        assert len(terminals)==2
        sep(terminals[0]-terminals[1])
        for t in terminals:
            pv=RT(t)
            sep(t-c0)
            h=[zero]*4
            h[-1]=pv[-1]
            for j in (2,1,0):
                h[j]=pv[j+1]+c0*h[j+1]
            fs.append((An,h+[zero],t,False))
        for F,rr,t,is_c in fs:
            sep(rr[4] if is_c else rr[3])
            Fc=compile_F(F,c0,rr)
            pn=lambda y:[peval(f,y) for f in Pc]
            fn=lambda y:[peval(f,y) for f in Fc]
            nodes=[one*j/2 for j in range(-6,8) if j!=0]
            cs=interp(lambda y:res(pn(y),fn(y))/(y**4*(y-c0)**8),nodes)
            ys=cover(cs,85)
            projected+=len(ys)
            for y0 in ys:
                sep(y0)
                sep(y0-c0)
                q=fn(y0)
                for z0 in roots(q):
                    if not peval(pn(y0),z0).contains0():
                        continue
                    early_candidates+=1
                    sep(z0-c0)
                    sep(z0-y0)
                    mat=[me(y0),me(c0),ee(y0),ee(c0)]
                    D=det(mat)
                    n=[det(mat[:i]+[me(z0)]+mat[i+1:]) for i in range(4)]
                    kz=-n[1]*(y0-c0)/sep(D*(z0-y0))
                    if not n[0].contains0():
                        ky=-n[1]*(z0-c0)/sep(n[0]*(z0-y0))
                    else:
                        ky=-n[3]/sep(n[2])
                    sep(ky)
                    A=mucheck(y0,hull([zero,c0]))
                    B=mucheck(y0,hull([c0]))
                    C0=(A+c0**3*ky/6)/sep(B+c0*c0*ky/2)
                    partial=[y0,z0,c0,C0,one]
                    for i,x in enumerate(partial):
                        for w in partial[:i]:
                            sep(x-w)
                    B5=hull(partial)
                    s=M([zero]+B5)/sep(M(B5))
                    labels=[y0,z0,c0,C0,one,s]
                    for i,x in enumerate(labels):
                        for w in labels[:i]:
                            sep(x-w)
                    if not is_c:
                        for w in labels[2:]:
                            sep(t-w)
                        terminal_absent+=1
                        continue
                    # The c-entry of e_c/q_c is (1-kappa_c) R_c(c).
                    # q_c B6'(c)=D_c and pi(c)=kappa_c D_c.
                    dy,dz,dc=[sep(M(hull(labels[:i]+labels[i+1:]))) for i in range(3)]
                    pi_c=ky*dy+(c0-y0)*(kz*dz-ky*dy)/sep(z0-y0)
                    gate=sep((dc-pi_c)*peval(rr,c0)-prod(c0-v for v in (labels[:2]+labels[3:])))
                    assert min(abs(gate.lo),abs(gate.hi)) > 16*Ball.unit
                    terminal_normalizations+=1
            print("Fixed missing/terminal:",head["enclose"](c0,9),head["enclose"](t,9),
                  "projected intervals:",len(ys))
    assert (projected,early_candidates,terminal_absent,terminal_normalizations)==(34,34,20,14)
    print("Fixed missing c=a: 20 terminal absences, 14 missing-terminal normalizations.")
