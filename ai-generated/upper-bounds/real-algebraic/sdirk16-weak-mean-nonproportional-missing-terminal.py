#!/usr/bin/env python3
"""Exact closure of the nonproportional c=b, T=c, both-fresh-first-two branch."""
assert __debug__
import sympy as s
y,z,c,C=s.symbols('y z c C')
ev=lambda t:s.Matrix([[t**j for j in range(4)]])
mu=lambda t:s.Matrix([[t**(j+1)/s.Integer(j+1)-t**j for j in range(4)]])
rows=[mu(y),mu(c),ev(y),ev(c)]
N=[s.factor(s.Matrix.vstack(*[mu(z) if j==i else f for j,f in enumerate(rows)]).det()) for i in range(4)]
kyu=s.expand(6*(y**3/3-(c+C)*y**2/2+c*C*y-(y-c)*(y-C)))
kyd=c**2*(3*C-c)
g=s.factor(N[0]*kyu*(z-y)+N[1]*(z-c)*kyd)
h=s.factor(N[3]*kyd+N[2]*kyu)


div=c*c*(y-c)**2*(z-y)*(z-c)/24
GG=s.cancel(g/div);HH=s.cancel(h/div)
Cpoly=C*C-4*C+2
mod=lambda F:s.rem(F,Cpoly,C)

r=s.symbols('r:5')
p0=s.cancel(-24*N[0]/(c*c*(y-c)*(z-c)))
p1=s.cancel(24*N[1]/(y*y*(y-c)*(y-z)))
R=lambda t:sum(a*t**j for j,a in enumerate(r))
Fm=s.cancel((c*c*y*y*(y-c)**3*R(z)+(y-z)*y*y*p1*R(c)-c*c*(z-c)*p0*R(y))/((z-y)*(z-c)*(y-c)))

gen=(y,c,C)
P=lambda x:s.Poly(x,*gen,domain=s.QQ)
gg,hg,fg=[s.Poly(f,z) for f in (GG,HH,Fm)]
fs=lambda p,n:[P(p.nth(i)) for i in range(n)]
mat=[fs(hg,4),[P(0),*fs(hg,3)],fs(gg,4)]
def d3(m):
 (a,b,c),(d,e,f),(g,h,i)=m
 return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
cof=[(-1)**(3+j)*d3([r[:j]+r[j+1:] for r in mat]) for j in range(3)]
bare=[]

bare=[s.rem(sum(a*P(fg.nth(j).diff(rj)) for j,a in enumerate(cof)).exquo(P(y**4*(y-c)**4)).as_expr(),Cpoly,C) for rj in r]
R0=s.cancel(s.resultant(GG,HH,z)/(y**4*(y-c)**4))
R=s.rem(R0,Cpoly,C)

from math import comb
from sympy.polys.rings import ring
from itertools import permutations
K=s.QQ.algebraic_field(2-s.sqrt(2))
a=K.unit
gy=K.poly_ring(y)
tvars=ring('p0,p1,p2,p3,p4',K)
M,*par=tvars
zz=gy.zero
one=gy.one
# Every coefficient polynomial is represented over K=Q[C]/(C²−4C+2).
# Using the embedding 2−sqrt2 here is exact, and conjugation proves identities for both.
def conv(f):
 by={}
 for (i,j),v in s.Poly(f,y,C,domain=s.QQ).terms():
   by[(i,)]=by.get((i,),K.zero)+K.convert(v)*a**j
 return gy.ring.from_dict(by)

assert K.to_sympy(a)==2-s.sqrt(2)
def coeff(f,t0,e):
 pp=s.Poly(f,c)
 result=[zz]*e
 for j in range(pp.degree()+1):
  fj=conv(pp.nth(j))
  for i in range(min(j+1,e)):
    result[i]+=fj*(K.convert(comb(j,i))*t0**(j-i))
 return result

def hensel(rr,p0):
 q0,r0=rr[0].div(p0); assert not r0
 # Use domain PolyElement's GF-Q quotient inversion via SymPy dense polynomial.
 qs=s.Poly.from_dict(q0.to_dict(),y,domain=K)
 ps=s.Poly.from_dict(p0.to_dict(),y,domain=K)
 inv=gy.ring.from_dict(qs.invert(ps).rep.to_dict())
 pp,qq=[p0],[q0]
 for j in range(1,len(rr)):
    E=rr[j]-sum((pp[i]*qq[j-i]for i in range(1,j)),zz)
    N=(E*inv).rem(p0)
    pp.append(N);qq.append((E-N*q0).exquo(p0))
 return pp
def divided(fs,pp):
    qs=[];rem=[]
    for j,f in enumerate(fs):
        v=f-sum((qs[j-i]*pp[i]for i in range(1,j+1)),zz)
        q,r=v.div(pp[0]);qs.append(q);rem.append(r)
    return rem
def shifted(fs,pp):
    ygen=gy.ring.gens[0]
    return divided([f*ygen for f in fs],pp)
def determinant(A,e):
    zero=[M.zero]*e
    one=[M.one]+[M.zero]*(e-1)
    def mul(p,q):
        zz=[M.zero]*e
        for i,x in enumerate(p):
            if not x:continue
            for j,y in enumerate(q[:e-i]):
                if y:zz[i+j]+=x*y
        return zz
    out=zero[:]
    for sigma in permutations(range(len(A))):
         pw=one
         for i,j in enumerate(sigma):
            pw=mul(pw,A[i][j])
         sign=(-1)**sum(sigma[i]>sigma[j]for i in range(len(A))for j in range(i+1,len(A)))
         out=[a+sign*b for a,b in zip(out,pw)]
    return out
for val,p,deg,e in ((K.zero,conv(2*y*y-(3*C+6)*y+6*C).monic(),2,16),
                    (a,conv(y+C-4),2,3),(4-a,conv(y-C),3,6)):
 pp=hensel(coeff(R,val,e),p**deg)
 n=pp[0].degree()
 WS=[divided(coeff(f,val,e),pp)for f in bare]
 data=[]
 for W in WS:
    col=[W]
    for i in range(1,n):col.append(shifted(col[-1],pp))
    data.append(col)
 j0=min(k for col in data for row in col for k,p in enumerate(row) if p)
 A=[[[sum((param*data[i][j][k].get((l,),K.zero)for i,param in enumerate(par)),M.zero)
      for k in range(j0,e-j0*(n-1))] for j in range(n)] for l in range(n)]
 result=determinant(A,e-j0*n)

 assert not any(result)


# Projected c degree at infinity: eight bounded roots y of R, including
# the four at the double roots of Ainf, and at most two escaping linearly.
B0=y*y-(3*C+3)*y+3*C
Ainf=y*y-(2*C+2)*y+2*C
def modq(f,g):
    q,w=s.div(f,g,y)
    assert s.rem(w,Cpoly,C)==0
    return s.rem(q,Cpoly,C)
b3=modq(s.rem(R.subs(c,3*C),Cpoly,C),B0**5)
assert s.degree(b3,y)==0 and conv(b3)
for V in (GG,HH):
    for f in s.Poly(V.subs(c,3*C),z).all_coeffs():
        modq(s.rem(f,Cpoly,C),B0)
assert s.degree(R,y)==10 and s.degree(R,c)==6
assert s.Poly(R,y,c).total_degree()<=14 and s.degree(s.Poly(R,y).nth(10),c)==4
p6=modq(s.Poly(R,c).nth(6),Ainf**2)
assert conv(p6).gcd(conv(Ainf))==gy.one
modq(s.Poly(R,c).nth(5),Ainf)
for f in bare:
    assert s.degree(f,y)<=6 and s.degree(f,c)<=6 and s.Poly(f,y,c).total_degree()<=11
    modq(s.Poly(f,c).nth(6),Ainf**2)
    modq(s.Poly(f,c).nth(5),Ainf)
print("Exact shared projection, 55 guarded factor powers, and degree 51 checked.",flush=True)

assert [[s.degree(s.Poly(P,c).nth(i),y) for i in range(s.degree(P,c)+1)] for P in (R,)]==[[10,10,10,10,10,9,8]]

from pathlib import Path
from runpy import run_path
from math import isqrt,factorial
from json import loads
base=Path(__file__).resolve().parent
head=run_path(str(base/"sdirk16-triple-port.py"))
head["triple"].setup()
import witness as w
from witness import Ball,hull,integ,peval,prod
Ball.bits=1664
Ball.unit=1<<Ball.bits
before=w.replay_root(head["packet"]/"root.json")
seal=loads((head["packet"]/"root.json").read_text())
scale=1<<(Ball.bits-seal["bits"])
mid=[Ball(i*scale) for i in seal["center"]]
pre=[[Ball(i*scale) for i in row] for row in seal["preconditioner"]]
for _ in range(6):
    change=w.matvec(pre,w.eq(*mid))
    mid=[Ball(i.lo-(j.lo+j.hi)//2) for i,j in zip(mid,change)]
rad=1<<(Ball.bits-1400)
box=[Ball(i.lo-rad,i.hi+rad) for i in mid]
assert all(b.lo<v.lo<=v.hi<b.hi for b,v in zip(before,box))
cor=w.matvec(pre,w.eq(*mid))
jac=w.matmul(pre,w.jac(box))
assert 2*max(v.bound() for v in cor)<rad
assert 2*max(sum((a-b).bound() for a,b in zip(r1,r2)) for r1,r2 in zip(w.eye(7,box[0]),jac))<Ball.unit
_,v1,v2,v3,gamma,_,_=box
p=hull([1-gamma*x for x in (v1,v2,v3)])
moment=[integ(p,j)/gamma**j for j in range(7)]
one,zero=Ball.fromval(1),Ball.fromval(0)
det=head["det"]
rows=[[moment[i+j] for j in range(5)] for i in (0,1,2)]+[
      [moment[i+j+1]/(j+1) for j in range(5)] for i in (0,1)]
D=det(rows);assert not D.contains0()
rhs=[[one,zero,zero,one,zero],[zero,one,zero,zero,one],[zero,zero,one,zero,zero]]
model=[[det([[b[i] if j==k else rows[i][j] for j in range(5)]for i in range(5)])/D
        for k in range(5)] for b in rhs]
print("refined sealed head",flush=True)
def sep(x):
    assert not x.contains0()
    return x
def compiled(f,old):
    co=[[zero]*(s.degree(f,y)+1) for _ in range(s.degree(f,c)+1)]
    for (i,j,k),v in s.Poly(f,y,c,C).terms():
        co[j][i]+=(int(v.p)*one/int(v.q))*old**k
    return co
def evaluate(co,Y):
    return [peval(row,Y) for row in co]
def add_scaled_shift(out,polys,mult):
    for j,row in enumerate(polys):
        for k,b in enumerate(mult):
            for i,a in enumerate(row):
                out[j+k][i]+=a*b
def det_pivot(A):
    A=[r[:] for r in A]
    ans=one
    n=len(A)
    for i in range(n):
        pivot=max(range(i,n),key=lambda j:0 if A[j][i].contains0() else min(abs(A[j][i].lo),abs(A[j][i].hi)))
        if A[pivot][i].contains0():
            # Exact Hadamard bound for remaining determinant using row l1 norms.
            edge=abs(ans.bound())
            for r in A[i:]:
                edge=-((-edge*sum(v.bound() for v in r[i:]))//Ball.unit)
            return Ball(-edge,edge)
        if pivot!=i:
            A[pivot],A[i]=A[i],A[pivot]
            ans=-ans
        d=A[i][i]
        ans*=d
        if i+1==n:return ans
        for j in range(i+1,n):
            if A[j][i].lo==A[j][i].hi==0:continue
            m=A[j][i]/d
            for k in range(i+1,n):A[j][k]-=m*A[i][k]
    return ans
def res(p,q):
    n,m=len(p)-1,len(q)-1
    M=[[zero]*j+p+[zero]*(m-1-j) for j in range(m)]+[
       [zero]*j+q+[zero]*(n-1-j) for j in range(n)]
    return det_pivot(M)
def interpolate(values,x):
    out=[zero]*len(values)
    basis=[one]
    for j in range(len(values)):
        a=values[0]/factorial(j)
        for i,b in enumerate(basis):
            out[i]+=a*b
        basis=[v*(x-j)+u for v,u in zip(basis+[zero],[zero]+basis)]
        values=[v-u for u,v in zip(values,values[1:])]
    return out
def bisect(row):
    left,right=[row[0]],[row[-1]]
    while len(row)>1:
        row=[Ball((a.lo+b.lo)//2,(a.hi+b.hi+1)//2) for a,b in zip(row,row[1:])]
        left.append(row[0]);right.append(row[-1])
    return left,right[::-1]

def cover(co,depth):
    sep(co[-1])
    n=len(co)-1
    out=[]
    for sign in (1,-1):
        row=[v*(sign**j*factorial(j)*factorial(n-j)) for j,v in enumerate(co)]
        stack=[([v.lo for v in row],[v.hi for v in row],0,0)]
        todo=0
        def xy(t):return sign*t/(one-t)
        while stack:
            vl,vh,k,d=stack.pop();todo+=1
            assert todo<10000,("too many subdivisions",len(co),d)
            ps=[int(a>0)-int(b<0) for a,b in zip(vl,vh)]
            if all(a>0 for a in ps) or all(a<0 for a in ps):
                continue
            step=Ball.unit>>d
            a,b=k*step,(k+1)*step
            if d==depth or not any(ps):
                assert b<Ball.unit
                out.append(xy(Ball(a,b)))
                continue
            if all(ps) and sum(u!=v for u,v in zip(ps,ps[1:]))==1:
                low,high=a,b
                while high-low>Ball.unit>>depth:
                    m=(low+high)//2
                    f=peval(co,xy(Ball(m)))
                    ss=int(f.lo>0)-int(f.hi<0)
                    if not ss:
                        break
                    if ss==ps[0]:low=m
                    else:high=m
                if high-low<=Ball.unit>>depth:
                    out.append(xy(Ball(low,high)))
                    continue
            ls,hs=[vl[0]],[vh[0]]
            lsr,hsr=[vl[-1]],[vh[-1]]
            while len(vl)>1:
                vl=[(a+b)>>1 for a,b in zip(vl,vl[1:])]
                vh=[(a+b+1)>>1 for a,b in zip(vh,vh[1:])]
                ls.append(vl[0]);hs.append(vh[0]);lsr.append(vl[-1]);hsr.append(vh[-1])
            stack.extend(((ls,hs,k*2,d+1),(lsr[::-1],hsr[::-1],k*2+1,d+1)))
        if len(co)>22: print("cover calls",len(co),sign,todo,flush=True)
    merged=[]
    for v in sorted(out,key=lambda v:v.lo):
        if merged and merged[-1].hi>=v.lo:
            p=merged.pop()
            merged.append(Ball(p.lo,max(v.hi,p.hi)))
        else:
            merged.append(v)
    return merged

def fcompile(f,A):
    return [[[(int(v.p)*one/int(v.q))*A**k,i,j] for (i,j,k),v in s.Poly(s.Poly(f,z).nth(w),y,c,C).terms()]
            for w in range(s.degree(f,z)+1)]
def feval(co,Y,D):
    return [sum(v*Y**i*D**j for v,i,j in row) for row in co]
def roots(q):
    if len(q)==3:
        a,b,c=q
        sep(c)
        D=b*b-4*a*c
        if D.hi<0:return []
        e=Ball(isqrt(max(D.lo,0)*Ball.unit),isqrt(D.hi*Ball.unit)+1)
        return [(-b-e)/(2*c),(-b+e)/(2*c)]
    return cover(q,100)
def M(f):
    assert len(f)<=len(moment)
    return sum(a*b for a,b in zip(moment,f))
MU=lambda t:[t**(i+1)/(i+1)-t**i for i in range(4)]
EV=lambda t:[t**i for i in range(4)]
rt=isqrt(2*Ball.unit**2)
assert rt**2<2*Ball.unit**2<(rt+1)**2
counts=[]
for old in (2-Ball(rt,rt+1),2+Ball(rt,rt+1)):
    rp=compiled(R,old)
    wp=[[zero]*7 for _ in range(9)]
    for j,p in enumerate(bare):
        add_scaled_shift(wp,compiled(p,old),[v[j] for v in model])
    assert len(rp)==7 and len(wp)==9

    def hx(co,x):
        return [peval([r[i] if i<len(r) else zero for r in co],x) for i in range(max(map(len,co)))]
    GF,HF=[fcompile(f,old) for f in (GG,HH)]
    MF=[fcompile(Fm.diff(p),old) for p in r]
    shift=one*51/2
    def evalproj(x):
        return res(hx(rp,x),hx(wp,x))/((x-3*old)**30*x**16*(x-old)**3*(x+old-4)**6)
    values=[evalproj(-shift+j) for j in range(52)]
    pr=interpolate(values,shift)
    print("projection lc/width",sep(pr[-1]).lo>0, (pr[-1].hi-pr[-1].lo).bit_length()-Ball.bits,flush=True)
    assert (peval(pr,one*99/2)-evalproj(one*99/2)).contains0()
    CS=cover(pr,80)
    print("Projected clock boxes",head["enclose"](old,7),len(CS),flush=True)
    ny,nz,late,skip=0,0,0,0
    for D0 in CS:
        for x in (D0,D0-one,D0-old,D0-3*old,D0+old-4):
            sep(x)
        dr,dw=hx(rp,D0),hx(wp,D0)
        if dr[-1].contains0():
            sep(dw[-1])
            YS=[b for b in cover(dw,62) if peval(dr,b).contains0()]
        else:
            YS=[b for b in cover(dr,62) if peval(dw,b).contains0()]
        ny+=len(YS)
        for Y in YS:
            rf=[v0+D0*v1+D0**2*v2 for v0,v1,v2 in zip(*model)]
            gg,hh=feval(GF,Y,D0),feval(HF,Y,D0)

            fl=[feval(v,Y,D0) for v in MF]
            ff=[sum(a*v[j] for a,v in zip(rf,fl)) for j in range(3)]
            choices=[p for p in (hh,ff,gg) if not p[-1].contains0()]
            assert choices,("zero all three z pivots",head["enclose"](Y,10),head["enclose"](D0,10))
            for Z in roots(choices[0]):
                if not all(peval(p,Z).contains0() for p in (gg,hh,ff)):continue
                nz+=1
                guards=[Y,Y-one,Y-old,Y-D0,D0,D0-one,D0-old,3*old-D0,Z-one,Z-old,Z-D0,Z-Y]
                ref=lambda a:head["enclose"](a,9)
                assert all(not t.contains0() for t in guards),(
                    "lost clock divisor",[i for i,t in enumerate(guards) if t.contains0()],[ref(t)for t in (Y,D0,Z)])
                mat=[MU(Y),MU(D0),EV(Y),EV(D0)]
                den=sep(det(mat))
                n1=det([mat[0],MU(Z),mat[2],mat[3]])
                ky=peval([6*(-D0*old),6*(D0*old+D0+old),-3*(D0+old)-6,2*one],Y)/(D0*D0*(3*old-D0))
                kz=-n1*(Y-D0)/(den*(Z-Y))
                t2=(Y-D0)*ky*peval(rf,Z)-kz*((Y-Z)*ky*peval(rf,D0)+(Z-D0)*peval(rf,Y))
                if not t2.contains0():
                    print("spurious W",*[ref(v) for v in (Y,D0,Z,t2)],flush=True)
                    continue
                B5=hull([Y,Z,D0,old,one])
                T=M([zero]+B5)/sep(M(B5))
                labs=[Y,Z,D0,old,one,T]
                vv=[M(hull(labs[:i]+labs[i+1:]))for i in range(6)]
                p0=ky*vv[0]+(D0-Y)*(kz*vv[1]-ky*vv[0])/(Z-Y)
                gate=(vv[2]-p0)*peval(rf,D0)-prod(D0-u for u in labs if u is not D0)
                sep(gate)
                assert (1<<22)*min(abs(gate.lo),abs(gate.hi))>Ball.unit
                late+=1
    counts.append((len(CS),ny,nz,late))
    print("Certified fibers",*counts[-1],flush=True)
assert counts==[(24,24,22,22),(16,16,14,14)]
