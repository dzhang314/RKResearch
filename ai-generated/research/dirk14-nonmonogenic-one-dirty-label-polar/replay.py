"""Both exact polar orientations, formal free repeat, and independent seventh gates."""
import sympy as s
from sys import argv
X,h,g,L=s.symbols('X h g L')
sgn=1 if not argv[1:] else -1
U=(1+sgn/s.sqrt(5))/2
V=1-U
K=s.QQ.algebraic_field(s.sqrt(5))
def sm(f):return s.radsimp(s.cancel(f)).expand()
def dot(a,b):return sm(sum(x*y for x,y in zip(a,b)))
def C(nodes):
    return [s.Poly(s.prod((X-t)/(x-t) for j,t in enumerate(nodes)if i!=j),X) for i,x in enumerate(nodes)]
def row(nodes,ms):
    return [dot([d for (_,),d in p.terms()],[ms[k]for(k,),d in p.terms()]) for p in C(nodes)]
def fit(xs,ys):return sm(sum(p.as_expr()*v for p,v in zip(C(xs),ys)))
def mom(a,xs,j):return dot(a,[x**j if j else 1 for x in xs])
H=s.Rational(1,6)
a1=[s.Rational(1,2)]*2
a_u=row([0,1,U],[U,U**2/2,U**3/3])
Gu=sm(a_u[1]*H)
B=sm(3*(U-1)*(U-2))
n=[0,1,U,V]
a_v0=row(n,[V,V**2/2,V**3/3,V**4/4+B*g])
Gv=sm(s.solve(g-H*a_v0[1],g)[0])
a_v=[sm(t.subs(g,Gv))for t in a_v0]
T4=fit([U,V],[(mom(a_u,n,4)-U**5/5)/Gu,(mom(a_v,n,4)-V**5/5)/Gv])
R=fit([U,V],[a_u[-1],(a_v[2]*Gu+a_v[-1]*Gv)/Gv])
a_r=row(n,[s.S.One,s.S.Half,s.Rational(1,3)+h,s.Rational(1,4)+3*h/2+B*g])
eq4=sm(mom(a_r,n,4)-s.Rational(1,5)-9*h/5-g*T4.subs(X,1))
delta=h-H
d=(h/2+g-a_r[1]*H)/delta
eq=sm(delta*(a_r[2]*Gu+a_r[3]*Gv-g*R.subs(X,1))+(h/2+g-a_r[1]*H)*g)
assert eq4==0
radical=sgn*s.sqrt(5)
ratio_expected=g**2*((2+radical)*L**2+12*L+36*(radical-2))/72
assert sm(eq.subs(h,H+L*g)-ratio_expected)==0
assert sm((U-1)*Gu+(V-1)*Gv)==0
assert sm(Gu+Gv+(2+radical)/180)==0
print("orientation",sgn,": undivided polar scalar, repeated marked square, true Lobatto moment")
# Literal family with a=nz free.  Work in the exact field K(a), not samples.
from sympy.polys.fields import field
from sympy.polys.rings import ring
from functools import cache
from itertools import product, combinations_with_replacement
from math import prod
F,a=field("a",K)
R0,Y=ring("Y",F)
kk=lambda x:F.ground_new(K.from_sympy(s.sympify(x)))
oo,ii=F.zero,F.one
rr,uu,vv=ii,kk(U),kk(V)
rad=kk(sgn*s.sqrt(5))
hu=kk(H); gu,gv=kk(Gu),kk(Gv)
lam=-6/(2+rad)
assert (2+rad)*lam**2+12*lam+36*(rad-2)==oo
hr=hu+lam*a
def ff(e):
    ee=s.Poly(s.expand(e),h,g,domain=K)
    return sum((F.ground_new(d)*hr**j*a**k for (j,k),d in ee.rep.terms()),oo)
aR=[ff(e)for e in a_r]
d=(hr/2+a-aR[1]*hu)/(hr-hu)
assert not d
tap=-(ii*5/12)*(gu+gv)/a
old=-tap*hr/hu
clean_self=ii/12-old-tap
assert not clean_self
A=[[oo],list(map(kk,a1)),list(map(kk,a_u)),list(map(kk,a_v)),aR+[d],
   [ii/12,old,ii*5/12,ii*5/12,tap,clean_self]]
cl=[oo,ii,uu,vv,ii,ii]
hs=[oo,hu,oo,oo,hr,oo]
gs=[oo,oo,gu,gv,a,oo]
def rd(a,f):return sum((x*y for x,y in zip(a,f)),oo)
def cp(n):return [x**n if n else ii for x in cl]
def mul(a,b):return [x*y for x,y in zip(a,b)]
for j,row0 in enumerate(A):
    y=cl[j]
    assert not (rd(row0,cp(0))-y) and not (rd(row0,cp(1))-y*y/2)
    assert not (rd(row0,cp(2))-y**3/3-hs[j])
    assert not (rd(row0,hs)-hs[j]/2-gs[j])
assert all(not (rd(A[-1],cp(j))-ii/(j+1))for j in range(6))
assert all(not rd(A[-1],f)for f in [hs,gs,mul(gs,cl)])
@cache
def parts(n,k=1):return [()]if n==0 else [(j,*p)for j in range(k,n+1)for p in parts(n-j,j)]
L=[[]];N=[];actions=[]
F6=[hs,gs,mul(gs,cl)]
F7=[*F6,mul(gs,cp(2))]
def ratio_rank(M):
    M=[r[:]for r in M]; l=0
    for j in range(len(M[0])):
        k=next((i for i in range(l,len(M))if M[i][j]),None)
        if k is None:continue
        M[l],M[k]=M[k],M[l]
        for i in range(l+1,len(M)):
            if M[i][j]:
                v=M[i][j]/M[l][j]
                M[i]=[x-v*y for x,y in zip(M[i],M[l])]
        l+=1
        if l==len(M):break
    return l
E6=[];E7=[]
for n in range(1,8):
    L.append([])
    for p in parts(n-1):
      for vv0 in product(*[combinations_with_replacement(L[k],p.count(k))for k in sorted(set(p))]):
        ch=[j for t in vv0 for j in t]
        gamma=n*prod(N[j]for j in ch)
        vv1=[prod((actions[j][k]for j in ch),start=ii)for k in range(len(cl))]
        errs=[a0-ii*n/gamma*b0 for a0,b0 in zip(vv1,cp(n-1))]
        assert not errs[0] and not errs[-1]
        if n<=6:
            cof=(errs[3]/gv-errs[2]/gu)/(vv-uu)
            q0=errs[2]/gu-cof*uu
            hh=errs[1]/hu
            assert all(not (z-hh*hh0-(q0+cof*x)*gg)for z,x,hh0,gg in zip(errs,cl,hs,gs))
            E6.append(errs)
        E7.append(errs)
        L[n].append(len(N)); N.append(gamma); actions.append([rd(a0,vv1)for a0 in A])
assert len(N)==85 and len(E6)==37
assert ratio_rank(E6)==3 and ratio_rank(E7)==4 and ratio_rank(F6)==3 and ratio_rank(F7)==4
assert ratio_rank(E6+F6)==3 and ratio_rank(E7+F7)==4
print("all true", len(E6), "F6 and",len(E7),"F7 profiles over the free nonzero repeat amplitude",flush=True)
M=Y*(Y-ii)*(Y*Y-Y+ii/5)
j=lambda p:R0.from_dict({(n[0]+1,):v/(n[0]+1)for n,v in p.items()})
assert not (j(M)-Y**2*(Y-ii)**2*(2*Y-ii)*(ii/10)) and not (j(j(M))-Y**3*(Y-ii)**3*(ii/30))
assert all(j(M).evaluate(Y,t)for t in [uu,vv])
print("actual sixth clean at 1 and exact primitive hull, including both live pseudo values",flush=True)
from sympy.polys.fields import field
T,Y0=field("t",K)
Z,Q=ring("Q",T)
o0,i0=T.zero,T.one
k0=lambda n:T.ground_new(K.from_sympy(s.sympify(n)))
const=lambda a:T.ground_new(a)
sign0=k0(sgn*s.sqrt(5))
hyp=-hu/lam
def ev0(e):
    def at(p):
       return sum((v*hyp**k[0]for k,v in p.items()),F.zero)
    q=at(e.numer)/at(e.denom)
    assert all(k==(0,)for k in q.numer) and all(k==(0,)for k in q.denom)
    return const(q.numer.get((0,),K.zero)/q.denom.get((0,),K.one))
ac=[[ev0(x)for x in ar0]for ar0 in A];xx=list(map(ev0,cl));hh=list(map(ev0,hs));gg=list(map(ev0,gs))
assert hh[4]==o0 and gg[4]
def row0(fs,ms):
    pats=[]
    for y in fs:
        p=Z.one
        for x in fs:
            if x!=y:p*= (Q-x)/(y-x)
        pats.append(sum((a*ms[k[0]]for k,a in p.items()),o0))
    return pats
def interp0(fs,vs):
    ret=Z.zero
    for y,w in zip(fs,vs):
        p=Z(w)
        for x in fs:
            if x!=y:p*= (Q-x)/(y-x)
        ret+=p
    return ret
def dot0(a,b):return sum((x*y for x,y in zip(a,b)),o0)
def JQ(p):return Z.from_dict({(j[0]+1,):s/(j[0]+1) for j,s in p.items()})
V0=lambda f,y:f.evaluate(Q,y) if y else f.get((0,),o0)
Js=lambda f,y: V0(JQ(f),y)
pairs=[2,3,4]
T3=k0(B)
T4q=interp0([xx[j]for j in pairs],[(dot0(ac[j],[x**4 for x in xx])-xx[j]**5/5)/gg[j]for j in pairs])
T5q=interp0([xx[j]for j in pairs],[(dot0(ac[j],[x**5 for x in xx])-xx[j]**6/6)/gg[j]for j in pairs])
R0q=interp0([xx[j]for j in pairs],[dot0(ac[j],gg)/gg[j]for j in pairs])
R1q=interp0([xx[j]for j in pairs],[dot0(ac[j],[g*x for g,x in zip(gg,xx)])/gg[j]for j in pairs])
M=Q*(Q-1)*(Q*Q-Q+i0/5)
TM=sum((z*co for z,co in [(T3,M.get((3,),o0)),(T4q,M.get((4,),o0))]),Z.zero)
T1M=sum((z*co for z,co in [(T3,M.get((2,),o0)),(T4q,M.get((3,),o0)),(T5q,M.get((4,),o0))]),Z.zero)
Delta=T1M-Q*TM
Gn=V0(JQ(JQ(M)),Y0)/V0(Delta,Y0)
AA=row0([o0,i0,xx[2],xx[3],Y0],[Y0,Y0**2/2,Y0**3/3,Y0**4/4+Gn*T3,Y0**5/5+Gn*V0(T4q,Y0)])
gate=AA[2]*(xx[2]-1)*gg[2]+AA[3]*(xx[3]-1)*gg[3]+AA[4]*(Y0-1)*Gn-Gn*V0(R1q-R0q,Y0)
assert not (Delta-12*(2-sign0)/25*(Q-1)*(Q-i0/2))
assert V0(Delta,o0) and V0(JQ(JQ(M)),i0/2)
expected=-25*(2+sign0)/288*Y0**3*(Y0-1)**3*(Y0-xx[2])*(Y0-xx[3])/(Y0-i0/2)**2
assert not (gate-expected)
print("exceptional zero-height specialization: guarded midpoint, origin guard, and exact marked collision factor")
