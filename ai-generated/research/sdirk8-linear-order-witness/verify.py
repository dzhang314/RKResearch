#!/usr/bin/env python3
"""Exact real ten-stage strict SDIRK tableau of affine word order eight.

Requires SymPy and python-flint. Assertion checks are essential: do not use -O.
All order checks use exact arithmetic over the rational degree-28 quotient.
The selected real specialization is certified by rational isolation and signs.
"""
import sympy as s,time
X,a,z=s.symbols('X a z')
rat=s.Rational
# u=3: normalized common-diagonal arithmetic head and mirror.
H=18-15*X+2*X**2
J=lambda p:s.integrate(p,(X,0,X))
F=J(H)-H
G=(X-a)*H
I=lambda p:s.expand(sum(c*z**j[0]/(j[0]+1) for j,c in s.Poly(p,X).terms()))
ip=lambda f,g:I(f*g.subs(X,z-X))
L=lambda f,g:ip(J(f)-f,g)
L00,L01,L11=L(F,F),L(F,G),L(G,G)
D00,D01,D11=ip(F,F),ip(F,G),ip(G,G)
A00,A01,A11=ip((X-z/2)*F,F),ip((X-z/2)*G,F),ip((X-z/2)*G,G)
assert A00==A11==0 and ip((X-z/2)*F,G)==-A01
q=s.expand(L00*L11-L01*L01)
r=s.expand(L01*L01*D00-2*L01*L00*D01+L00*L00*D11)
def prim(p,vars):
    return s.Poly(p,*vars,domain=s.QQ).clear_denoms()[1].primitive()[1]
def strip(p,ss):
    P=s.Poly(p,z,*ss,domain=s.QQ)
    k=min(i[0] for i,v in P.terms())
    return k,prim(P.as_expr()/z**k,(*ss,z))
vq,Q=strip(q,(a,))
vr,R=strip(r,(a,))
assert (vq,vr,Q.degree(a),Q.degree(z),R.degree(a),R.degree(z))==(2,2,2,10,2,16)
res=s.Poly(s.resultant(Q.as_expr(),R.as_expr(),a),z,domain=s.QQ).primitive()[1]
fac=res.factor_list()[1]
assert sorted((f.degree(),e) for f,e in fac)==[(1,6),(7,2),(28,1)]
assert next(f for f,e in fac if f.degree()==28).LC()==13

from flint import fmpq as Rq, fmpq_poly as Pq
ONE=Pq([1]); ZERO=Pq([])
W=next(f for f,e in fac if f.degree()==28).monic()
assert res.degree()==48
assert len(fac)==3
checkprim=prim(z**6 * (5040*L00)**2 * W.as_expr(),(z,))
assert res==checkprim or res==-checkprim
def cv(x):
    x=rat(x);return Rq(int(x.p),int(x.q))
def cvp(G):
    return Pq([]) if G.is_zero else Pq([cv(G.nth(i)) for i in range(G.degree()+1)])
w=cvp(W)
def zp(x):return cvp(s.Poly(x,z,domain=s.QQ))%w
def mul(x,y):return (x*y)%w
def inv(x,name):
    d,h,j=x.xgcd(w)
    assert d==ONE, (name,d.degree())
    assert mul(x,h)==ONE
    return h
sub=s.Poly(Q.as_expr(),a,domain=s.QQ.poly_ring(z)).subresultants(s.Poly(R.as_expr(),a,domain=s.QQ.poly_ring(z)))
u=next(f for f in sub if f.degree()==1)
AA=mul(zp(-u.nth(0)),inv(zp(u.nth(1)),'subresultant a coefficient'))
def ev(x):
    r=ZERO
    for c in s.Poly(x,a).all_coeffs():
        r=mul(r,AA)+zp(c)
    return r
assert ev(q)==ev(r)==ZERO
print('exact q and r vanish in degree-28 quotient')
T=ev(L00);B=ev(L01)
inv(T,'L00')
v=[-B,T]
D=[[ev(D00),ev(D01)],[ev(D01),ev(D11)]]
Sv=[mul(ev(A01),T),mul(ev(A01),B)]
Dv=[sum((mul(a,b) for a,b in zip(row,v)),ZERO) for row in D]
mu=mul(-Sv[0],inv(Dv[0],'Dv first coordinate'))
assert all(a+mul(mu,b)==ZERO for a,b in zip(Sv,Dv))
assert sum((mul(a,b) for a,b in zip(v,Dv)),ZERO)==ZERO
assert ev(A01)
inv(mu,'central distinctness')
Z=zp(z); MM=Z/2+mu
nodes=list(map(Pq,([1],[4],[7])))+[AA,MM,Z-MM,Z-AA,Z-7,Z-4,Z-1]
for i,c in enumerate(nodes):
    for j,d in enumerate(nodes[:i]):
        inv(c-d,'clock-'+str(i+1)+'-'+str(j+1))
assert inv(Rq(17,6)*AA-9,'ell_F at a')

from functools import reduce
zpow=[ONE]
for _ in range(9):zpow.append(mul(zpow[-1],Z))
def trim(pol):
    while pol and not pol[-1]:pol.pop()
    return pol
def add(f,g):
    h=[ZERO]*max(len(f),len(g))
    for i,c in enumerate(f):h[i]+=c
    for i,c in enumerate(g):h[i]+=c
    return trim(h)
def scal(f,c):return trim([mul(a,c) for a in f])
def subp(f,g):return add(f,[-q for q in g])
def pmul(f,g):
    if not f or not g:return []
    h=[ZERO]*(len(f)+len(g)-1)
    for i,c in enumerate(f):
        for j,d in enumerate(g):h[i+j]+=mul(c,d)
    return trim(h)
def prod_l(f):
    return reduce(pmul,f,[ONE])
def read(f,v):
    out=ZERO
    for c in f[::-1]:out=mul(v,out)+c
    return out
def roots(xs):
    return prod_l([[-x,ONE] for x in xs])
def intz(f):
    return sum((mul(v,zpow[i])/(i+1) for i,v in enumerate(f)),ZERO)
Ts=[x-Z/2 for x in nodes]
pols=[roots(nodes[:i]+nodes[i+1:]) for i in range(10)]
Wts=[intz(p) for p in pols]
Diff=[read(p,x) for p,x in zip(pols,nodes)]
Diffi=[inv(D,'nodal derivative '+str(j+1)) for j,D in enumerate(Diff)]
Lts=[[x,y] for x,y in zip(Wts,Ts)]
for i in range(10):
    assert all(h==-j for h,j in zip(Lts[i],Lts[9-i]))
    assert Diff[i]==-Diff[9-i]
    inv(Ts[i],'centered slope '+str(i+1))
h0=[ONE,-2*ONE,Rq(11,5)*ONE]
g4=mul(-ev(F.subs(X,a)),inv(Rq(17,6)*AA-9,'ell(a)'))
inv(g4-ev(H.subs(X,a))/5,'literal fourth rank')
g0=h0+[g4]
L4=[roots(nodes[:i]+nodes[i+1:4]) for i in range(4)]
Lag4=[[mul(c,inv(read(f,x),'head4 Lagrange '+str(i+1))) for c in f] for i,(f,x) in enumerate(zip(L4,nodes))]
# At x_i, U_i(λ)=p_λ(x_i), linear in λ.
Ui=[[sum((mul(mul(g0[k],read(Lag4[k],x)),Lts[k][j]) for k in range(4)),ZERO)
    for j in range(2)] for x in nodes]
for i in range(4):
    assert Ui[i]==scal(Lts[i],g0[i])
Pr=[prod_l(Lts[:i]+Lts[i+1:5]) for i in range(5)]
Ng=[]
for j in (0,2):
    N=[]
    for i in range(5):
        v=Diffi[i] if j==0 else mul(Diffi[i],mul(Ts[i],Ts[i]))
        N=add(N,scal(pmul(pmul(Ui[i],Ui[9-i]),Pr[i]),v))
    assert N
    Ng.append(N)
print('exact degrees of mixed cleared numerators', [len(f)-1 for f in Ng],flush=True)
def euclid(a,b):
    a,b=a[:],b[:]
    trace=[]
    while b:
        iq=inv(b[-1],'lambda remainder leading coefficient')
        qa=[ZERO]*max(0,len(a)-len(b)+1)
        while a and len(a)>=len(b):
            i=len(a)-len(b)
            c=mul(a[-1],iq);qa[i]=c
            for j,u in enumerate(b):
                a[i+j]-=mul(c,u)
            trim(a)
        trace.append(len(a)-1)
        a,b=b,a
    if len(a):a=scal(a,inv(a[-1],'final gcd normalization'))
    return a,trace

# Head interpolation cancels exactly four physical denominator factors.
PHead=prod_l(Lts[:4])
Sh=[]
for j,cleared in zip((0,2),Ng):
    tmp=[]
    for i in range(4):
        coef=mul(g0[i],Diffi[i])
        if j==2:coef=mul(coef,mul(Ts[i],Ts[i]))
        tmp=add(tmp,scal(Ui[9-i],coef))
    coef=Diffi[4]
    if j==2:coef=mul(coef,mul(Ts[4],Ts[4]))
    keep=add(pmul(Lts[4],tmp),scal(pmul(Ui[4],Ui[5]),coef))
    assert pmul(PHead,keep)==cleared
    Sh.append(keep)
assert [len(f)-1 for f in Sh]==[2,1]
Gcd,seq=euclid(*Sh)
assert seq==[-1] and len(Gcd)==2
lstar=-Gcd[0]
assert read(Sh[0],lstar)==read(Sh[1],lstar)==ZERO
for i in range(5):
    inv(read(Lts[i],lstar),'active weight guard '+str(i+1))
for i in range(5,10):
    assert read(Lts[i],lstar)==-read(Lts[9-i],lstar)
print('exact admissible mixed common gcd degrees [2,1] -> 1; all ten weights nonzero',flush=True)

# Full stage inputs and action data, at the only admissible mixed-moment λ.
Xv=nodes
lv=[read(p,lstar) for p in Lts]
lvi=[inv(u,'live weight '+str(i+1)) for i,u in enumerate(lv)]
b=[mul(u,v) for u,v in zip(lv,Diffi)]
bi=[mul(di,li) for di,li in zip(Diff,lvi)]
g=[mul(read(p,lstar),v) for p,v in zip(Ui,lvi)]
al=[(3-x)/2 for x in Xv]  # α=1+(x−1)/(−2).
x2=[mul(x,x) for x in Xv]
Tin=list(zip([ONE]*10,Xv,x2,g))
Rhs=[(x-ONE,(sq+h)/2-x,(mul(x,sq)+mul(x+a,h))/3-sq,mul(a-ONE,h)) for x,sq,a,h in zip(Xv,x2,al,g)]
hc=[Pq([18]),Pq([-15]),Pq([2])]
qh=[q/5 for q in hc]
dr=g[3]-read(qh,Xv[3])
inv(dr*54,'first four T rank')
print('guarded top-four determinant 54*(g4-H(a)/5) is a unit',flush=True)
# Solve rows 1–5: two given arithmetic taps, then a three-site cardinal solve,
# with a fourth selector g-H(C)/5 at row 5.
Npre=[[ZERO]*10 for i in range(10)]
Npre[1][0]=Pq([3]); Npre[2][0]=Pq([Rq(9,5)]); Npre[2][1]=Pq([Rq(21,5)])
L3=[roots(Xv[:i]+Xv[i+1:3]) for i in range(3)]
Lag3=[[mul(c,inv(read(p,x),'first3 selector '+str(i+1))) for c in p] for i,(p,x) in enumerate(zip(L3,Xv))]
for i in (3,4):
    if i==4:
        Npre[i][3]=mul(Rhs[i][3]-sum((mul(a,b) for a,b in zip(qh,Rhs[i])),ZERO),inv(dr,'fourth selector'))
    for j,p in enumerate(Lag3):
        Npre[i][j]=sum((mul(c,Rhs[i][k]-mul(Npre[i][3],Tin[3][k])) for k,c in enumerate(p)),ZERO)
for i in range(5):
    for k in range(4):
        got=sum((mul(Npre[i][j],Tin[j][k]) for j in range(i)), ZERO)
        assert got==Rhs[i][k],('prefix inconsistency',i+1,k+1,got-Rhs[i][k])
print('all 20 prefix action equations through row 5, exact',flush=True)
# Fourth-clear lifts computed from the prescribed stage inputs only.
Fcoef=[zp(s.Poly(F,X).nth(j)) for j in range(4)]
hLift=[read(hc,x)-5*y for x,y in zip(Xv,g)]
assert hLift[:3]==[ZERO]*3
Fv=[read(Fcoef,x)+mul(x*Rq(17,6)-9,y) for x,y in zip(Xv,g)]
Gv=[mul(x-AA,h) for x,h in zip(Xv,hLift)]
assert Fv[:4]==Gv[:4]==[ZERO]*4
assert Fv[4]==sum((mul(n,h) for n,h in zip(Npre[4],hLift)),ZERO)
Lmat=[[T,B],[B,ev(L11)]]
fv=[Gv[4],-Fv[4]]
if fv==[ZERO,ZERO]:
    assert Lmat==[[ZERO,ZERO],[ZERO,ZERO]],('zero slope, nonzero L',Lmat)
    print('zero slope and full L=0',flush=True)
else:
    Rclear=[sum((mul(a,b) for a,b in zip(row,fv)),ZERO) for row in Lmat]
    assert Rclear==[ZERO,ZERO],('nonzero fifth-clear L pairing',Rclear)
    good=0 if Fv[4] else 1
    inv([Fv[4],Gv[4]][good],'complementary fifth-coordinate slope')
    print('exact nonzero fifth direction, L (Ghat5,-Fhat5)=0',flush=True)

# Finish the balanced tableau. The only undetermined block of S*N is its
# first-five symmetric block, with one remaining diagonal after basis change.
def tr(X):return [list(c) for c in zip(*X)]
def mm(X,Y):return [[sum((mul(a,b) for a,b in zip(r,c)),ZERO) for c in tr(Y)] for r in X]
def mv(X,v):return [sum((mul(a,b) for a,b in zip(row,v)),ZERO) for row in X]
def ms(X,Y):return [[a-b for a,b in zip(r,c)] for r,c in zip(X,Y)]
def eye(n):return [[ONE if i==j else ZERO for j in range(n)] for i in range(n)]
def matinv(M):
    n=len(M)
    R=[list(a)+b for a,b in zip(M,eye(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if R[i][j])
        R[j],R[i]=R[i],R[j]
        h=inv(R[j][j],'matrix pivot '+str(j+1))
        R[j]=[mul(h,a) for a in R[j]]
        for i in range(n):
            if i!=j:
                c=R[i][j]
                if c:R[i]=[x-mul(c,y) for x,y in zip(R[i],R[j])]
    assert [r[:n] for r in R]==eye(n)
    X=[r[n:] for r in R]
    assert mm(M,X)==mm(X,M)==eye(n)
    return X
R=tr([[mul(b[4-k],Npre[4-k][j]) for j in range(5)] for k in range(5)])
Y=[[mul(b[9-i],q) for q in Rhs[9-i]] for i in range(10)]
assert mm(tr(R),Tin[:5])==Y[5:]
Zc=ms(Y[:5],mm(R,Tin[5:]))
U=[list(Tin[i])+[ONE if i==4 else ZERO] for i in range(5)]
Ui=matinv(U)
Tgt=mm(tr(U),Zc)
assert [r[:4] for r in Tgt[:4]]==tr([r[:4] for r in Tgt[:4]])
Q=[[Tgt[i][j] if j<4 else Tgt[4][i] if i<4 else ZERO for j in range(5)] for i in range(5)]
M=mm(tr(Ui),mm(Q,Ui))
assert M==tr(M) and mm(M,Tin[:5])==Zc
SN=[M[i]+R[i] for i in range(5)]+[r+[ZERO]*5 for r in tr(R)]
assert SN==tr(SN)
N0=[[mul(bi[i],SN[9-i][j]) for j in range(10)] for i in range(10)]
assert all(N0[i][j]==ZERO for i in range(10) for j in range(i,10))
assert N0[:5]==Npre[:5]
assert mm(N0,Tin)==[list(row) for row in Rhs]
B0=[[N0[i][j]+(ONE if i==j else ZERO) for j in range(10)] for i in range(10)]
wv=Ui[-1]+[ZERO]*5
assert wv[4]==ONE and mv(tr(Tin),wv)==[ZERO]*4
def rev_pair(g,h):
    return sum((mul(mul(b[i],g[9-i]),h[i]) for i in range(10)),ZERO)
if fv==[ZERO,ZERO]:
    xi=ZERO
else:
    V=(Fv,Gv)[good]; f=(F,G)[good]
    d=mul(V[4],V[4])
    xi=mul(ev(ip(J(f),f))-rev_pair(V,mv(B0,V)),inv(d,'final scalar tap slope'))
Bfinal=[[B0[i][j]+mul(xi,mul(bi[i],mul(wv[9-i],wv[j]))) for j in range(10)] for i in range(10)]
assert all(Bfinal[i][j]==(ONE if i==j else ZERO) for i in range(10) for j in range(i,10))
assert all(mul(b[i],Bfinal[i][j])==mul(b[j],Bfinal[9-j][9-i]) for i in range(10) for j in range(10))
assert mm(Bfinal,Tin)==[[r+c for r,c in zip(row,data)] for row,data in zip(Rhs,Tin)]
assert mv(Bfinal,[ONE]*10)==Xv
print('exact balanced 10x10 completion with physical normalized diagonal 1 and correct row sums',flush=True)
def Bapply(v):
    return [sum((mul(a,b) for a,b in zip(Bfinal[i][:i+1],v[:i+1])),ZERO) for i in range(10)]
def weight(v):
    return sum((mul(a,c) for a,c in zip(b,v)),ZERO)
seen=[0]
def check_words(v,m,coef):
    assert weight(v)==zpow[m]*coef/(m+1),('word failure',m,seen[0])
    seen[0]+=1
    if m==7:return
    check_words([mul(a,c) for a,c in zip(Xv,v)],m+1,coef)
    check_words(Bapply(v),m+1,coef/(m+1))
check_words([ONE]*10,0,Rq(1))
assert seen[0]==255
print('all 255 exact binary word evaluations through order eight',flush=True)
# Independently check the eight unordered rooted trees through ordinary order 4.
# A tuple lists the children attached at the root.
leaf=()
chain2=(leaf,)
chain3=(chain2,)
bush3=(leaf,leaf)
small_trees=[leaf,chain2,chain3,bush3,(chain3,),(bush3,),(leaf,chain2),(leaf,leaf,leaf)]
def tree_order(t):
    return 1+sum(map(tree_order,t))
def tree_factorial(t):
    from math import prod
    return tree_order(t)*prod(map(tree_factorial,t))
def phi(t):
    v=[ONE]*10
    for s in t:
        v=[mul(a,b) for a,b in zip(v,Bapply(phi(s)))]
    return v
assert [tree_order(t) for t in small_trees]==[1,2,3,3,4,4,4,4]
for tree in small_trees:
    assert weight(phi(tree))==zpow[tree_order(tree)-1]/tree_factorial(tree)
print('all 8 ordinary rooted trees through order four, separately checked',flush=True)
BX=Bapply(Xv)
fork=weight([mul(p,p) for p in BX])-zpow[4]/20
assert tree_factorial((chain2,chain2))==20
assert fork==weight(phi((chain2,chain2)))-zpow[4]/20
inv(fork,'order-five quadratic fork')
A_diag=inv(Z,'actual normalization')
actual_fork=mul(fork,mul(mul(A_diag,A_diag),mul(A_diag,A_diag)))
tall=[ONE]*10
for i in range(8):tall=Bapply(tall)
inv(weight(tall)-zpow[8]/362880,'order-nine tall residual')
print('nonzero unit fork at order five, nonzero unit tall residual at order nine',flush=True)
lo,hi=rat(30785,1000),rat(30786,1000)
assert w(cv(lo))>0 and w(cv(hi))<0 and W.count_roots(lo,hi)==1
l,h=map(cv,W.refine_root(lo,hi,eps=rat(1,10**60)))
assert w(l)*w(h)<0
def interval(P):
    l0,h0=Rq(0),Rq(0)
    for c in list(P)[::-1]:
        vs=[l0*l,l0*h,h0*l,h0*h]
        l0,h0=min(vs)+c,max(vs)+c
    return l0,h0
assert all(interval(y-x)[0]>0 for x,y in zip([ZERO]+Xv,Xv+[Z]))
assert interval(A_diag)[0]>0
assert interval(actual_fork)[0]*interval(actual_fork)[1]>0
print('selector z in (30785,30786)/1000 unique, signs +,-; positive diagonal and ordered clocks in (0,1)',flush=True)
assert Rq(8027,1000)<interval(AA)[0]<=interval(AA)[1]<Rq(8028,1000)
assert Rq(10387,1000)<interval(MM)[0]<=interval(MM)[1]<Rq(10388,1000)
assert -5896904<interval(lstar)[0]<=interval(lstar)[1]<-5896903
assert Rq(-4788604330,10**15)<interval(actual_fork)[0]<=interval(actual_fork)[1]<Rq(-4788604329,10**15)
print('actual order-five fork residual in (-4788604330,-4788604329)/10^15',flush=True)
