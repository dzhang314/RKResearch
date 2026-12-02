"""Literal strict 24->20 fold and independent original rooted census."""
from uz_move_physical import *
from functools import lru_cache
from hashlib import sha256
from fractions import Fraction as Q
from pathlib import Path
import os,json
from flint import arb

# Chronological late rows have three freely usable genuine innovations.
# The fourth target is the paid initial cubic for each original input.
Rrank=[[ev(f,y)-h for f,h in zip(Va,vals)]for y,vals in
       [(s,[z,dd[1],pp[1]]),(u,[z,dd[2],pp[2]]),(v,[z,D6,P6])]]
for ind,x in enumerate(roots[:3],5):
    y=x/p
    d0=(1-x)*B(y)/g[ind]
    c0=L(y)*B(y)/g[ind]
    p0=c0+4*a*sh*d0
    target=[sum(g[i]*(-ev(ip(f),y0)+dot(tap,[ev(f,ys[k])-F[k]for k in (1,2,3)]))*lag(i,y)
                for i,(y0,tap) in enumerate(zip(ys[:4],allTap[:4])))/g[ind]+ev(ip(f),y)
            for f,F in zip(Va,PhiV)]
    ts0,tu0,tv0=solve([list(row)for row in zip(*Rrank)],target)
    live=[s,u,v]; ss0=[ts0,tu0,tv0]
    rhs=[y**(k+1)/(k+1)-dot(ss0,[x**k for x in live])+(p0 if k==3 else z)for k in range(4)]+[z,4*a*d0]
    rr=solve(R6,rhs)
    row=[z]*len(cl)
    for j,c0 in zip(old,rr):row[j]=c0
    row[3],row[5],row[8]=ss0
    ck(sum(row,z),y)
    G.append(row);cl.append(y)

# True reverse Y=1 literal cubic-only row, followed by the zero row Y=0.
end=[z]*len(cl)
for l,k in zip(basis,(0,2,6,7)):
    v0=ev(ip(l),1/p)
    if k==2:end[2],end[4]=v0/2,v0/2
    else:end[k]=v0
G.extend([end,[z]*(len(cl)+1)])
cl.extend([1/p,z])
n=16
oldRaw=[[],[a],[],[a]]
R=[[*row,*([z]*(n-len(row)))]for row in oldRaw]
for rr in G[2:]:
    v0=[z]*n
    v0[0],v0[1]=rr[:2]
    for j,x in enumerate(rr[2:],4):v0[j]=x
    R.append(v0)
R=[[p*x for x in row]for row in R]
Lmb=[o,o,-o,-o,b[0]/2,b[1],b[0]/2,b[2],b[3],b[4],b[8],b[5],b[6],b[7],b[10],b[9]]
ym=[z,a*p,z,a*p,*[p*y for y in cl[2:]]]
assert len(ym)==len(R)==len(Lmb)==n
for i,row in enumerate(R):
    assert all(v.is_zero()for v in row[i:])
    ck(sum(row,z),ym[i])

# Paired normalized signed columns and two silent literal endpoint folds.
mate=[15,11]
for row in R[4:]:
    for i,k in enumerate(mate):
        x=row[k]/Lmb[k]
        row[i]+=x
        row[i+2]-=x
for i,row in enumerate(R):
    assert all(v.is_zero()for v in row[i:])
    for j,k in enumerate(mate):ck(row[k]/Lmb[k],row[j+2]/Lmb[j+2])
    ck(sum(row,z),ym[i])
    assert row[14].is_zero() and row[15].is_zero()

# Independent actual full reverse word sweep after the new causal rows
# and signed folds. C is left multiplication by Y. In normalized units
# the fifth-word primitive pays the explicitly dense quartic test.
Y=[phys[j]for j in (0,1,2,3,4,8,5,6,7)]
gg=[g[j]for j in (0,1,2,3,4,8,5,6,7)]
poolidx=[(4,6),(5,),(7,),(8,),(9,),(10,),(11,),(12,),(13,)]
pool=lambda vv:[sum(vv[i]for i in j)/len(j)for j in poolidx]
W={'':([o]*n,o)}
old4=(0,4,8,9)
for j in range(1,6):
    for lo in product('LY',repeat=j):
        U=''.join(lo)
        V,c0=W[U[1:]]
        new=([dot(row,V)for row in R],c0/j)if U[0]=='L'else([y*w for y,w in zip(ym,V)],c0)
        W[U]=new
        a0,A0=new
        for k,l in ((0,2),(1,3)):ck(a0[k],a0[l])
        if j<=3:
            for x,y in zip(pool(a0),Y):ck(x,A0*y**j)
        if j in (4,5):
            E0=[v-A0*x**j for v,x in zip(pool(a0),Y)]
            maxdeg=2 if j==4 else 3
            values=[v*g0 for v,g0 in zip(E0,gg)]
            Pq=nd(Y[:maxdeg+1])
            py=[z]*(maxdeg+1)
            for ii,yy in enumerate(Y[:maxdeg+1]):
                Lq=nd(x for ij,x in enumerate(Y[:maxdeg+1])if ii!=ij)
                for k,t0 in enumerate(Lq):py[k]+=values[ii]*t0/ev(Lq,yy)
            for kk,(y,w) in enumerate(zip(Y,values)):
                if 0 not in ev(py,y)-w:print("bad reverse",U,kk,ev(py,y)-w,"raw",w,"goal",ev(py,y),flush=True)
                ck(ev(py,y),w)
print("full original reverse word replay: lower values through 3; true degree-4 RP2 and degree-5 RP3")

base=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
s=base/"erk11-fourteen-joint-positive-shifts"/"opening.json"
assert sha256(s.read_bytes()).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
J0=json.loads(s.read_text())
def jval(q):
    return sum(Q(x)*Q(3)**i for i,x in enumerate(q[0]))/sum(Q(x)*Q(3)**i for i,x in enumerate(q[1]))
F0=[[jval(j)/3 for j in row]for row in J0['A']]
DF0=[[jval(v)*Q(3)**k for v in row]for k,row in enumerate(J0['Pi'])]
assert all(jval(j)for j in J0['pivots'])
assert [sum(v[j]/Q(j+1)for j in range(5))for v in zip(*DF0)]==F0[-1]+[Q(0)]
assert [v[0]for v in zip(*DF0)]==[Q(1)]+[Q(0)]*7
assert list(map(sum,zip(*DF0)))==[Q(0)]*7+[Q(1)]

@lru_cache(None)
def attach(t):
    A={tuple(sorted(t+((),)))}
    for i,a in enumerate(t):A.update(tuple(sorted(t[:i]+(v,)+t[i+1:]))for v in attach(a))
    return frozenset(A)
@lru_cache(None)
def size(t):return 1+sum(size(c)for c in t)
@lru_cache(None)
def fac(t):return size(t)*prod(fac(c)for c in t)
def name(t):return '['+''.join(map(name,t))+']'
@lru_cache(None)
def phiF(t):
    return [prod(x)for x in zip(*(flowF(u)for u in t))]if t else [Q(1)]*8
@lru_cache(None)
def flowF(t):return [dot(r,phiF(t))for r in F0]
def rho(t):
    d=size(t)
    v=[-dot(r,phiF(t))for r in DF0]+[Q(0)]*max(d-5,0)
    v[d-1]+=Q(d,fac(t))
    return v
T=[()]
for j in range(1,8):
    for t in T:
        if j<=5:assert not any(rho(t))
        if j>=6 and all(size(c)<=5 for c in t):
            c=rho(t);assert c[0]==sum(c)==0
        if j==6:
            assert sum(rho((t,)))==sum(v/(i+1)for i,v in enumerate(rho(t)))
    T=sorted({v for t in T for v in attach(t)})
print("exact true forward dense C≤5, size-6 and prime-7 contacts, literal unary parent integral")

F=[list(map(QA,row))for row in F0];DF=[list(map(QA,row))for row in DF0]
XX=[1-y for y in ym];raw=list(F);bw=[z]*8
for i in range(n-1,-1,-1):
    js=list(range(n-1,i,-1))
    tail=[Lmb[j]*R[j][i]/Lmb[i]for j in js]
    head=[ev(ip(f),XX[i])-dot(tail,[ev(f,XX[j])for j in js])for f in zip(*DF)]
    raw.append(head+tail);bw.append(Lmb[i])
loc=lambda i:8+n-1-i
ali={loc(i+2):loc(j)for i,j in enumerate(mate)}
ali.update({loc(14):0,loc(15):7})
A=[];wt=[];ix={}
ext=lambda r,n:r+[z]*(n-len(r))
for i,row in enumerate(raw):
    assert len(row)==i
    rr=[z]*len(A)
    for j,x in enumerate(row):rr[ix[j]]+=x
    if i in ali:
        ix[i]=ix[ali[i]]
        for x,y in zip(rr,ext(A[ix[i]],len(rr))):ck(x,y)
        wt[ix[i]]+=bw[i]
    else:
        assert all(any(0 not in x-y for x,y in zip(rr,ext(r,len(rr))))for r in A)
        ix[i]=len(A);A.append(rr);wt.append(bw[i])
assert list(map(len,A))==list(range(20))
assert 0 not in A[ix[loc(4)]][ix[loc(6)]]
for i,k in enumerate((11,15)):
    assert ix[loc(i+2)]==ix[loc(mate[i])]
print("both old normalized folds and both literal endpoint rows give 20 separate strict primal rows")
@lru_cache(None)
def phi(t):
    return [prod(x)for x in zip(*(flow(u)for u in t))]if t else [o]*20
@lru_cache(None)
def flow(t):return [dot(r,phi(t))for r in A]
def literal_graft():
    T=[()];N=0;size12=[]
    for j in range(1,13):
        for t in T:
            e=dot(wt,phi(t))*fac(t)-o
            if j<=11:ck(e,z)
            elif 0 not in e:size12.append((t,e))
        if j<=11:
            N+=len(T)
            T=sorted({v for t in T for v in attach(t)})
    assert N==3047 and len(T)==4766 and size12
    first,err=size12[0]
    print("independent original leaf-graft: 3047 audited through order 11; nonzero size-12 enclosures",len(size12))
    print("first certified failed size-12 shape",name(first),"defect",err.str(15,radius=False))

if __name__=="__main__":literal_graft()
