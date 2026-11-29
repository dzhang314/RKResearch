"""Independent dual flag and primal ledger test on the tied 331 tableau.

This finite check tests the proof's translation and ranks. It is not
a way of lifting zero from characteristic 331 to characteristic zero.
"""
import json
from pathlib import Path
from math import prod

file=Path(__file__).resolve().parent.parent/'dirk11-thirteen-f331-k3/tableau.json'
tab=json.loads(file.read_text()); p=tab['field']; assert p==331
A=tab['A']; w=tab['b']; c=tab['c']; n=len(w); assert n==13
z=(1-c[8])%p; assert z==209
X=[(1-u)*pow(z,-1,p)%p for u in c]
e=[int(i==1) for i in range(n)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
def mul(a,b):return [x*y%p for x,y in zip(a,b)]
def pw(a,k):return [pow(x,k,p) for x in a]
def act(v):return [dot(a,v) for a in A]
def scaled(s,v):return [s*x%p for x in v]
def sub(a,b):return [(u-v)%p for u,v in zip(a,b)]
one=[1]*n
assert act(one)==c
assert set(i for i,z in enumerate(w) if z)=={0,4,8,9,10,11,12}
Nu=[[A[j][i]*pow(z,-1,p)%p for j in range(n)] for i in range(n)]
# Recover a nonzero scalar multiple of g independently, from the N row.
g=sub([dot(row,mul(w,pw(X,2))) for row in Nu],scaled(pow(3,-1,p),mul(w,pw(X,3))))
ghost=[2,3,5,6,7]
assert all(g[i] for i in ghost) and g[1]==0
h=[0]*n
for i in ghost:
    h[i]=pow(g[i]*prod(X[i]-X[j] for j in ghost if j!=i),-1,p)
assert all(dot(g,pw(X,k))==0 for k in range(8))
assert dot(g,pw(X,8))==206 # first unrequired moment is nonzero
assert all((m+1)*dot(w,pw(c,m))%p==1 for m in range(11))
def rr(mat,cols):
    a=[list(row) for row in mat]; rows=[];j=0
    for i in range(cols):
        k=next((k for k in range(j,len(a)) if a[k][i]%p),None)
        if k is None: continue
        a[j],a[k]=a[k],a[j]
        a[j]=scaled(pow(a[j][i],-1,p),a[j])
        for q in range(len(a)):
            if q!=j:a[q]=sub(a[q],scaled(a[q][i],a[j]))
        rows.append(i);j+=1
    return a[:j],rows
def null(M):
    mat,pivs=rr(M,n)
    out=[]
    for q in range(n):
        if q in pivs:continue
        v=[0]*n;v[q]=1
        for j,k in enumerate(pivs):v[k]=(-mat[j][q])%p
        assert all(dot(row,v)==0 for row in M)
        out.append(v)
    return out
def dual(d):
    if d<3:return [[int(i==j) for i in range(n)] for j in range(n)]
    return ([[int(i==0) for i in range(n)]]
            +[mul(w,pw(X,k)) for k in range(11-d)]
            +[mul(g,pw(X,k)) for k in range(8-d)])
spaces={d:null(dual(d)) for d in range(11)}
def in_space(v,d):return not any(dot(v,row) for row in dual(d))
def primitive(m):return sub(scaled(m,act(pw(c,m-1))),pw(c,m))
expected=[0,0,0,1,2,3,5,7,9,10,11]
assert [len(spaces[d]) for d in range(11)]==expected
assert all(in_space(primitive(d),d) for d in range(1,11))
assert all(in_space(act(v),d) and in_space(mul(v,c),d)
           for d in range(1,11) for v in spaces[d-1])
assert all(in_space(mul(v,u),i+j) for i in range(1,11)
           for j in range(i,11-i) for v in spaces[i] for u in spaces[j])
assert all(in_space(v,4) for v in [e,h,act(e)]) and in_space(act(h),5)
assert all(v==0 or i==1 for i,v in enumerate(primitive(3)))
assert primitive(4)[3]*h[2]%p==primitive(4)[2]*h[3]%p
# Match every test in the smaller primal checker to the dual spaces.
gens=[]; membership=[0,0]; silence=0; terminal=0
def pad(m,entry):
    birth,_,v=entry
    return mul(v,pw(c,m-birth))
for m in range(3,11):
    earlier=list(gens)
    if m<10:
        gens.append((m,'E',primitive(m)))
        if 6<=m<=8:gens.append((m,'H',act(pad(m-1,gens[0]))))
        padded=[pad(m,entry) for entry in gens]
        assert len(rr(padded,n)[1])==len(spaces[m])==len(padded)
        for v in padded:
            assert in_space(v,m) and dot(w,v)==0
            silence+=1
        for g0 in earlier:
            assert in_space(act(pad(m-1,g0)),m)
            membership[0]+=1
        for i,g0 in enumerate(earlier):
            for g1 in earlier[i:]:
                if g0[0]+g1[0]==m:
                    assert in_space(mul(g0[2],g1[2]),m)
                    membership[1]+=1
    else:
        ends=[primitive(m)]+[pad(m,s) for s in earlier]+[act(pad(m-1,s)) for s in earlier]
        ends.extend(mul(u[2],v[2]) for i,u in enumerate(earlier)
                    for v in earlier[i:] if u[0]+v[0]==m)
        for v in ends: assert in_space(v,m) and dot(w,v)==0
        terminal=len(ends)
assert membership==[27,7] and silence==37 and terminal==26
print("Tied 331 reduction: g moments 0..7 vanish, degree 8 gives 206 in this scaling")
print("Dual dimensions through 10:",expected)
print("Dual primitives, padding, all actions and all products agree")
print("Primal counts: 27 actions, 7 products, 37 lower silence, 26 terminal")

# Unit for the shorter squared-diagonal argument; use the same old clocks.
par,first=289,322
old=[33,286,327]
s0=-prod(old)%p; s2=-sum(old)%p
H=12*(par**2*(s2-par)-(par+6)*s0)%p
ell=(pow(4,-1,p)-par**3*pow(H,-1,p))%p
mu=par*(par+6)*s0*pow(H,-1,p)%p
t0=(first-1)*pow(ell*first-mu,-1,p)%p
c2=((8*par+6)*ell-par)*pow(10*(2*par+3),-1,p)%p
l2=(ell-(1+t0)*c2)%p
uf=(1-ell*t0+l2)%p
assert (t0,ell,l2,uf)==(183,286,327,288)
print("Squared-diagonal transfer coefficient U_F mod 331:",uf)
