"""Guard and literal interval replay for the certified F10/R4/S8 order-eleven branch."""
from scalar import certify,qr
from flint import arb,arb_mat
from functools import lru_cache
from math import prod

O=arb(1); Z=arb(0)
GRID=(4,5,1,0,2,3)
MROWS=(16,15,0,3,12,1,13,4,10,2,5,8,11,7)
FREE=1
PAIRS=[(i,j)for i in range(6)for j in range(i)]
def sum0(v):return sum(v,Z)
def dot(x,y):return sum0(a*b for a,b in zip(x,y))
def at(p,x):
    v=Z
    for a in reversed(p):v=v*x+a
    return v
def prim(p):return [Z]+[a/(i+1)for i,a in enumerate(p)]
def ek(i,n):return [arb(j==i)for j in range(n)]
def zeros(n):return [Z]*n
def mat(A,v):return [dot(row,v)for row in A]
def acol(A):return list(map(list,zip(*A)))
def ainv(A,B):
    n=len(A)
    # solve enclosed linear family; exact uniqueness follows from a strict determinant.
    M=arb_mat(A)
    d=M.det()
    assert not d.contains(0)
    C=M.solve(arb_mat(B))
    return [[C[i,j]for j in range(len(B[0]))]for i in range(n)]
def polynodes(nodes):
    p=[O]
    for x in nodes:p=[a-x*b for a,b in zip([Z]+p,p+[Z],strict=True)]
    return p
def cardinal(xs):
    out=[]
    for i,x in enumerate(xs):
        f=polynodes(y for j,y in enumerate(xs)if j!=i)
        v=at(f,x)
        assert not v.contains(0)
        out.append(sum0(prim(f))/v)
    return out

def scalar_rows(box):
    c0,eps,u,*asc=box
    y=[asc[i]for i in GRID];x=[1-z for z in y]
    mu=cardinal([Z]+asc+[O]);w=[mu[i+1]for i in GRID]
    assert all(m>0 for m in mu)
    a=1-u
    hj=[ww*z*(z-1)*(2*z-1)*(z*(1-z)-a*(1-a))for z,ww in zip(x,w)]
    U=[[ww*z*(z-1)*(z-a)*z**m for z,ww in zip(x,w)]for m in range(4)]
    M=[];rhs=[]
    for h,ns in [(g,range(1,5))for g in U]+[(hj,(5,))]:
        for n in ns:
            M.append([h[i]*y[j]**n for i,j in PAIRS])
            rhs.append(dot(h,[z**(n+1)/(n+1)for z in y]))
    use=[j for j in range(15)if j!=FREE]
    F=ainv([[M[i][j]for j in use]for i in MROWS],
           [[rhs[i],-M[i][FREE]]for i in MROWS])
    F.insert(FREE,[Z,O])
    def Gamma(q):
        G=[zeros(6)for _ in range(6)]
        for (i,j),(c,d) in zip(PAIRS,F,strict=True):G[i][j]=c+q*d
        return G
    G0,G1=Gamma(0),Gamma(1)
    Ch=mat(acol(G0),hj)
    def ll(G):
        return [dot(Ch,[v-z**(i+1)/(i+1)for v,z in zip(mat(G,[z**i for z in y]),y)])
                for i in (1,2,3)]
    t0,t1=ll(G0),ll(G1)
    clocks=y[:3]
    T=[[d**i for d in clocks]for i in (1,2,3)]
    E=ainv(T,[[v,z-v]for v,z in zip(t0,t1)])
    def weighted(q):return [v+w*q for v,w in E]
    al,be,de=clocks
    def gate(q):
        U,V,W=weighted(q)
        a,b,d=al,be,de
        return (U**2*a**5-U**2*a**4*d+U*V*a**3*b**2+2*U*V*a**3*b*d+U*V*a**2*b**3
            -6*U*V*a**2*b**2*d+2*U*V*a*b**3*d+3*U*W*a**3*d**2-5*U*W*a**2*d**3
            +2*U*W*a*d**4+V**2*b**5-V**2*b**4*d+3*V*W*b**3*d**2-5*V*W*b**2*d**3+2*V*W*b*d**4)
    q0,qp,qm=gate(0),gate(1),gate(-1)
    q1=(qp-qm)/2;q2=(qp+qm)/2-q0
    ds=q1*q1-4*q0*q2
    assert not q2.contains(0) and ds>0
    roots=[(-q1+s*ds.sqrt())/(2*q2)for s in (1,-1)]
    zz=[t for t in roots if qr('0.654') < t < qr('0.656')]
    assert len(zz)==1
    q=zz[0];wm=weighted(q)
    assert all(not x.contains(0)for x in wm)
    G=Gamma(q)
    # These interval outputs are sanity checks only. The three exact scalar
    # equations and rank-fourteen live minor give the mathematical equality.
    for row,z in zip(M,rhs,strict=True):
        d=dot(row,[G[i][j]for i,j in PAIRS])-z
        assert d.contains(0)
    print('Actual rank-fourteen chronology; raw free tap in (0.654,0.656); all old weighted masses live.')
    return a,y,w,[mu[0],mu[-1]],G,clocks,wm

def old_R(c,b):
    a,z,d=c;A,B,C=b
    h=-a*a/2
    e3=-A*h*(d-a)/(B*(d-z));e4=A*h*(z-a)/(C*(d-z))
    t=(e3+z*z/2)/a
    r1=d*d/2+e4
    r2=(dot(b,[a**3,z**3,d**3])/3-B*t*a*a)/C
    q=(r2-a*r1)/(z*(z-a))
    p=(r1-q*z)/a
    R=[[],[a],[z-t,t],[d-p-q,p,q]]
    cs=[Z]+c
    e=[x-y*y/2 for x,y in zip(mat(R,cs),cs)]
    M=[[t**i for i in range(3)]+[z]for t,z in zip(cs,e)]
    DR=ainv(M,[ek(j,4)for j in range(4)])[:3]
    u=mat(R,e)
    data=[mat(DR,row)[1:]for row in ([a*b for a,b in zip(cs,e)],
                                     u,[a*a*b for a,b in zip(cs,e)],[a*b for a,b in zip(cs,u)])]
    assert any(not (x[0]*y[1]-x[1]*y[0]).contains(0)for i,x in enumerate(data)for y in data[i+1:])
    print('True old quadratic decoder plus actual rank-two low-degree clock debt, with both cubic and quartic leading powers.')
    return R,DR

def front(a):
    A=[[arb(qr(t))for t in r.split()]for r in ('','1/3','0 2/3','1/12 1/3 -1/12',
        '7/4 -9 9/4 6','-3/64 9/8 -9/64 -27/64 -1/64','-65/4 81 9/4 -33 -1 -32')]
    w=[arb(qr(t))for t in '11/120 0 27/40 27/40 1/12 -8/15 1/120'.split()]
    v=mat(A,[O]*7);A.append(w)
    data=[ek(0,8),ek(7,8),w+[Z],[x*y for x,y in zip(w,v)]+[Z]]
    M=lambda n:[ek(0,n),[O]*n,[O/(j+1)for j in range(n)],[O/(j+2)for j in range(n)]]
    D3=ainv(M(4),data)
    A.append([at(prim(h),O/2)for h in acol(D3)])
    D4=ainv(M(5)+[[(O/2)**j for j in range(5)]],[s+[Z]for s in data]+[ek(8,9)])
    A.append([at(prim(h),a)for h in acol(D4)])
    old=[list(map(arb,x))for x in ([0,1,-3,2,0,0],[0,1,-7,18,-20,8])]
    m=[[at(h,a)for h in old],[at(prim(h),a)for h in old]]
    coeff=[z[0]for z in ainv(m,[[O],[Z]])]
    J=[dot(z,coeff)for z in acol(old)]
    edge=[-at(h,a)for h in acol(D4)]+[O]
    DF=[[x+j*d for x,d in zip(row+[Z],edge)]for row,j in zip(D4+[zeros(9)],J)]
    return A,DF

def build(a,y,w,end,G,R,DR):
    rawc=[Z]+y[:3]
    rc=rawc+rawc+y+[Z,O]
    rw=[O]*4+[-O]*4+w+end
    L=[row+zeros(16-len(row))for row in R+R]+[zeros(16)for _ in range(8)]
    D=acol(DR)
    for i,z in enumerate(y+[Z,O]):
        L[8+i][:4]=[at(prim(h),z)for h in D]
        if i>=6:continue
        for j in range(i):
            g=G[i][j]
            L[8+i][8+j]+=g
            for k in range(4):
                L[8+i][k]-=g*at(D[k],y[j])
            if j<3:
                L[8+i][j+1]+=g/w[j]
                L[8+i][j+5]-=g/w[j]
    for k,i in enumerate([14,8,9,10]):
        for row in L:
            assert (row[k+4]/rw[k+4]-row[i]/rw[i]).contains(0)
    for row,t in zip(L,rc):
        assert (sum0(row)-t).contains(0)
    F,DF=front(a);D=acol(DF)
    A=F[:];wA=zeros(10)
    c=[O-y for y in rc]
    for j in range(15,-1,-1):
        ii=list(range(15,j,-1))
        row=[rw[k]*L[k][j]/rw[j]for k in ii]
        z=[at(prim(p),c[j])-dot(row,[at(p,c[k])for k in ii])for p in D]
        A.append(z+row);wA.append(rw[j])
    folding={10:0,11:7,18:15,19:16,20:17,21:7}
    mat=[];out=[];which=[]
    for i,row in enumerate(A):
        v=zeros(len(mat))
        for j,x in enumerate(row):v[which[j]]+=x
        if i in folding:
            k=which[folding[i]]
            assert all((x-y).contains(0)for x,y in zip(v,mat[k]+zeros(len(v)-len(mat[k])),strict=True))
            out[k]+=wA[i]
        else:
            for r in mat:
                assert any(not (x-y).contains(0)for x,y in zip(v,r+zeros(len(v)-len(r)),strict=True))
            k=len(mat); mat.append(v);out.append(wA[i])
        which.append(k)
    assert len(mat)==20 and list(map(len,mat))==list(range(20))
    print('26 strict raw rows, exactly six prescribed literal folds, and 20 separated physical rows.')
    return mat,out

def graft(t):
    yield tuple(sorted(t+((),)))
    for i,c in enumerate(t):
        for q in graft(c):
            yield tuple(sorted(t[:i]+(q,)+t[i+1:]))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def fac(t):return size(t)*prod(map(fac,t))
def names(t):return '['+''.join(map(names,t))+']'

def trees(A,b):
    adv={}
    ts=[()]
    counts=[]
    misses=0
    named=[]
    for n in range(1,13):
        if n>1:ts=sorted({v for t in ts for v in graft(t)})
        counts.append(len(ts))
        for i,t in enumerate(ts):
            v=[prod(x)for x in zip(*(adv[q]for q in t))] if t else [O]*20
            r=fac(t)*dot(b,v)-1
            if n<12:
                adv[t]=mat(A,v)
                assert r.contains(0) and abs(r)<qr('1e-7'),(n,i,names(t),r.str(40))
            elif not r.contains(0):
                misses+=1
                if not named:
                    named=[i,names(t),r]
    assert counts==[1,1,2,4,9,20,48,115,286,719,1842,4766] and misses>0
    assert named[:2]==[94,'[[][][][][[[][][][][]]]]']
    assert qr('0.00005732')<named[2]<qr('0.00005733')
    print('Independent original physical replay:',sum(counts[:11]),
        'size-at-most-eleven enclosures; first separated size-12 tree',named[0],named[1],named[2].str(10))
    print('Size-12 strictly separated residuals in this full sweep:',misses)

def main():
    data=scalar_rows(certify())
    a,y,w,end,G,clocks,wm=data
    R,DR=old_R(clocks,wm)
    A,b=build(a,y,w,end,G,R,DR)
    trees(A,b)

if __name__=='__main__':main()
