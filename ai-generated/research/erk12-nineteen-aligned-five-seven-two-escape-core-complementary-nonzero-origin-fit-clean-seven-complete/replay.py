from pathlib import Path
Pinput=Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-echo-singleton-first-quiet-projection"/'replay.py'
exec(compile(Pinput.read_bytes(),str(Pinput),'exec'))

def conca(poly,a,F):
    deg=poly.degrees()
    ss=[a**i for i in range(deg[0]+1)]
    cv=[[[F(0)for _ in range(deg[1]+1)]for _ in range(deg[2]+1)]for _ in range(deg[3]+1)]
    for (i,j,l,h),c in poly.to_dict().items():
        cv[h][l][j]+=F(mc(c))*ss[i]
    return cv

class Split(Exception):
    pass
class Ring:
    def __init__(self,Z,L):
        self.Z=Z;self.L=L;self.o=Z(0);self.u=Z(1)
    def uu(self,a):
        assert a!=0
        if a.degree()<=0:return a
        g=a.gcd(self.L)
        if g.degree()>0:
            assert g.degree()<self.L.degree()
            raise Split(g.monic())
        return a
    def mul(self,a,b):
        if a.degree()<=0 or b.degree()<=0:return a*b
        return a.mul_mod(b,self.L)
    def scale(self,a,b):
        return self.mul(a,b)
    def inv(self,a):
        self.uu(a)
        return a.inverse_mod(self.L)
    def pow(self,a,n):
        if n==0:return self.u
        return a.pow_mod(n,self.L)

def trim(A):
    while A and A[-1]==0:A.pop()
    return A
def modp(A,B,R):
    A=trim(A[:])
    inv=R.inv(B[-1])
    while len(A)>=len(B):
        l=len(A)-len(B)
        h=R.mul(A[-1],inv)
        for j,b in enumerate(B):
            if b!=0:A[l+j]-=R.mul(h,b)
        trim(A)
    return A
def gcdp(A,B,R):
    A,B=trim(A[:]),trim(B[:])
    while B:
        A,B=B,modp(A,B,R)
    if not A:return []
    z=R.inv(A[-1])
    return [R.mul(x,z)for x in A]
def homr(A,B,m,n,R):
    A,B=trim(A[:]),trim(B[:])
    if not A or not B:return R.o
    mf,ng=len(A)-1,len(B)-1
    if mf<m and ng<n:return R.o
    assert mf<=m and ng<=n
    R.uu(A[-1]);R.uu(B[-1])
    c=R.u
    if mf<m:c=R.pow(B[-1],m-mf)*((-1)**((m-mf)*n))
    if ng<n:c=R.mul(c,R.pow(A[-1],n-ng))
    while len(B)>1:
        l,h=len(A)-1,len(B)-1
        r=modp(A,B,R)
        if not r:return R.o
        c=R.mul(c,R.pow(B[-1],l-(len(r)-1)))*((-1)**(l*h))
        A,B=B,r
    return R.mul(c,R.pow(B[0],len(A)-1))
def hv(A,k):
    return [sum((r*pow(k,i,prime)for i,r in enumerate(row)),A[0][0]-A[0][0])for row in A]
def interp(y,R):
    xs=[R.o for _ in y]
    b=[R.u]
    for i in range(len(y)):
        c=y[0]
        for j,h in enumerate(b):xs[j]+=R.mul(c,h)
        b=[-i*b[0]]+[a-i*v for a,v in zip(b,b[1:])]+[b[-1]]
        b=[a*weights[i]for a in b]
        y=[a-v for a,v in zip(y[1:],y)]
    return xs

def do_piece(Z,N,zQ,zK,zH):
    R=Ring(Z,N)
    mod=lambda v:[[Z(s)%N for s in r]for r in v]
    qa=mod(zQ)[0]
    kz,hz=mod(zK),mod(zH)
    try:
        v=interp([homr(hv(kz,u),hv(hz,u),3,4,R)for u in range(20)],R)
        g=gcdp(qa,v,R)
        kpinf=qa[4]==0 and v[19]==0
        # Detect a zero divisor for each surviving infinite guard at this t component.
        for z in (qa[4],v[19]):
            if z!=0:R.uu(z)
        if kpinf or len(g)!=1:
            yield (N,g,kpinf)
    except Split as e:
        f=e.args[0];h=N//f
        assert f*h==N
        yield from do_piece(Z,f,zQ,zK,zH)
        yield from do_piece(Z,h,zQ,zK,zH)

def gauss_kernel(A,F):
    m=len(A);n=len(A[0]);A=[r[:]for r in A];piv=[]
    for j in range(n):
        q=next((i for i in range(len(piv),m)if A[i][j]!=0),None)
        if q is None:continue
        i=len(piv)
        A[q],A[i]=A[i],A[q]
        u=1/A[i][j]
        A[i]=[u*x for x in A[i]]
        for l in range(m):
            if l!=i and A[l][j]!=0:
                a=A[l][j]
                A[l]=[x-a*y for x,y in zip(A[l],A[i])]
        piv.append(j)
    ret=[]
    for j in range(n):
        if j in piv:continue
        v=[F(0)for _ in range(n)];v[j]=F(1)
        for i,n in enumerate(piv):v[n]=-A[i][j]
        ret.append(v)
    return ret
def from_tri(coeff,tt,kk,F,Z):
    out=[]
    for col in coeff:
        row=[Z(a)(tt)for a in col]
        out.append(Z(row)(kk))
    return Z(out)
def fixed_rescue(a,tt,kk,F,Z):
    xx=Z.gen()
    dpoly=Z([F(i)for i in d])
    rp=Z([F(mc((v.to_dict().get((0,0,0,0),fmpq(0)))))for v in rho])
    g=from_tri(conca(pol(FR),a,F),tt,kk,F,Z)
    c=[(g*xx**i)%dpoly for i in range(4)]+[-rp]
    vecs=gauss_kernel([[b[i]for b in c]for i in range(5)],F)
    return g.gcd(dpoly).degree(),[Z(b[:4])for b in vecs]


# For the late pair polynomial, recheck the symmetric identity independently.
CC=fmpq_mpoly_ctx.get(('A','B','C','x','y','z'))
A0,B0,C0,x0,y0,z0=CC.gens()
assert pair(A0,B0,C0,CC.constant(1),x0+y0+z0,x0*y0+x0*z0+y0*z0,x0*y0*z0)==(
    (A0+B0*(x0+y0)+C0*x0*y0)*(A0+B0*(x0+z0)+C0*x0*z0)*(A0+B0*(y0+z0)+C0*y0*z0))
groups={}
for f,m in cap.factor()[1]:
    groups.setdefault(m,[]).append(f)
assert set(groups)=={1,4,60,140}

hist={};virtual=0
for m in (1,4,60):
    for f in groups[m]:
        F=fq_default_ctx(modulus=f,var='a',check_modulus=False)
        Z=fq_default_poly_ctx(F);a=F.gen();xx=Z.gen()
        Lx=Z(conca(L,a,F)[0][0]).monic()
        assert Lx.degree()==5 and Lx.gcd(Lx.derivative()).degree()==0
        zQ,zK,zH=[conca(v,a,F)for v in (Q,KT,H)]
        rr=list(do_piece(Z,Lx,zQ,zK,zH))
        assert len(rr)==1
        [(nt,g,ki)]=rr
        assert nt.degree()==1
        tt=-nt[0]/nt[1]
        assert tt!=0
        if m==60:
            assert not g and ki
            Df=Z([F(i)for i in d])
            assert Df(2*tt)==0 and Df(a*tt)==0 and 2*tt!=a*tt
            virtual+=f.degree()
        else:
            assert len(g)==2 and not ki
            kk=-g[0](tt)/g[1](tt)
            site,kern=fixed_rescue(a,tt,kk,F,Z)
            assert len(kern)==1 and kern[0].degree()==3
            [kk3]=kern
            ppoly=from_tri(conca(P,a,F),tt,kk,F,Z)
            hpoly=from_tri(zH,tt,kk,F,Z)
            paird=ppoly.gcd(kk3.compose(1-xx)).degree()
            headd=hpoly.gcd(kk3.compose(tt*xx)).degree()
            lab=(m,site,paird,headd)
            hist[lab]=hist.get(lab,0)+f.degree()
assert hist=={(1,0,0,1):1080,(4,2,0,0):180} and virtual==20
print('All 1260 ordinary and double-fixed residue degrees have a recovered cubic and no true reflected pair.',flush=True)

# Both exceptional classes are fully split by a quadratic extension.
F=fq_default_ctx(prime,2,var='a'); Z=fq_default_poly_ctx(F);xx=Z.gen()
dd=Z([F(v)for v in d])
droot=dd.roots()
assert len(droot)==5 and all(m==1 for _,m in droot)
fixed=[a for a,_ in droot]
case=(3*xx*xx-15*xx+20).roots()
assert len(case)==2 and all(m==1 for _,m in case)
tset=Z(1)
for f in groups[140]:tset*=Z([F(int(x))for x in f.coeffs()])
assert tset==(3*xx*xx-15*xx+20).monic()
count=0
for a,_ in case:
    zQ=conca(Q,a,F)[0]
    zP=conca(P,a,F)
    for rt in fixed:
        tt=rt/a
        assert tt!=0 and tt not in fixed and 2*tt not in fixed
        qp=Z([Z(v)(tt) for v in zQ])
        assert qp.degree()==4
        kkset=[]
        for rr in fixed:
            if rr==rt:continue
            ud=(rr-tt)*(rr-2*tt)*(rr-rt)
            assert ud!=0
            kk=-rr*((a-4)*rr*rr+6*tt*rr-2*a*tt*tt)/ud
            assert qp(kk)==0
            kkset.append(kk)
            site,kern=fixed_rescue(a,tt,kk,F,Z)
            assert site==2 and len(kern)==1 and kern[0].degree()==3
            [kk3]=kern
            pp=from_tri(zP,tt,kk,F,Z)
            assert pp.gcd(kk3.compose(1-xx)).degree()==0
            count+=1
        assert all(u!=v for i,u in enumerate(kkset)for v in kkset[i+1:])
assert count==40
print('All forty exceptional T-fibre fits recover a full cubic and fail the true reflected pair.',flush=True)

rhoF=Z([F(mc((v.to_dict().get((0,0,0,0),fmpq(0)))))for v in rho])
def kprod(a):
    z=Z(1)
    for r in a:z*=xx-r
    return z
def eva(v,a,tt,kk=None,top=None):
    cv=conca(v,a,F);out=[]
    for c in cv:
        row=[Z(vv)(tt)for vv in c]
        out.append(Z(row)(kk) if top is None else row[top])
    return Z(out)
scales=[];exceptional=0
for r in fixed:
    for s in fixed:
        if s==r:continue
        a=2*s/r;tt=r/2
        scales.append(a)
        assert a not in (0,1,2,4) and tt not in fixed
        tv=3*a*a-15*a+20
        assert tv!=0
        w=a**3*tv*dd.derivative()(r)/(16*dd.derivative()(s))
        Rr=-4*tt**3*(2-a);Rs=tt**3*a*a*(2-a)**2
        A=Rr*rhoF(s);B=w*Rs*rhoF(r)
        assert A!=0 and B!=0
        other=[e for e in fixed if e not in (r,s)]
        C=kprod(other)
        assert A*C(r)+B*C(s)!=0
        ip=eva(P,a,tt,top=2)
        assert ip.degree()==6 and ip.gcd(C.compose(1-xx)).degree()==0
        kappas=[]
        for e in other:
            Ue=(e-tt)*(e-r)*(e-s)
            assert Ue!=0
            kk=-e*((a-4)*e*e+6*tt*e-2*a*tt*tt)/Ue
            kappas.append(kk)
            rem=[v for v in other if v!=e]
            C2=kprod(rem)
            l0=A*C2(r)+B*C2(s)
            l1=A*r*C2(r)+B*s*C2(s)
            assert l0!=0
            C3=C2*(l0*xx-l1)
            K=eva(P,a,tt,kk)
            assert C3.degree()==3 and K.degree()==6 and K.gcd(C3.compose(1-xx)).degree()==0
            exceptional+=1
        assert all(u!=v for i,u in enumerate(kappas)for v in kappas[i+1:])
assert exceptional==60 and len(scales)==20 and all(u!=v for i,u in enumerate(scales)for v in scales[i+1:])
vset=Z(1)
for f in groups[60]:vset*=Z([F(int(x))for x in f.coeffs()])
assert vset==kprod(scales)
print('All twenty near-fixed ordered pairs excluded: generic relation, sixty recovered cubics, and all infinity fits.',flush=True)
