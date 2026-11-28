"""Exact guarded ordinary-arithmetic rear exclusion, one large resultant."""
from arithmetic_rear import model,to_mod,as_gamma,co,guard
from head_model import reduce_coef,monicq,small_exact_guard
from padded_norm import exact_projection
from flint import fmpq_poly,nmod_poly,fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from functools import reduce
from collections import Counter
from hashlib import sha256


P=1009

def poly_gamma(W):
    a=W.to_dict()
    assert W.degrees()[:2]==(0,0)
    return fmpq_poly([a.get((0,0,j),0) for j in range(W.degrees()[2]+1)])

def mod_poly(f):
    u=nmod_poly([reduce_coef(a,P) for a in f.coeffs()],P)
    assert u.degree()==f.degree() and u.leading_coefficient()==1
    return u

def exact_rdeg(A,M):
    def coeff(i):
        a={k:v for (l,j,k),v in A.to_dict().items() if j==i}
        return fmpq_poly([a.get(k,0) for k in range(max(a,default=-1)+1)])
    for i in range(A.degrees()[1],-1,-1):
        if coeff(i)%M:
            return i
    return -1

def read_r(R,g,C,W):
    a=[C(0)]*(R.degrees()[1]+1)
    gp=[g**i for i in range(R.degrees()[2]+1)]
    for (i,j,k),v in R.to_dict().items():
        assert i==0
        a[j]+=int(v)*gp[k]
    return W(a)

def pieces(Z):
    pp=Z**0
    L=Z.factor()[1]
    for f,n in L:
        pp*=f**n
    assert pp==Z
    return L

def project(K,W,rows,gs,old):
    Kp,Wp,*ls=to_mod(P,K,W,*rows,*gs,*old)
    assert [a.degrees() for a in (Kp,Wp,*ls[:4])]==[a.degrees() for a in (K,W,*rows)]
    F,G,R,T=ls[:4]; gs=ls[4:-2]; old=ls[-2:]
    # Use both independent necessary reads on the first signed quadratic.
    # By the generic-degree checks these are reductions of the exact
    # padded u-resultants, not newly-sized or specialized Sylvester matrices.
    U=[Wp,F.resultant(R,0),F.resultant(T,0)]
    assert [a.degrees() for a in U]==[(0,80,148),(0,116,209),(0,190,349)]
    DS=[as_gamma(Kp.resultant(V,1),P) for V in U]
    assert [a.degree() for a in DS]==[4174,6064,9986]
    return Kp,U,DS,gs,old

def drop_factor(old):
    f0,f1=old
    drop=poly_gamma(f0.resultant(f1,1))
    fid=[monicq(a) for a,m in drop.factor()[1] if a.degree()==144]
    assert drop.degree()==306 and len(fid)==1
    return fid[0]

def exact_factors(Z):
    fs=[(monicq(a),e) for a,e in Z.factor()[1]]
    assert sorted((f.degree(),e) for f,e in fs)==sorted([
        (1,288),(1420,1),(3,2),(12,4),(3,4),(42,4),
        (30,8),(144,8),(12,12),(4,30),(4,144)])
    pp=Z**0
    for a,n in fs:pp*=a**n
    assert pp==Z
    return fs

def check_fibers(Fs,diag_gcd,K,Kp,rows,gs,gs_mod,old_mod,drop):
    tally=Counter()
    known={}
    for M,e in Fs:
        key=(M.degree(),e)
        if M==fmpq_poly([0,1]) or M==monicq(poly_gamma(gs[3])):
            tally[(key,"literal diagonal guard")]+=1
            continue
        u=mod_poly(M)
        # All irreducible residue components that meet all projected rows.
        Q=u.gcd(diag_gcd)
        if Q.degree()==0:
            tally[(key,"diagonal-unit")]+=1
            continue
        m=exact_rdeg(K,M)
        assert m>0
        for f,rep in pieces(u):
            if Q%f:
                continue
            fld=fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)(
                [int(y) for y in f.coeffs()]),var="g")
            W=fq_default_poly_ctx(fld)
            g=fld.gen()
            rd=lambda A:read_r(A,g,fld,W)
            L=rd(Kp)
            assert L.degree()==m  # gives source r p-integral; other parents need no local leading units.
            R=[rd(a) for a in rows]
            common=reduce(lambda a,b:a.gcd(b),[L,*R])
            if common.degree()==0:
                tally[(key,"full r unit")]+=1
                continue
            if M==drop:
                a,b=map(rd,old_mod)
                assert a.degree()==b.degree()==9
                d=a.gcd(b)
                assert d.degree()==1
                t=-d[0]/d[1]
                assert all(rd(gs_mod[j])(t)!=0 for j in (0,2))
                V,rem=divmod(L,d**2)
                assert not rem and V.gcd(common)==1
                tally[(key,"actual fifth-slope guard")]+=1
                continue
            for j in (1,2,7):  # exact proof may use any true nonzero r-guard.
                D=L.gcd(rd(gs_mod[j]))
                if D.degree()==0:
                    continue
                V,Rm=divmod(L,D)
                assert not Rm
                if V.gcd(common)!=1:
                    continue
                sig=(key,tuple(str(x) for x in M.coeffs()),j)
                if sig not in known:
                    known[sig]=(m if exact_rdeg(gs[j],M)<0
                                else small_exact_guard((K,),gs[j],M))
                if known[sig]==D.degree():
                    tally[(key,("h","C0","K0")[(1,2,7).index(j)])]+=1
                    break
            else:
                raise AssertionError(("retained source fiber",key,str(f),common.degree()))
    return tally

def setup():
    K,rows,exps,gs,extra=model()
    Q,S=rows[:2]
    assert K.degrees()==(0,15,29)
    assert [a.degrees() for a in rows]==[(2,22,39),(2,25,43),(5,3,7),(7,18,38)]
    assert exps==([0,1,1]+[0]*10,[0,1]+[0]*11,[0]*13,[0]*13)
    A,B,L=[co(Q,i) for i in range(3)]
    D,E,F=[co(S,i) for i in range(3)]
    raw=(L*D-A*F)**2-(L*E-B*F)*(B*D-A*E)
    assert raw==Q.resultant(S,0)
    W,e=guard(raw,gs)
    assert W.degrees()==(0,80,148)
    assert e==[4]+[0]*10+[2,0]
    return K,W,rows,gs,extra[2:]

def fingerprint(Z):
    H=sha256()
    for c in Z.coeffs():
        H.update((str(c)+"\n").encode("ascii"))
    return H.hexdigest()

def check():
    K,W,rows,gs,old=setup()
    Z=monicq(fmpq_poly(exact_projection(K,W)))
    assert Z.degree()==4174
    Kp,R,proj,G,O=project(K,W,rows,gs,old)
    # The equality verifies degree preservation of the exact reference norm.
    assert mod_poly(Z)==proj[0]*pow(int(proj[0].leading_coefficient()),-1,P)
    gd=reduce(lambda a,b:a.gcd(b),proj)
    print("modular common diagonal upper degree",gd.degree(),flush=True)
    assert gd.degree()==2754
    fs=exact_factors(Z)
    print("exact monic fingerprint",fingerprint(Z),flush=True)
    fid=drop_factor(old)
    assert (fid,8) in fs
    print("full exact diagonal factorization",sorted((m.degree(),j) for m,j in fs),flush=True)
    T=check_fibers(fs,gd,K,Kp,R,gs,G,O,fid)
    assert T==Counter({
        ((1,288),"literal diagonal guard"):1, ((4,144),"literal diagonal guard"):1,
        ((1420,1),"diagonal-unit"):1, ((3,2),"full r unit"):1,
        ((12,4),"C0"):3, ((3,4),"C0"):1, ((42,4),"K0"):5,
        ((30,8),"h"):2, ((144,8),"actual fifth-slope guard"):3,
        ((12,12),"C0"):4, ((4,30),"C0"):2,
    })
    print("all ordinary-arithmetic rear branches excluded",dict(T),flush=True)
    return T

if __name__=='__main__':
    check()
