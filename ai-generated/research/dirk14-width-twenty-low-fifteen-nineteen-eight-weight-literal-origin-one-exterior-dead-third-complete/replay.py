#!/usr/bin/env python3
"""Exact p727 screen for the consecutive terminal live rows."""
from hashlib import sha256
from itertools import permutations
from json import loads
from os import environ,pathsep
from pathlib import Path
from sys import argv

from flint import fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx

BASE="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"
CMP=BASE+"comparison-norm"
QUARTIC=BASE+"one-exterior-dead-third-stage-seven-closed"
TERMINAL=BASE+"one-exterior-dead-third-terminal-live"
P=727

def checked(packet,name="replay.py"):
    here=Path(__file__).resolve().parent
    pins=dict(line.split("\t") for line in (here/"PINNED.tsv").read_text().splitlines()[1:])
    roots=tuple(Path(p).resolve() for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep))
    dep=next(p/packet for p in roots if (p/packet/"SHA256SUMS").is_file() and
             sha256((p/packet/"SHA256SUMS").read_bytes()).hexdigest()==pins[packet])
    manifest=dict((n,h) for h,n in (s.split(maxsplit=1)
                                    for s in (dep/"SHA256SUMS").read_text().splitlines()))
    payload=(dep/name).read_bytes()
    assert sha256(payload).hexdigest()==manifest[name]
    if name!="replay.py":
        return loads(payload)
    ns={"__name__":"checked_parent"}
    exec(compile(payload,packet+"/"+name,"exec"),ns)
    return ns

def coeffs(poly):
    return list(map(int,poly.coeffs()))
def digest(cs):
    return sha256(",".join(map(str,cs)).encode()).hexdigest()

# evaluate symmetric homogeneous polynomial on unordered first-two clocks
def symmetric_value(terms,degree,rr,s,p):
    # s = u+v, p = u*v in original units
    powers=[2,s]
    for _ in range(degree-1):powers.append(s*powers[-1]-p*powers[-2])
    return sum(c*rr**(degree-i-j)*p**i*(powers[j-i] if i<j else 1)
               for i,j,c in terms if i<=j)

def quadratic_quartic(F,R,r,s,p,old,cmp,direct):
    # s,p here are in original units, then move to the actual r units.
    s,p=s/r,p/r**2
    field_zero=F(0)
    class E:
        __slots__=("a","b")
        def __init__(self,a,b=0):
            self.a=a if isinstance(a,type(field_zero)) else F(a)
            self.b=b if isinstance(b,type(field_zero)) else F(b)
        @staticmethod
        def lift(e):return e if isinstance(e,E) else E(e)
        def __add__(self,e):
            e=E.lift(e); return E(self.a+e.a,self.b+e.b)
        __radd__=__add__
        def __neg__(self):return E(-self.a,-self.b)
        def __sub__(self,e):return self+-E.lift(e)
        def __rsub__(self,e):return E.lift(e)+-self
        def __mul__(self,e):
            e=E.lift(e)
            return E(self.a*e.a-p*self.b*e.b,
                     self.a*e.b+self.b*e.a+s*self.b*e.b)
        __rmul__=__mul__
        def __truediv__(self,e):
            e=E.lift(e); n=e.a**2+s*e.a*e.b+p*e.b**2
            assert n!=0
            return self*E((e.a+s*e.b)/n,-e.b/n)
        def __rtruediv__(self,e):return E.lift(e)/self
        def __pow__(self,k):
            assert isinstance(k,int) and k>=0
            y,x=E(1),self
            while k:
                if k&1:y=y*x
                k//=2
                if k:x=x*x
            return y
        def __eq__(self,e):
            e=E.lift(e); return self.a==e.a and self.b==e.b
    a=E(0,1); b=E(s,-1)
    assert a!=b and a not in (0,1) and b not in (0,1)
    def JG(t,j):
        return t**(j+4)/(j+4)-(a+b)*t**(j+3)/(j+3)+a*b*t**(j+2)/(j+2)
    n=[JG(E(1),j) for j in range(4)]
    rc=[n[1]*n[3]-n[2]**2,n[1]*n[2]-n[0]*n[3],n[0]*n[2]-n[1]**2]
    ha,hb=[sum(c*JG(t,i) for i,c in enumerate(rc)) for t in (a,b)]
    assert ha!=0 and hb!=0
    def quat(v):
        t=E(v)
        def ij(s,other,h):
            def V(u):return u**2*(u-1)**2*(u-other)**2
            def ell(u):return 2/u+2/(u-1)+2/(u-other)
            k=ell(s)
            fac=h*V(t)/V(s)
            y=1-k*(t-s)
            return (fac*y,fac*(ell(t)*y-k))
        Ia,qa=ij(a,b,ha)
        Ib,qb=ij(b,a,hb)
        v0=t**2*(t-1)**2*(t-a)*(t-b)
        lv0=2/t+2/(t-1)+1/(t-a)+1/(t-b)
        la=-ha/(a**2*(a-1)**2*(a-b))
        lb=-hb/(b**2*(b-1)**2*(b-a))
        Ua,Ub=(b-t)/(b-a),(t-a)/(b-a)
        I0=v0*(la*Ua+lb*Ub)
        q0=lv0*I0+v0*(lb-la)/(b-a)
        D=qa*Ub-qb*Ua; X=Ia*Ub-Ib*Ua; N=qa*Ib-qb*Ia
        q=(X*(q0*D+N)-I0*D**2)/(t**5*(t-1)**5*(t-a)**3*(t-b)**3)
        assert q.b==field_zero
        return q.a
    x=R.gen()
    vals=[(F(c),quat(c)) for c in range(2,9)]
    selected=vals[2:] if direct else vals[:5]
    Q=R([0])
    for i,(t,v) in enumerate(selected):
        L=R([1])
        for j,(u,_) in enumerate(selected):
            if i!=j:L*=(x-u)/(t-u)
        Q+=v*L
    assert Q.degree()<=4 and all(Q(t)==v for t,v in vals)
    return Q,(x-1)*(x**2-s*x+p)
def interp(cmp,data,direct):
    from math import lcm
    assert [d[0] for d in data]==[9,15]
    caps=[540,435]
    expected=[(82,[8,46,225,261]),(318,[2,84,349])]
    terms=[d[3] for d in data]
    for i,(degree,_,b,tab) in enumerate(data):
        assert degree==max(a+c for a,c,k in tab)
        assert b==[max(t[k] for t in [(a,c,degree-a-c) for a,c,coef in tab]) for k in range(3)]
        if i==1:
            dd={(u,v):c for u,v,c in tab}
            assert all(dd[j,i]==c for i,j,c in tab)
    assert cmp["J7"][-1]%P!=0
    groups=[ [[(j,c) for i1,j,c in tab if i1==i] for i in range(d[2][0]+1)]
             for tab,d in zip(terms,data)]
    K=fmpz_mod_poly_ctx(P)
    fields={}
    values=[[],[]]
    for t in range(P):
        ws=[c+t*d for c,d in zip(cmp["J7"],cmp["J6"]+[0])]
        W=K(ws)
        m=lcm(*(f.degree() for f,e in W.factor()[1]))
        if m not in fields:
            fields[m]=fq_default_poly_ctx(fq_default_ctx(P,m,var="u",fq_type="FQ_NMOD"))
        rt=cmp["split"](fields[m],ws,True)
        total=[1,1]
        precomputed=[[u**j for j in range(16)] for u in rt] if direct else None
        for k,r in enumerate(rt):
            idx=[i for i in range(7) if i!=k]
            if direct or r==0:
                powers=precomputed if direct else [[s**j for j in range(16)] for s in rt]
                for l,(degree,_,_,M) in enumerate(data):
                    for i,j in permutations(idx,2):
                        if l==1 and i>j:continue
                        a,b,w=powers[i],powers[j],powers[k]
                        total[l]*=sum(c*a[u]*b[v]*w[degree-u-v] for u,v,c in M)
                continue
            rr={i:rt[i]/r for i in idx}
            powers={i:[rr[i]**j for j in range(9)] for i in idx}
            scale=[r**d[0] for d in data]
            for j in idx:
                for l,tab in enumerate(groups):
                    c=[sum(cc*powers[j][t] for t,cc in row) for row in tab]
                    for i in idx:
                        if i==j or (l==1 and i>j):continue
                        val=0
                        for u in reversed(c):val=val*rr[i]+u
                        total[l]*=scale[l]*val
        for l,e in enumerate(total):
            c=list(map(int,e.to_list()))
            assert all(v==0 for v in c[1:])
            values[l].append(c[0])

    fs=[]; norms=[]
    for i,(degree,cap,(lc,parts)) in enumerate(zip((9,15),caps,expected)):
        cmp["DEGREE"]=cap
        vals=values[i]
        N=cmp["interpolate"](vals,P,direct)
        assert all(N(t)==v for t,v in enumerate(vals))
        assert N.degree()==cap and N[cap]==lc and N.gcd(N.derivative()).degree()==0
        lead,fac=N.factor()
        fs0=sorted(fac,key=lambda f:(f[0].degree(),coeffs(f[0])))
        assert [(f.degree(),e) for f,e in fs0]==[(d,1) for d in parts]
        test=type(N)([int(lead)],P)
        for f,e in fs0:
            assert K(coeffs(f)).is_irreducible()
            test*=f
        assert test==N
        fs.append([f for f,e in fs0])
        norms.append(N)
        print(f"P{degree}: p={P}, degree {cap}, leader {lc}, factors {parts}; "
              f"coefficient sha256={digest(coeffs(N))}")
    assert norms[0].gcd(norms[1]).degree()==0
    return fs

def field_tests(cmp,old,data,fs,direct):
    from itertools import combinations
    K=fmpz_mod_poly_ctx(P)
    for k,ff in enumerate(fs):
        degree,_,_,terms=data[k]
        for f in ff:
            F=fq_default_ctx(modulus=K(coeffs(f)),var="u",fq_type="FQ_NMOD")
            R=fq_default_poly_ctx(F); theta=F.gen(); x=R.gen()
            W=R([a+theta*b for a,b in zip(cmp["J7"],cmp["J6"]+[0])])
            assert W.degree()==7 and W[0]!=0 and W.gcd(W.derivative()).degree()==0
            if direct:
                # Pick out degrees dividing two without a splitting extension.
                frob=x.pow_mod(P**f.degree(),W)
                if k==1:
                    # Frobenius fixes the base coefficients. Compose the
                    # single-step image with itself for the degree-2 part.
                    twice=R([0])
                    for c in reversed(frob.coeffs()):twice=(twice*frob+c)%W
                    frob=twice
                l=W.gcd(frob-x)
                fac=l.factor()[1]
                assert all(q.degree()<=2 and e==1 for q,e in fac)
            else:
                fac=W.factor()[1]
                assert all(e==1 for q,e in fac)
            lin=[-q[0]/q[1] for q,e in fac if q.degree()==1]
            quad=[q for q,e in fac if q.degree()==2]
            used_pair=False
            if k==0:
                roles=[(a,b,r) for a,b,r in permutations(lin,3)
                       if sum(c*a**i*b**j*r**(degree-i-j) for i,j,c in terms)==0]
                assert len(roles)==1,("ordered role",f.degree(),len(roles))
                Q,V=old["quartic"](R,*roles[0],W,direct)
            else:
                roles=[(r,a,b,None) for r in lin for a,b in combinations([u for u in lin if u!=r],2)
                       if symmetric_value(terms,degree,r,a+b,a*b)==0]
                for r in lin:
                    for q in quad:
                        s,p=-q[1]/q[2],q[0]/q[2]
                        if symmetric_value(terms,degree,r,s,p)==0:roles.append((r,s,p,q))
                assert len(roles)==1,("unordered role",f.degree(),len(roles))
                r,a,b,q=roles[0]
                if q is None:
                    Q,V=old["quartic"](R,a,b,r,W,direct)
                    X,Y=old["quartic"](R,b,a,r,W,not direct)
                    assert X==Q and Y==V
                else:
                    used_pair=True
                    Q,remove=quadratic_quartic(F,R,r,a,b,old,cmp,direct)
                    V,rem=divmod(R([c*r**i for i,c in enumerate(W.coeffs())]),remove)
                    assert rem.is_zero()
            assert Q.degree()==4 and V.degree()==4
            if direct:
                u,v=Q,V
                while not v.is_zero():u,v=v,u%v
                assert u.degree()==0,("common fourth root",degree,f.degree())
            else:
                assert Q.gcd(V).degree()==0,("common fourth root",degree,f.degree())
            print(f"P{degree} factor {f.degree()}, modulus sha256={digest(coeffs(f))}: "
                  f"{len(lin)} linear roots; {'quadratic live pair' if used_pair else 'linear live pair'}; fourth gcd 1")

if __name__=="__main__":
    assert argv[1:] in ([],["direct"])
    direct=bool(argv[1:])
    cmp,old,data=checked(CMP),checked(QUARTIC),checked(TERMINAL,"factors.json")[1:]
    fs=interp(cmp,data,direct)
    field_tests(cmp,old,data,fs,direct)
    print("Both terminal-live norm branches exclude the fourth proper label.")
