#!/usr/bin/env python3
"""Native MPFR test of the exact even L-stable residual/principal frontier.

No new ODE inventory count. Reuses the earlier independent analytic linear
diagnostics. Exact intended maps are computed in polynomial coordinates;
stored stage-value maps in exact rational arithmetic; physical coefficient
rounding certified from rational algebraic root boxes.
"""
from pathlib import Path
import sys,json,hashlib
from collections import Counter,defaultdict
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"rk-lstable-residual-principal-pareto"))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"rk-accuracy-implicit-native-stage-solve"))
import native_stage_solve as B
import verify as V
import sympy as S
Q=B.Q;G=B.g;ZZ=Q(0);OO=Q(1)
t=V.t
BITS=768

def fq(x):
    x=S.Rational(x)
    return Q(int(x.p),int(x.q))
def sq(x):return S.Rational(int(x.numerator),int(x.denominator))
def point(x):return Q(x),Q(x)
def imul(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def idiv(a,b):
    assert b[0]>0 or b[1]<0
    return imul(a,(OO/b[1],OO/b[0]))
def ieval(coeff,x):
    z=point(0)
    for a in reversed(coeff):z=B.iv_add(imul(z,x),a)
    return z
def iinter(a,b):
    lo,hi=max(a[0],b[0]),min(a[1],b[1]);assert lo<=hi
    return lo,hi

def closed_poly(N,lam):
    cn=S.binomial(2*N,N)
    tau=N*(lam-1)/(2*(2*N+1))
    L=lambda j:S.legendre(j,2*t-1)
    pi0=S.Poly((L(N+1)-L(N))/S.binomial(2*N+2,N+1),t)
    pi1=S.Poly((L(N)-L(N-1))/cn,t)
    pi=pi0+tau*pi1
    assert pi.LC()==1 and pi.degree()==N+1
    V.check(pi.as_expr(),(t-1)*(V.orth(N)+tau*V.orth(N-1)).as_expr())
    F=S.Poly((t**(N+1)-pi0.as_expr())/(N+1)+tau*pi1.as_expr()/N,t)
    assert F.degree()<=N
    A=S.zeros(N+1)
    for j in range(N):A[j+1,j]=S.Rational(1,j+1)
    A[:,N]=S.Matrix([F.nth(j) for j in range(N+1)])
    b=S.Matrix([[S.Rational(1,j+1) for j in range(N+1)]])
    # Independent block-completion equality, not a numerical fit.
    node=S.div(pi,S.Poly(t-1,t))[0]
    bs=V.int_poly(node)/node.eval(1)
    refA,refb,H,rstar,tall,norm2,_=V.complete(N,pi,V.qrule(pi),bs)
    V.matcheck(A,refA);V.matcheck(b,refb)
    V.check(rstar,(lam-1)/cn**2);V.check(norm2,N*N+(2*N+1)/lam)
    Ap=[[fq(A[i,j]) for j in range(N+1)] for i in range(N+1)]
    bp=[fq(b[j]) for j in range(N+1)]
    return pi,Ap,bp,fq(bs),fq(norm2),fq(abs(lam-1)/cn)

def physical(pi,Ap,bp,bits):
    s=len(bp)
    roots=pi.intervals(eps=S.Rational(1,2**bits))
    assert len(roots)==s and all(mult==1 for _,mult in roots)
    C=[]
    for (l,h),_ in roots:
        lo,hi=fq(l),fq(h)
        if lo<=1<=hi:lo=hi=OO # exact prescribed endpoint; distinct intervals
        C.append((lo,hi))
    assert C[-1]==point(1) and all(C[i][1]<C[i+1][0] for i in range(s-1))
    raw=[fq(pi.nth(j)) for j in range(s+1)]
    di=[point((j+1)*raw[j+1]) for j in range(s)]
    cols=[];b=[]
    for c in C:
        # Synthetic division by (t-c), with c in a rigorous root enclosure.
        v=[point(0)]*s;v[-1]=point(1)
        for k in reversed(range(1,s)):v[k-1]=B.iv_add(point(raw[k]),imul(c,v[k]))
        rem=B.iv_add(point(raw[0]),imul(c,v[0]));assert rem[0]<=0<=rem[1]
        den=ieval(di,c);assert den[0]>0 or den[1]<0
        v=[idiv(x,den) for x in v]
        b.append(B.iv_sum(B.iv_scale(k,x) for k,x in zip(bp,v)))
        col=[B.iv_sum(B.iv_scale(k,x) for k,x in zip(row,v)) for row in Ap]
        cols.append([ieval(col,ci) for ci in C])
    A=[list(col) for col in zip(*cols)]
    A[-1]=[iinter(a,bb) for a,bb in zip(A[-1],b)]
    # Stiff accuracy is exact, so use the identical guaranteed enclosures.
    b=A[-1][:]
    assert all(v[0]>0 for v in b)
    for a,c in zip(A,C):assert B.iv_add(B.iv_sum(a),B.iv_neg(c))[0]<=0<=B.iv_add(B.iv_sum(a),B.iv_neg(c))[1]
    return A,b,C

def round_box(v):
    a,b=G.mpfr(v[0]),G.mpfr(v[1])
    if a!=b:raise ArithmeticError("ambiguous algebraic coefficient rounding")
    return a

def methods():
    out=[]
    for N in range(2,7):
        lamL=S.Rational(2*N+1,N)
        for name,lam in (
            ("negative",S.Rational(1,8)),
            ("near-radau",1+(lamL-1)/1024),
            ("lobatto",lamL),
            ("exterior-16",1+16*(lamL-1)),
            ("exterior-65536",1+65536*(lamL-1)),
            ("radau-higher-control",S.Rational(1))):
            pi,A,b,bs,norm2,delta=closed_poly(N,lam)
            X=physical(pi,A,b,BITS)
            out.append(dict(N=N,name=name,lam=lam,p=2*N+int(lam==1),pi=pi,A=A,b=b,
                            bs=bs,norm2=norm2,delta=delta,boxes=X))
    return out

def select_cases():
    out=[]
    for C in B.cases():
        dom=C["domain"];y=C["y0"]
        keep=(dom=="relaxation" and y[0] in (Q(7,8),-Q(11,16))
              or dom=="damped-rotation" and y==[Q(7,8),-Q(3,4)]
                   and C["omega"] in (Q(1,4),Q(5,2),Q(16),Q(2**16))
              or dom=="nonnormal" and y==[Q(7,8),Q(1,8)]
              or dom in ("forced-relaxation","mixed-scales"))
        if keep:out.append(C)
    return out

def intended_step(M,C):
    A,b,pi=M["A"],M["b"],M["pi"];s=len(b);d=len(C["y0"])
    F=[[ZZ]*d for _ in range(s)]
    if C["domain"]=="forced-relaxation":
        a=sq(C["a"])
        f=S.Poly(3*a/4-S.Rational(1,2)+(-a/2+S.Rational(3,4))*t
                 +(3*a/8+S.Rational(3,4))*t*t+a*t**3/4,t)
        f=S.rem(f,pi)
        for i in range(s):F[i][0]=fq(f.nth(i))
    Z=[[int(i==j and k==l)-A[i][j]*C["J"][k][l]
         for j in range(s) for l in range(d)] for i in range(s) for k in range(d)]
    v=[int(i==0)*C["y0"][k]+B.sum0(A[i][j]*F[j][k] for j in range(s))
       for i in range(s) for k in range(d)]
    U=B.solve(Z,v);assert B.matvec(Z,U)==v
    rhs=[[B.dot(C["J"][k],U[i*d:(i+1)*d])+F[i][k] for k in range(d)] for i in range(s)]
    y=B.output(b,rhs,C["y0"])
    assert y==[B.sum0(U[i*d+k] for i in range(s)) for k in range(d)]
    return y

def ivdiff(y,ref):return B.sqnorm_iv_diff(y,ref)
def cmp(a,b):
    return "better" if a<b else "worse" if a>b else "tie"
def cmpiv(a,b,same):
    if same or a[0]==a[1]==b[0]==b[1]:return "tie"
    if a[1]<b[0]:return "better"
    if b[1]<a[0]:return "worse"
    return "unresolved"
def upperabs(v):return max(abs(v[0]),abs(v[1]))
def mag(x):return B.num_sqrt(x)
def ivmag(x):return mag((x[0]+x[1])/2)
def mid(v):return (v[0]+v[1])/2


def pade_values(m,n,z):
    def P(m,n,z):
        return B.sum0(fq(S.factorial(m+n-j)*S.factorial(m)/
                         (S.factorial(m+n)*S.factorial(m-j)*S.factorial(j)))*z**j
                      for j in range(m+1))
    return P(m,n,z),P(n,m,-z)

def width_power2(w):
    if not w:return None
    e=int(w.numerator.bit_length()-w.denominator.bit_length())
    if Q(2)**e<w:e+=1
    assert w<=Q(2)**e
    return e

def scalar_optima():
    result=[]
    for N in range(2,7):
        last=None
        for x in map(Q,["1/256","1/4","1","4","16","256",2**16,2**32]):
            pd,qd=pade_values(N,N,-x);pr,qr=pade_values(N,N+1,-x)
            E=B.exp_negative(x)
            dd=B.iv_add(B.iv_scale(qd,E),point(-pd))
            # The shared exact exponential gives a sharper denominator box.
            diff=B.iv_add(B.iv_scale(qd-qr,E),point(pr-pd))
            a=idiv(dd,diff)
            assert 1<a[0]<=a[1]<Q(2*N+1,N)
            if last is not None:assert last[1]<a[0]
            last=a
            result.append({"N":N,"x":str(x),"lambda_midpoint":float(mid(a)),
                           "enclosure_width_le_2_to":width_power2(a[1]-a[0])})
    return result

def main():
    ms=methods();cs=select_cases()
    ck=lambda C:(C["domain"],C["tag"])
    refs={ck(C):B.flow(C) for C in cs}
    exact={};metadata=[];counts=Counter();checks=Counter();failures=[];roundfails=[]
    native={};comps=defaultdict(Counter);ratios=defaultdict(list);mags=defaultdict(list)
    for M in ms:
        N,name,p=M["N"],M["name"],M["p"];s=N+1
        A,b,c=M["boxes"]
        metadata.append({"N":N,"name":name,"order":p,"lambda":str(M["lam"]),
                         "relative_max_grade_2N_plus_1":str(M["delta"]),"radius":mag(M["norm2"])/2,
                         "b_last":float(M["bs"]),
                         "min_weight_lower":float(min(v[0] for v in b)),
                         "max_abs_clock_upper":float(max(map(upperabs,c))),
                         "max_abs_A_upper":float(max(upperabs(aij) for row in A for aij in row)),
                         "min_clock_lower":float(min(v[0] for v in c)),
                         "max_coeff_box_width":float(max(v[1]-v[0] for v in
                            c+b+[aij for row in A for aij in row]))})
        for C in cs:
            exact[(N,name,*ck(C))]=intended_step(M,C);checks["intended-coordinate-solve"]+=1
        for q in B.FORMATS:
            counts["method-formats"]+=1
            try:
                with G.context(precision=q,round=G.RoundToNearest):
                    An=[[round_box(v) for v in row] for row in A]
                    bn=[round_box(v) for v in b];cn=[round_box(v) for v in c]
            except ArithmeticError:
                # Refine once; never choose a side of an unresolved interval.
                try:
                    A2,b2,c2=physical(M["pi"],M["A"],M["b"],2*BITS)
                    with G.context(precision=q,round=G.RoundToNearest):
                        An=[[round_box(v) for v in row] for row in A2]
                        bn=[round_box(v) for v in b2];cn=[round_box(v) for v in c2]
                except ArithmeticError:
                    roundfails.append([N,name,q]);counts["rounding-unresolved"]+=1;continue
            Aq=[list(map(Q,row)) for row in An];bq=list(map(Q,bn));cq=list(map(Q,cn))
            assert Aq[-1]==bq and all(v>0 for v in bq) and cq[-1]==1
            checks["certified-coefficient-slots"]+=s*s+2*s
            for C in cs:
                counts["native-attempted"]+=1
                key=(N,name,q,*ck(C));dom,band=C["domain"],C["band"]
                yint=exact[(N,name,*ck(C))];d=len(C["y0"]);n2=B.exact_n2(C["y0"])
                try:M0,v,Y,ystored=B.exact_step(Aq,bq,cq,C)
                except ArithmeticError:
                    failures.append([*key,"stored-singular"]);continue
                try:
                    with G.context(precision=q,round=G.RoundToNearest):
                        Cn=B.coeff_native(C)
                        Mn,vn=B.assemble(An,cn,Cn,True)
                        Yhat=B.solve(Mn,vn,True)
                        Fn=[B.rhs(Cn,t0,yi,True) for t0,yi in zip(cn,B.blocks(Yhat,d))]
                        by=B.output(bn,Fn,Cn["y0"])
                        sy=Yhat[-d:];my=[(a+b)/2 for a,b in zip(by,sy)]
                    assert all(G.is_finite(x) for x in Yhat+by+sy+my)
                except ArithmeticError:
                    failures.append([*key,"native-singular"]);continue
                Yq=list(map(Q,Yhat));by=list(map(Q,by));sy=list(map(Q,sy));my=list(map(Q,my))
                F=[B.rhs(C,t0,yi) for t0,yi in zip(cq,B.blocks(Yq,d))]
                r=[a-b for a,b in zip(B.matvec(M0,Yq),v)]
                rr=[Yq[i*d+k]-C["y0"][k]-B.sum0(Aq[i][j]*F[j][k] for j in range(s))
                    for i in range(s) for k in range(d)]
                assert r==rr
                ybm=B.output(bq,F,C["y0"])
                assert [a-b for a,b in zip(sy,ybm)]==r[-d:]
                es=[a-b for a,b in zip(sy,ystored)]
                ec=[a-b for a,b in zip(ystored,yint)]
                assert [a+b for a,b in zip(es,ec)]==[a-b for a,b in zip(sy,yint)]
                checks["exact-channel-and-stage-residual"]+=1
                R={
                    "coefficient":B.exact_n2(ec),
                    "stage-native":B.exact_n2(es),
                    "weighted-native":B.exact_n2(a-b for a,b in zip(by,ystored)),
                    "midpoint-native":B.exact_n2(a-b for a,b in zip(my,ystored)),
                    "B-residual":B.sum0(bq[i]*r[i*d+k]**2 for i in range(s) for k in range(d)),
                    "total-stage":ivdiff(sy,refs[ck(C)]),"stage-output":sy}
                native[key]=R
                counts["native-completed"]+=1
                for ch in ("coefficient","stage-native","weighted-native","B-residual"):
                    mags[(name,band,ch)].append(mag(R[ch]/n2))
                val=cmp(R["stage-native"],R["weighted-native"])
                comps[(name,"stage-v-weighted","all")][val]+=1
                if R["weighted-native"]:ratios[(name,"stage-v-weighted","all")].append(mag(R["stage-native"]/R["weighted-native"]))
            print("completed",N,name,q,flush=True)
    for N in range(2,7):
        for M in (M for M in ms if M["N"]==N and M["name"]!="lobatto"):
            name=M["name"]
            for C in cs:
                key=ck(C);dom,band=C["domain"],C["band"]
                yy=exact[(N,name,*key)];yb=exact[(N,"lobatto",*key)]
                ea,eb=ivdiff(yy,refs[key]),ivdiff(yb,refs[key])
                val=cmpiv(ea,eb,yy==yb)
                for group in ("all",band):
                    k=(name,"intended-truncation",group)
                    comps[k][val]+=1
                    if ivmag(eb):ratios[k].append(ivmag(ea)/ivmag(eb))
                for q in B.FORMATS:
                    a=native.get((N,name,q,*key));b=native.get((N,"lobatto",q,*key))
                    if a is None or b is None:continue
                    for ch in ("coefficient","stage-native","weighted-native","midpoint-native","B-residual","total-stage"):
                        if ch=="total-stage":
                            val=cmpiv(a[ch],b[ch],a["stage-output"]==b["stage-output"])
                            ra,rb=ivmag(a[ch]),ivmag(b[ch])
                        else:
                            val=cmp(a[ch],b[ch]);ra,rb=mag(a[ch]),mag(b[ch])
                        for group in ("all",band,str(q)):
                            k=(name,ch,group);comps[k][val]+=1
                            if rb:ratios[k].append(ra/rb)
    # Independent exact-flow comparisons of the pointwise scalar theorem.
    for N in range(2,7):
        for C in cs:
            if C["domain"]!="relaxation":continue
            key=ck(C);ref=refs[key]
            base=ivdiff(exact[(N,"lobatto",*key)],ref)
            for name in ("exterior-16","exterior-65536"):
                err=ivdiff(exact[(N,name,*key)],ref)
                assert base[1]<err[0]
                checks["exterior-scalar-strict"]+=1
            err=ivdiff(exact[(N,"negative",*key)],ref)
            base=ivdiff(exact[(N,"radau-higher-control",*key)],ref)
            assert base[1]<err[0]
            checks["negative-scalar-strict"]+=1
    optima=scalar_optima();checks["scalar-optimal-parameter-enclosures"]=len(optima)
    results={
        "scalar_optima":optima,
        "methods":metadata,"case_counts":dict(Counter(C["domain"] for C in cs)),
        "counts":dict(counts),"checks":dict(checks),"rounding_unresolved":roundfails,"solve_failures":failures,
        "comparisons":[{"key":list(k),"counts":dict(sorted(v.items())),
                        "median_ratio":B.median(ratios[k])} for k,v in sorted(comps.items())],
        "magnitudes":[{"key":list(k),"median":B.median(v),"max":max(v),"count":len(v)}
                      for k,v in sorted(mags.items())]}
    detail=json.dumps(results,sort_keys=True,separators=(',',':'))
    if "--full" in sys.argv:print("DETAIL_JSON "+detail)
    compact={k:v for k,v in results.items() if k not in ("comparisons","magnitudes")}
    compact["detail_sha256"]=hashlib.sha256(detail.encode()).hexdigest()
    compact["comparisons"]=[x for x in results["comparisons"] if
        x["key"][-1]=="all" or x["key"][-1] in ("small","medium","stiff")
        and x["key"][1] in ("stage-native","intended-truncation","total-stage","B-residual")]
    print("RESULT_JSON "+json.dumps(compact,sort_keys=True,separators=(',',':')))
    print("PASS")
if __name__=="__main__":main()
