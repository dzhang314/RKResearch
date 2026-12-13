#!/usr/bin/env python3
"""Exact-rational one-step comparison with a Poisson-controlled rotation."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt, log2, sqrt
from statistics import mean, median
import sys

P = ((2,-1,0),(-1,2,-1),(0,-1,2))
PINV = tuple(tuple(F(k,4) for k in row) for row in ((3,2,1),(2,4,2),(1,2,3)))
a = (1,0,-1)
y0, zero = (F(1),F(0)), (F(0),F(0))
METHODS = (
    ("RK4", ((),(F(1,2),),(0,F(1,2)),(0,0,1)), (F(1,6),F(1,3),F(1,3),F(1,6))),
    ("3/8", ((),(F(1,3),),(F(-1,3),1),(1,-1,1)), (F(1,8),F(3,8),F(3,8),F(1,8))),
)
STEPS = (F(1,4),F(1,2),F(1))
SCALE = 10**40


def need(check, why):
    if not check:
        raise ValueError(why)


def plus(x,y): return tuple(u+v for u,v in zip(x,y))
def mul(k,y): return tuple(k*v for v in y)
def sub(x,y): return plus(x,mul(-1,y))
def dot(x,y): return sum(u*v for u,v in zip(x,y))
def J(y): return (-y[1],y[0])
def sq(x): return dot(x,x)
def l1(x): return sum(map(abs,x))
def mv(B,x): return tuple(dot(row,x) for row in B)


def combo(coeff, vecs):
    need(len(coeff)==len(vecs),"stage shape")
    out = zero
    for t,v in zip(coeff,vecs):
        out = plus(out,mul(t,v))
    return out


def closure(t,y,beta,sigma,eta):
    w = (1+sq(y))/2 + beta*t
    q = plus(mul(w,a),mul((1+eta*y[1])/4,(1,2*sigma,1)))
    jac = mul(F(1,2),q)
    pq = mv(P,q)
    # A fixed operation count for CG, including when q=0.
    alpha = sq(q)/(dot(q,pq) or F(1))
    cg = mul(alpha,q)
    return w,q,jac,cg


def nominal(A,b,h,beta,sigma,eta):
    k,d = [],[]
    stats = Counter()
    for row in A:
        t = h*sum(row)
        y = plus(y0,mul(h,combo(row,k)))
        wy = mul(h,combo(row,d))
        w,q,jac,cg = closure(t,y,beta,sigma,eta)
        phi = mv(PINV,q)
        need(dot(a,phi)==dot(a,jac)==w,"exact/Jacobi readout")
        jerr,cerr = sub(jac,phi),sub(cg,phi)
        je,ce = dot(jerr,mv(P,jerr)),dot(cerr,mv(P,cerr))
        need(ce<=je,"CG should minimize energy on its search line")
        need(dot(q,sub(mv(P,cg),q))==0,"CG orthogonality")
        wrong_rate = dot(a,cg)-w
        stats["stage_pairs"]+=1
        stats["jacobi_nonzero_raw_residual"]+=mv(P,jac)!=q
        stats["cg_smaller_energy"]+=ce<je
        stats["cg_smaller_energy_wrong_readout"]+=ce<je and wrong_rate!=0
        k.append(mul(w,J(y)))
        # d/dε of (ω+ε(ω_CG−ω))J y, at ε=0:
        d.append(plus(mul(w,J(wy)),mul(dot(y,wy)+wrong_rate,J(y))))
    return plus(y0,mul(h,combo(b,k))),mul(h,combo(b,d)),stats


def solve(A,b,h,beta,sigma,eta,which):
    k=[]
    for row in A:
        y=plus(y0,mul(h,combo(row,k)))
        w,q,jac,cg=closure(h*sum(row),y,beta,sigma,eta)
        rate=dot(a,jac if which=="jac" else cg)
        k.append(mul(rate,J(y)))
    return plus(y0,mul(h,combo(b,k)))


def principal(A,b,beta,h):
    """Through degree five, using vector power series for the nominal stages."""
    slopes=[]
    for row in A:
        yc=[y0] + [combo(row,[ki[s] for ki in slopes]) for s in range(4)]
        wc=[sum(dot(yc[k],yc[n-k]) for k in range(n+1))/2 for n in range(5)]
        wc[0]+=F(1,2)
        wc[1]+=beta*sum(row)
        slopes.append([combo(wc[:n+1],[J(yc[n-k]) for k in range(n+1)]) for n in range(5)])
    rk=[y0]+[combo(b,[k[n] for k in slopes]) for n in range(5)]
    phases=[y0,(0,1),(-1,0),(0,-1)]
    exact=[combo([F(beta,2)**s/(factorial(n-2*s)*factorial(s)) for s in range(n//2+1)],
                 [phases[(n-s)%4] for s in range(n//2+1)]) for n in range(6)]
    need(rk[:5]==exact[:5],"principal polynomial calculation")
    return mul(h**5,sub(rk[5],exact[5]))


def flow(beta,h):
    theta=h+beta*h*h/2
    z=y0
    v=y0
    for k in range(1,39):
        v=mul(theta/k,J(v))
        z=plus(z,v)
    return z,abs(theta)**39/factorial(39)


def sign(x): return (x>0)-(x<0)


def cmp_square_points(a0,a1,center,rad):
    gap=sq(sub(a0,center))-sq(sub(a1,center))
    m=2*rad*l1(sub(a0,a1))
    need(abs(gap)>m or a0==a1,"uncertified true-flow ordering")
    return sign(gap)


def root_interval(q):
    if q==0: return (F(0),F(0))
    i=isqrt(q.numerator*SCALE*SCALE//q.denominator)
    x=F(i,SCALE)
    return (x,x if x*x==q else F(i+1,SCALE))


def prediction(e,d,kind,oracle_radius=F(0)):
    if kind=="signed":
        v=plus(e,d)
        los,his=root_interval(sq(v))
        return (max(F(0),los-oracle_radius),his+oracle_radius), float(sq(v))
    if kind=="inner":
        return root_interval(sq(d)),float(sq(d))
    elo,ehi=root_interval(sq(e))
    elo,ehi=max(F(0),elo-oracle_radius),ehi+oracle_radius
    if kind=="nominal":
        return (elo,ehi),float(sq(e))
    dlo,dhi=root_interval(sq(d))
    if kind=="rss":
        return (root_interval(elo**2+dlo**2)[0],root_interval(ehi**2+dhi**2)[1]),float(sq(e)+sq(d))
    if kind=="triangle":
        return (elo+dlo,ehi+dhi),(sqrt(sq(e))+sqrt(sq(d)))**2
    raise ValueError(kind)


def pred_sign(x,e,d,kind,oracle_radius=F(0)):
    # x: paired norm enclosures; corresponding exact center-vector data e,d.
    (lo,hi),(l2,h2)=x
    if lo>h2: return 1
    if hi<l2: return -1
    if kind=="signed" and plus(e[0],d[0])==plus(e[1],d[1]): return 0
    if oracle_radius==0 and kind in ("signed","inner","nominal","rss"):
        e2=[sq(v) for v in e]
        d2=[sq(v) for v in d]
        option={"signed":sq(plus(e[0],d[0]))-sq(plus(e[1],d[1])),
                "inner":d2[0]-d2[1],"nominal":e2[0]-e2[1],
                "rss":(e2[0]+d2[0])-(e2[1]+d2[1])}
        need(option[kind]==0,"unresolved rational prediction comparison")
        return 0
    if (e[0]==e[1] or (not oracle_radius and sq(e[0])==sq(e[1]))) and sq(d[0])==sq(d[1]):
        return 0
    if kind=="triangle" and not oracle_radius and sorted((sq(e[0]),sq(d[0])))==sorted((sq(e[1]),sq(d[1]))):
        return 0
    return None


def head():
    need(mv(P,a)==(2,0,-2),"Poisson readout eigenvector")
    for i in range(3):
        x=tuple(F(j==i) for j in range(3))
        need(mv(P,mv(PINV,x))==x,"Bad inverse")
    for sigma,rate,jenergy,cenergy in (
        (-1,F(19,21),F(1,16),F(17,336)), (1,F(19,17),F(5,16),F(81,272)),
    ):
        w,q,jac,cg=closure(F(0),y0,0,sigma,0)
        exact=mv(PINV,q)
        errj,errc=sub(jac,exact),sub(cg,exact)
        need(w==dot(a,jac)==1 and dot(a,cg)==rate, "analytic readout control")
        need(dot(errj,mv(P,errj))==jenergy and dot(errc,mv(P,errc))==cenergy,
             "analytic inner energy control")


def main(rows=False):
    head()
    counts=defaultdict(Counter)
    errors=defaultdict(list)
    reps={}
    stats=Counter()
    signed_details=defaultdict(Counter)
    maxr=F(0)

    for h,(beta,sigma,eta) in product(STEPS,product((-1,0,1),(-1,1),(-1,1))):
        center,rad=flow(beta,h)
        maxr=max(maxr,rad)
        tab=[]
        for label,A,b in METHODS:
            u,d1,st=nominal(A,b,h,beta,sigma,eta)
            stats.update(st)
            need(solve(A,b,h,beta,sigma,eta,"jac")==u, "fixed linear solver changed method output")
            v=solve(A,b,h,beta,sigma,eta,"cg")
            t,t5=sub(u,center),principal(A,b,beta,h)
            d=sub(v,u)
            c=2*dot(t,d)
            c_bound=2*rad*l1(d)
            need(abs(c)>c_bound or d==zero, "unresolved cross-term sign")
            need(sq(sub(v,center))==sq(t)+sq(d)+c,"signed decomposition")
            signed_details[h]["cross_negative"]+=c<0
            signed_details[h]["cross_positive"]+=c>0
            signed_details[h]["cross_zero"]+=c==0
            if sq(d):
                errors[h,"tangent_relative"].append(sqrt(sq(sub(d,d1))/sq(d)))
            if sq(t):
                errors[h,"principal_relative"].append(sqrt(sq(sub(t,t5))/sq(t)))
            tab.append((u,v,t,t5,d,d1,c))
        u,v,t,t5,d,d1,c = map(list,zip(*tab))
        actual=cmp_square_points(*v,center,rad)
        if not actual:
            counts[h,"outcome"]["same"]+=1
            continue
        counts[h,"outcome"]["RK4" if actual<0 else "3/8"]+=1
        true_mags=[sq(sub(vi,center)) for vi in v]
        need(min(true_mags)>rad**2,"actual logs must not be singular")
        log_truth=(log2(true_mags[0])-log2(true_mags[1]))/2
        predictors={"primary": (t5,d1,F(0),("signed","rss","triangle","inner","nominal")),
                    "exact-truncation": (t,d1,rad,("signed","rss","triangle")),
                    "exact-components": (t,d,rad,("rss","triangle"))}
        for family,(ex,dx,r,metrics) in predictors.items():
            for name in metrics:
                q=[prediction(ek,dk,name,r) for ek,dk in zip(ex,dx)]
                pred,mag=zip(*q)
                g=pred_sign(pred,ex,dx,name,r)
                counts[h,f"{family}:{name}"][
                    "unresolved" if g is None else "tie" if g==0 else "correct" if g==actual else "wrong"]+=1
                if min(mag)>0:
                    errors[h,f"{family}:{name}"].append(abs((log2(mag[0])-log2(mag[1]))/2-log_truth))
                if rows and family=="primary" and name=="signed" and g!=actual:
                    print("miss",h,beta,sigma,eta,"predicted",g,"actual",actual)
                if family=="exact-components" and name=="rss" and g!=actual:
                    reps[h,beta,sigma,eta]=(tab,g,actual)
        if rows:
            print("row",h,beta,sigma,eta,actual,"trunc",[f"{sqrt(sq(z)):.9g}" for z in t],
                  "inner",[f"{sqrt(sq(z)):.9g}" for z in d],
                  "cross",[f"{float(z):.9g}" for z in c],"total",[f"{sqrt(z):.9g}" for z in true_mags])

    print("CG versus fixed-linear Jacobi, identical held exact stage forcing:",dict(sorted(stats.items())))
    print(f"36 matched RK4-vs-3/8 steps, 12 settings per h. Maximum true-flow radius: {float(maxr):.6g}")
    print("Counts in prediction columns: correct, wrong, tie, unresolved; MAE in log2 error-ratio.")
    keys=("primary:signed","primary:rss","primary:triangle","primary:inner","primary:nominal",
          "exact-truncation:signed","exact-truncation:rss","exact-truncation:triangle",
          "exact-components:rss","exact-components:triangle")
    for h in (*STEPS,None):
        hs=(h,) if h is not None else STEPS
        outcome=sum((counts[j,"outcome"] for j in hs),Counter())
        cross=sum((signed_details[j] for j in hs),Counter())
        print("h=",h or "pooled","true winners",dict(sorted(outcome.items())),"cross",dict(sorted(cross.items())))
        for k in keys:
            c=sum((counts[j,k] for j in hs),Counter())
            obs=[o for j in hs for o in errors[j,k]]
            print(" ",k,tuple(c[key] for key in ("correct","wrong","tie","unresolved")),
                  len(obs), f"{mean(obs):.6g}" if obs else "n/a")
        for k in ("tangent_relative","principal_relative"):
            v=[o for j in hs for o in errors[j,k]]
            print(" ",k,"median",f"{median(v):.6g}","max",f"{max(v):.6g}")
    print("True ranking differs from exact-component RSS at",len(reps),"settings.")
    if reps:
        key=next(iter(reps))
        tab,g,act=reps[key]
        print("first RSS flip h,beta,sigma,eta",key,"RSS winner sign",g,"actual sign",act)
        for (label,*_),(_,v,t,t5,d,d1,c) in zip(METHODS,tab):
            print(" ",label,"tau",f"{sqrt(sq(t)):.9g}","delta",f"{sqrt(sq(d)):.9g}",
                  "cross",f"{float(c):.9g}","RSS",f"{sqrt(sq(t)+sq(d)):.9g}","total",f"{sqrt(sq(plus(t,d))):.9g}")


if __name__=="__main__":
    need(sys.argv[1:] in ([],["--rows"]), "usage: pilot.py [--rows]")
    main("--rows" in sys.argv)
