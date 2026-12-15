"""Directed terminal gates for the sparse weak-mean SDIRK10 chart."""
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions are the certificate.")

base = Path(__file__).resolve().parent
h = run_path(str(base / "sdirk16-triple-port.py"))
h["triple"].setup()
from witness import Ball, replay_root, hull, integ, peval

_, v, w, p3, G, _, _ = replay_root(h["packet"] / "root.json")
p = hull([1-G*x for x in (v,w,p3)])
full_moments = [integ(p,j)/G**j for j in range(9)]
m = full_moments[:7]
D = [[m[j+i+1]/(j+1)-m[j+i] for j in range(5)] for i in (0,1)]
det = h["det"]

def phi(t):
    A = [[m[j+i+1]-t*m[j+i] for j in range(5)] for i in (0,1)] + D
    return [(-1)**j*det([row[:j]+row[j+1:] for row in A]) for j in range(5)]

def opposite(f, v, w):
    p, q = f(v), f(w)
    assert (p.lo > 0 and q.hi < 0) or (q.lo > 0 and p.hi < 0), (v,w,p,q)

def br(k, d):
    return h["decimal_interval"](k,k+1,d)

def narrow(f, box, bits):
    l,r=box.lo,box.hi
    def sign(n):
        v=f(Ball(n))
        return 1 if v.lo>0 else -1 if v.hi<0 else 0
    start=sign(l)
    assert start and sign(r)==-start
    while r-l > Ball.unit >> bits:
        for i in (2,1,3):
            t=l+(r-l)*i//4
            value=sign(t)
            if value:
                if value==start:l=t
                else:r=t
                break
        else:
            raise AssertionError((bits,Ball(l,r)))
    return Ball(l,r)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def defect_powers(Q,T):
    return [sum(c*(D[1][k+j]-T*D[0][k+j]) for k,c in enumerate(Q)) for j in range(3)]

def penul(a,b,T,P):
    tD=hull([a,b,P])
    rows=[[dot(m[i+j:],tD) for j in range(3)] for i in (0,1)]
    return det(rows+[defect_powers(hull([a,b]),T)])

def fresh_last_penul(a,b,T):
    N=[dot(m[j:],hull([a,b,T])) for j in range(4)]
    df=defect_powers(hull([a,b]),T)
    for i,j in ((0,1),(0,2),(1,2)):
        pden=N[i]*df[j]-N[j]*df[i]
        pnum=N[i+1]*df[j]-N[j+1]*df[i]
        if not pden.contains0():
            p=pnum/pden
            assert all(not (p-c).contains0() for c in (0,1,a,b,T))
            return p
    raise AssertionError((a,b,T))

q = isqrt(2*Ball.unit**2)
assert q*q < 2*Ball.unit**2 < (q+1)**2
sqrt2 = Ball(q,q+1)
terminal_old_fibers, terminal_fresh_fibers = [], []
terminal_old_fresh_penul_fibers = []
for label, a, terminals, root_ints in (
    ("minus", 2-sqrt2, (5427269322243462306839639,35495373224179490289761692),
        ((-294548491,20350905338,48715711876,56841437191),
         (26192609143,), (30462504461,54108789965,188719314885))),
    ("plus", 2+sqrt2, (5226937350037189179355086,7703466392448179692279089),
        ((-15454391946,12648203022,39408738569,55441709264),
         (-80287501879,9040972005,60086257954), (-122823839253,8010072230,53936905122))),
):
    ts = [narrow(lambda v: peval(phi(v),a),br(t,24),115) for t in terminals]
    for t in ts:
        opposite(lambda v: peval(phi(v),a),Ball(t.lo),Ball(t.hi))
        assert all(not (t-c).contains0() for c in (0,1,a))
    # Degree at most two; the disjoint sign changes certify both exact roots.
    assert not (ts[1]-ts[0]).contains0()
    count = 0
    fresh_fibers=[]
    old_fibers=[]
    for i, (T, rints) in enumerate(zip([a]+ts,root_ints)):
        r = phi(T)
        assert not r[4].contains0()
        assert all(not peval(r,c).contains0() for c in (0,1,T))
        if i:
            # Exact root a; synthetic division encloses the quotient coefficients.
            quo = [r[4]]
            for c in r[3:0:-1]:
                quo.append(c+a*quo[-1])
            a0,a1,a2,a3 = quo[::-1]
            if len(rints) == 1:
                disc = a1*a1*a2*a2-4*a3*a1**3-4*a0*a2**3-27*a0*a0*a3*a3+18*a0*a1*a2*a3
                assert disc.hi < 0
            r = quo[::-1]
            count += 1  # T may itself be the other missing old label.
        else:
            assert not peval(r,a).contains0()
        bs = [narrow(lambda v: peval(r,v),br(t,10),58) for t in rints]
        for b in bs:
            opposite(lambda v: peval(r,v),Ball(b.lo),Ball(b.hi))
            assert all(not (b-c).contains0() for c in (0,1,a,T))
        for u,v in zip(bs,bs[1:]):
            assert (v-u).lo > 0
        count += len(rints)
        if i:
            fresh_fibers.extend((b,T) for b in bs)
            old_fibers.append((T,T))
        else:
            old_fibers.extend((b,T) for b in bs)
    assert count == (10 if label=="minus" else 12)
    print(label, "missing-clock (a,b,T) triples at most", count)

    penboxes = (
        ((524893,634465),(356940,548789),(77080,566475),(72658,490797),(-642231,95725),(538947,2085915))
        if label=="minus" else
        ((513873,679050),(489214,598582),(324604,563306),(),(83987,601354),(-815334,536242))
    )
    terminal_old_fibers.extend((label,a,b,T) for b,T in old_fibers)
    assert len(old_fibers)==len(penboxes)==6
    tested = 0
    for (b,T),boxes in zip(old_fibers,penboxes):
        f = lambda p: penul(a,b,T,p)
        assert not f(Ball.fromval(1)).contains0()
        if not boxes:
            one = Ball.fromval(1)
            F0,F1,Fm = f(one*0),f(one),f(-one)
            A,B = (F1+Fm)/2-F0,(F1-Fm)/2
            assert not A.contains0() and (B*B-4*A*F0).hi < 0
        else:
            ps = [narrow(f,br(t,5),39) for t in boxes]
            assert (ps[1]-ps[0]).lo > 0
            for p in ps:
                opposite(f,Ball(p.lo),Ball(p.hi))
                assert all(not (p-c).contains0() for c in (0,1,a,b,T))
                terminal_old_fresh_penul_fibers.append((label,a,b,T,p))
                tested += 1
    assert tested == (12 if label=="minus" else 10)
    print(label, "old-terminal penultimate roots",tested)

    terminal_fresh_fibers.extend((label,a,b,T) for b,T in fresh_fibers)
    ps=[fresh_last_penul(a,b,T) for b,T in fresh_fibers]
    assert len(ps)==(4 if label=="minus" else 6)
    print(label, "fresh-terminal penultimate targets",len(ps))
