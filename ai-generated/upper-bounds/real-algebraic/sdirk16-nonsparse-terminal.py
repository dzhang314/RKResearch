#!/usr/bin/env python3
"""Endpoint reduction when the nonzero-mean kernel is a single nonfirst clock."""
from math import isqrt
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
prior=run_path(str(base/"sdirk16-weak-mean-terminal.py"))
Ball,phi,peval,penul,fresh_last_penul,narrow,br,opposite,sqrt2=[
    prior[k]for k in ("Ball","phi","peval","penul","fresh_last_penul","narrow",
                      "br","opposite","sqrt2")]
zero,one=Ball.fromval(0),Ball.fromval(1)

def sep(t):
    assert not t.contains0()
    return t

def brackets(f,ns,bits=56):
    vals=[]
    for n in ns:
        t=narrow(f,br(n,9),bits)
        opposite(f,Ball(t.lo),Ball(t.hi))
        vals.append(t)
    assert all(x.hi<y.lo for x,y in zip(vals,vals[1:]))
    return vals

ts=brackets(lambda T:peval(phi(T),one),[4781754831,5657381208],112)
old,fresh=[],[]
for i,(T,ns) in enumerate(zip([one]+ts,[
  [-121053559,1936169338,4733128539,5633751389],
  [-4061635892,3612689689,5639042021],
  [-3163580610,3921600238,4873001789],
])):
    r=phi(T)
    sep(r[-1])
    if i:
        # The terminal is an exact root of phi(T)(1).
        q=[r[-1]]
        for u in r[-2:0:-1]:q.append(u+q[-1])
        assert (r[0]+q[-1]).contains0()
        r=q[::-1]
        old.append((T,T))
    bs=brackets(lambda x:peval(r,x),ns)
    assert len(bs)==len(r)-1
    for b in bs:
        for x in (one,T):sep(b-x)
    (fresh if i else old).extend((b,T)for b in bs)

def quad(f):
    c=f(zero)
    a=(f(one)+f(-one))/2-c
    b=(f(one)-f(-one))/2
    sep(a)
    disc=b*b-4*a*c
    assert disc.lo>0
    d=Ball(isqrt(disc.lo*Ball.unit),isqrt(disc.hi*Ball.unit)+1)
    r=((-b-d)/(2*a),(-b+d)/(2*a))
    sep(r[0]-r[1])
    return r

roots2=(2-sqrt2,2+sqrt2)
assert len(old)==len(fresh)==6
for b,T in old+fresh:
    for a in roots2:
        sep(a-b);sep(a-T)
    # Guards in the optional first-two-row consequence.
    for x in (b,b-3,3*b-1):sep(x)

count=0
for b,T in old:
    ps=quad(lambda p:penul(one,b,T,p))
    for p in ps:
        for a in (one,b,T)+roots2:sep(p-a)
    count+=1+len(ps)  # the other of the two labelled sites is allowed
for b,T in fresh:
    p=fresh_last_penul(one,b,T)
    for a in roots2:sep(p-a)
    count+=3  # either labelled site or the single nonlabelled target
assert count==36
print("Nonsparse nonzero-mean chart: 12 (b,T) fibers and at most 36 (b,T,tau) fibers.")
print("Neither endpoint can equal the kernel clock when it is the second old label.")
