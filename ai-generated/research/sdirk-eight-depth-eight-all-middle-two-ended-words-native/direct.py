"""Literal paid word recursion versus a reflected monomial integral; standard library only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial

def raw(g, t):
    return g*g*(3*t-2*g), 4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)

@lru_cache(None)
def rooted(word, n):
    if not word:
        return Q(1,n)
    (kind,x), *tail = word
    tail = tuple(tail)
    raised = rooted(tail,n+1)
    return (raised/n if kind == 'N' else raised)-x*rooted(tail,n)

def physical_model(g,t,u,w):
    n = (('N',g),)
    a,e = raw(g,t)
    A,E = raw(g,u)
    left = ((a,n+(('C',g+t),)),(-e,n+n))
    right = ((-A,(('C',1-g-u),)+n),(-E,n+n))
    return sum(c*d*rooted(l+w+r,1) for c,l in left for d,r in right)

def polynomial(g,x):
    # Published P_x; do not construct it from the two word coefficients.
    return [g*g*x*x*(x-1),-g*x*(2*x-1)*(x-2),Q((x-1)**2*(x-2),2)]

def integral(g,u,v,word):
    f = polynomial(g,u)
    for k in word:
        if k == 'I':
            continue
        h = [0]*(len(f)+1)
        for i,a in enumerate(f):
            if k == 'N':
                h[i] -= g*a
                h[i+1] += Q(a,i+1)
            else:
                h[i+1] += a
        f = h
    return sum(Q(x*y*factorial(i)*factorial(j),factorial(i+j+1))
               for i,x in enumerate(f) for j,y in enumerate(polynomial(g,v)))

def main():
    words = list(product('NCI',repeat=3))
    count = 0
    for g in range(-6,8):
        rooted.cache_clear()
        enc = {w:tuple((k,g if k=='N' else 0) for k in w if k!='I') for w in words}
        for u,v in product(range(-1,3),repeat=2):
            for w in words:
                assert physical_model(g,g*u,g*v,enc[w]) == g**6*integral(g,u,v,w)
                count += 1
    assert count == 6048
    print('6048 exact full-grid physical/raw versus reflected monomial integrals; all 27 (N,C,I) words, degrees at most (13,3,3) in (g,u,v), including g=0')
    flags = list(product([False,True],repeat=3))
    for m in (3,4,5):
        assert sum(not a[m-3] for a in flags) == 4
    pairs = [(a,r) for a,r in product(range(1,8), repeat=2) if a+r<=8 and a!=2 and r!=2]
    full = [((a,r),[m for m in (3,4,5) if a<=m<=8-r]) for a,r in pairs]
    terminal = [ar for ar,ms in full if not ms]
    assert set(terminal)=={(1,6),(1,7),(6,1),(7,1)}
    print('each of the three middle placements has exactly four masks; empty middle intervals:',terminal)
    print('shared-spine placement census:',len(full),'height pairs;',sum(len(ms) for _,ms in full),'middle placements')

if __name__ == '__main__':
    main()
