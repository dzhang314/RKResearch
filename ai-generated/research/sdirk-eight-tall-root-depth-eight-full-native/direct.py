"""Independent standard-library expansion into actual nonplanar rooted trees."""
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
P=[8,-336,4480,-22848,40320,-13440]
M=[1,-42,630,-4200,12600,-15120,5040]
L=[1,-56,1176,-11760,58800,-141120,141120,-40320]
ell={(1,2):8,(1,3):0,(1,4):-8,(1,5):-16,(2,3):0,(2,4):-4,(2,5):-8,(3,4):0,(3,5):0,(4,5):8}
def val(p,x):return sum(a*x**i for i,a in enumerate(p))
@lru_cache(None)
def size(t):return 1+sum(map(size,t))
@lru_cache(None)
def factorial(t):return size(t)*prod(map(factorial,t))
def read(g,marks,length):
    # Each ordinary operator creates one true unnormalized tree, with coefficient one.
    # For a clock mark the new leaf is attached to the same root. For A it is a new root.
    trees={():Q(1)}
    for i in range(length):
        nxt={}
        for t,v in trees.items():
            if i in marks:grown=tuple(sorted(((),*t)));s=marks[i]
            else:grown=(t,);s=g
            nxt[grown]=nxt.get(grown,0)+v
            nxt[t]=nxt.get(t,0)-s*v
        trees=nxt
    return sum(v/factorial(t) for t,v in trees.items())
def test():
    sums=[0,0,0,0]
    for g in map(Q,range(-3,5)):
        l,m,p=(val(v,g) for v in [L,M,P]);alpha=lambda k:g+k*(1-2*g)/6
        assert 40320*read(g,{},7)==l and 5040*read(g,{},6)==m
        sums[0]+=2
        for r in range(7):
            for z in (Q(-1,3),Q(4,5)):
                assert 241920*read(g,{r:z},7)==8*(6*alpha(r)-6*z)*m+(6-2*r)*l
                sums[1]+=1
        for (r,t),v in ell.items():
            assert 40320*36*read(g,{r:alpha(r),t:alpha(t)},7)==r*(6-t)*p+v*l
            sums[2]+=1
    a=[-1715,48104,-430416,1501920,-1940400,665280]
    b=[1716,-72072,1032976,-6346368,17115840,-18184320,5322240]
    c=[181426994,784194712,-28693981008,79469957280,-28892367840]
    d=[-22588435,223250349,4432380750,-62743327500,231290010000,-281748423600,86677103520]
    for g in map(Q,range(-6,7)):
        assert val(a,g)*val(L,g)+val(b,g)*val(M,g)==1
        assert val(c,g)*val(L,g)+val(d,g)*val(P,g)==719514
        sums[3]+=2
    intervals=[(47,48),(70,71),(106,107),(169,170),(298,299),(639,640),(2169,2170)]
    assert all(val(L,Q(x,1000))*val(L,Q(y,1000))<0 for x,y in intervals)
    print('independent rooted-tree readings (tall, single, double):',*sums[:3])
    print('integer Bezout cross-checks:',sums[3])
    print('seventh tall polynomial: seven disjoint positive sign brackets / 1000:',intervals)
if __name__=='__main__':test()
