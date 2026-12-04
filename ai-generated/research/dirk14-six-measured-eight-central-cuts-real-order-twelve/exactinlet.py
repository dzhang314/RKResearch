"""The six-row inlet identities over Q(sqrt(5)), before interval arithmetic."""
from sympy import QQ, sqrt
def verify_inlet():
    K=QQ.algebraic_field(sqrt(5)); o=K.one; z=K.zero; d=K.unit; u=(5*o-d)/10
    assert u*u-u+o/5 == z
    c=[z,u,o-u,u,o,o]; h=[z,u**3/6,z,z,z,z]; f=[z,u*h[1]/2,(o+d)/1800,(o-d)/1800,-o/180,z]
    a=[[z],[u/2,u/2],[u/6,(5*o-7*u)/6,o/6],[(5*u-5*o)/(-30),(-15*u+10*o)/(-30),-5*(7*u-2*o)/(-30),-(u-o)/2],[o/6,-(-20*u+15*o)/6,-5*(u-o)/6,-5*(u-o)/2,z],[o/12,z,5*o/12,5*o/12,o/12,z]]
    dot=lambda v,w:sum((vj*wj for vj,wj in zip(v,w)),z)
    act=lambda v:[dot(r,v) for r in a]
    pp=lambda p,x:sum((v*x**j for j,v in enumerate(p)),z)
    integ=lambda p:[z]+[v/(j+1) for j,v in enumerate(p)]
    assert act([o]*6)==c
    assert act(c)==[x*x/2 for x in c]
    assert act([x*x for x in c])==[x**3/3+v for x,v in zip(c,h)]
    assert act(h)==f
    cx=act([x**3 for x in c]); dh=(cx[1]-u**4/4-3*f[1])/h[1]
    assert cx==[x**4/4+3*y+dh*v for x,y,v in zip(c,f,h)]
    ff=act(f); pa=ff[2]/f[2]; pb=ff[4]/f[4]; slope=(pa-pb)/(c[2]-c[4]); const=pb-slope*c[4]; sh=(ff[1]-f[1]*(const+slope*u))/h[1]
    assert ff==[v*(const+slope*x)+w*sh for x,v,w in zip(c,f,h)]
    n=[z,-o/5,6*o/5,-2*o,o]; es=[n,[z]+n,[z,-o/180,3*o/180,-2*o/180]]; qs=[[z],[z],[-o,o]]; bs=[[-18*o/5,18*o/5],[6*o/5,-36*o/5,6*o],[-o/2,3*o/2,-o]]
    for p,q,b in zip(es,qs,bs):
        pr=integ(p)
        front=[pp(p,x)+v*pp(q,x) for x,v in zip(c,f)]
        target=[pp(pr,x)+v*pp(b,x) for x,v in zip(c,f)]
        assert all(x-fs*h0/h[1]==z for row in (front,target) for fs in [row[1]] for x,h0 in zip(row,h))
    print('six original physical rows and all normalized forward targets: exact over Q(sqrt(5))')
if __name__=='__main__': verify_inlet()
