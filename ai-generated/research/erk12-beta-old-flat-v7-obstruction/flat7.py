"""Independent original old-bank normalized flat size-seven contrasts."""
from x_fibre import *
from physical import families,n

def replay():
    G=shape(A0,list(families(7)))
    assert all(dot(BB,g)==Q(1,n(t))for t,g in G.items()if n(t)<=6)
    bush=((),)*6;qb=dot(BB,G[bush]);assert qb==Q(31,216)
    fl=[t for t in G if n(t)==7 and all(n(u)<=4 for u in t)]
    bad={t:dot(BB,G[t])-qb for t in fl if dot(BB,G[t])!=qb}
    assert len(bad)==15
    t=((),(),(),((),()))
    assert t in fl and n(t)==7
    assert dot(BB,G[t])==Q(13,90) and bad[t]==Q(1,1080)
    print('Literal all 37 old order-six conditions and',len(fl),'size-seven pure-child candidates.')
    print('15 original pure-child contrasts nonzero; fixed witness tree reads 13/90, bush 31/216, contrast 1/1080.')

if __name__=='__main__':replay()
