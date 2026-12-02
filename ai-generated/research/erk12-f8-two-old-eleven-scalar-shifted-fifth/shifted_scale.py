"""Local-moment reduction for the physical scale after both actual fifth r gates."""
from shifted_mesh import *
from shifted_fifth import matrix,solve

def covectors(F,s,u,t,r,rat):
    _,_,nd,_,_,_,_=ar(F);o,z=F(1),F(0)
    ys=[o,s,u,t,r]
    ad=[nd(v for j,v in enumerate(ys)if j!=i)for i in range(5)]
    M=[[v-a*w for v,w in zip(c,ad[0])]+[z]for a,c in zip(rat,ad[1:])]
    M.append(nd(ys))
    nu=[(-1)**k*det([v[:k]+v[k+1:]for v in M])for k in range(6)]
    return nu

def pquint(F,s,u,t,r,rat):
    nu=covectors(F,s,u,t,r,rat)
    g=[-1,20,-120,300,-330,132]
    return [gv*n for gv,n in zip(g,nu)],nu
def phys(F,p,nu):
    o=F(1)
    A=[[-o/((i+j+2)*(i+j+3))for j in range(5)]for i in range(5)]
    W=solve(A,[p**i*nu[i]for i in range(5)])
    return [v/W[-1]for v in W]
