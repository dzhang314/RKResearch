"""Actual old zero-cubic, two raw contrasts with a matched final distinct clock."""
from final_verify import p,s,tail,ck as eq,Z as z,O as o,aQ
from flint import arb,arb_mat
from itertools import product,combinations
from deficient_core import ev
a=tail[-1]/p
chi=aQ(1,30)
FA=lambda y:y**3/3-y*y/2
FB=lambda y:y**4/4-y**3/3
M=(FB(s)-a*FA(s))-chi*(FB(o)-a*FA(o))
assert 0 not in M
A=(a/2)*(FA(s)-chi*FA(o))/M
ds=s*((s-a)*A-a/2)
D=[a*a-a*s,4*a*a*s+2*a*a-12*a*s+2*a+4*s,-4*a*(s-1)]
P=[d*x+y for d,x,y in zip([ds]*3,D,[z,s*s*(a-1)*(2*a*s-3*a),s*s*(a-1)*(-6*a+4*s)])]
rad=P[1]*P[1]-4*P[0]*P[2]
assert rad>0 and 0 not in P[2]
dp=(-P[1]+rad.sqrt())/(2*P[2])
assert abs(dp)>aQ(".41") and abs(ds)>aQ(".11")
ep=a*(dp+o/2)-o/3
fp=-a/2*(dp+o/2)
E=((1-s)*2*a/3+(s-a)*ep/dp)/(1-a)
F=(s-a)*fp/(dp*(1-a))
b=(s**3/3-a*s*s/2-(a-E)*ds)/(1-a)
eq((-a/2-F)*ds+(dp+a/2)*b,a*s*s/4)
da=-a*a/2
y0=[z,a,o,s,o,s];d0=[z,da,dp,ds,-dp,-ds]
AA=(dp+o/2)/a
B=(s*s/2+ds-b)/a
G=[[],[a],[o-AA,AA],[s-B-b,B,b]]
features=[[o]*5,y0[:5],[y*y for y in y0[:5]],d0[:5]]
U=arb_mat([v[:4]for v in features])
assert 0 not in U.det()
def dot(v,w):
    return sum((a*b for a,b in zip(v,w)),z)
def solve(A,v):
    return [w[0]for w in A.solve(arb_mat([[x]for x in v])).tolist()]
def ef(v,i):
    y=y0[i]
    return dot(v,[x*x for x in y0])-y**3/3,dot(v,d0)
ep,fp=ef(G[2],2)
G.append(solve(U,[o,o/2-dp,o/3-ep,-fp]))
es,fs=ef(G[3],3)
old=solve(U,[s,s*s/2-ds,s**3/3-es,-fs])+[z]
new=solve(U,[-u[4]for u in features])+[o]
P3=[y**3 for y in y0];Yd=[y*d for y,d in zip(y0,d0)]
def gh(R,y):
    return dot(R,P3)-y**4/4,dot(R,Yd)
gp,hp=[(x+y)/2 for x,y in zip(gh(G[2],o),gh(G[4],o))]
gs,hs=[(x+y)/2 for x,y in zip(gh(G[3],s),gh(old,s))]
gg,hg=dot(new,P3)/2,dot(new,Yd)/2
den=gp*hg-hp*gg
assert 0 not in den and 0 not in gp and 0 not in gs
kap=-(gp*hs-hp*gs)/den
G.append([x+kap*y for x,y in zip(old,new)])
assert 0 not in kap
assert 0 not in (a-1)*(a-s)
for y,v,d in zip(y0,G,d0):
    eq(sum(v,z),y)
    eq(dot(v,y0)-y*y/2,d)
for i,y in enumerate(y0):
    e,f=ef(G[i],i)
    ee=((1-y)*2*a/3+(y-a)*ep/dp)/(1-a)
    ff=(y-a)*fp/(dp*(1-a))
    eq(e,ee*d0[i]);eq(f,ff*d0[i])
eq(gs+kap*gg,chi*gp)
eq(gp*(hs+kap*hg),hp*(gs+kap*gg))
wp=-(a/2)*FA(o)+A*(FB(o)-a*FA(o))
assert 0 not in wp
eq(-(a/2)*FA(s)+A*(FB(s)-a*FA(s)),chi*wp)
old_modes=[gh(row,y)for row,y in zip(G,y0)]
eta=hp/gp
dl=[q0-eta*q1 for q1,q0 in old_modes]
DM=arb_mat([[d0[i],y0[i]*d0[i],dl[i]]for i in (1,2,3)]).det()
assert abs(DM)>aQ(".004")
print("actual final old a, d_p, d_s, s1←p1, s2←p2",*(x.str(14,radius=False)for x in [a,dp,ds,b,kap]))
print("true cubic contrast rank 2, fourth rank 3; genuine quartic ratio χ=1/30")
