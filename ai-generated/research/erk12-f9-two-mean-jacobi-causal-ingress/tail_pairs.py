"""Independent original two-receiver scalar gate on the fixed exact ingress."""
from gate import xraw,la,Kvals,Pval,jetball,ab,za,Ts,v,cb
assert not cb(v[4]).contains(0)
G=[]
for i,x in enumerate(xraw):
    D=Pval(jetball(xraw[:i]+xraw[i+1:]),x)
    G.append(la[i]*Kvals[i]*D)
M=[]
for i in range(2,8):
    for j in range(2,8):
        if j==i:continue
        c,a=Ts[i],Ts[j]
        u=(xraw[i]-za)*G[j]*a**3
        w=(xraw[j]-za)*G[i]*c**2*(3*a-2*c)
        e=u-w
        assert not e.contains(0)
        M.append(abs(e)/(abs(u)+abs(w)))
assert len(M)==30 and min(M)>ab(".002")
print("All 30 exact terminal receiver pairs fail on the fixed ingress (relative gate margin > .002)")
