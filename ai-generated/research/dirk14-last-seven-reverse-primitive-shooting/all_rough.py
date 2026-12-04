from inverse import *

def divided_hull():
 K=pcompose(T.T4,1-X);F=pcompose(T.F,1-X);L=pcompose(T.L,1-X);G=pcompose(T.G,1-X);a=K(Z)/nz(T.last[2])
 old=[O-t for t in T.g.xr+[T.x1,T.x2]];genuine=[O-t for t in T.newMid+list(T.tri)]
 hull7=trim(G,hull(old));hull7=hull7*(O/nz(hull7[hull7.degree()]))
 q6=hull(genuine)
 for b in (hull7-X*q6).coeffs():vanish(b)
 hnum=trim(L*K-a*F,X);target=trim(L*K.integral(),X)
 cols=[F,hnum,X*hnum,X**2*hnum]
 rest=[divmod(p,q6)[1]for p in cols];goal=divmod(target,q6)[1];rr=(2,3,4,5)
 A4=M([[p[i]for p in rest]for i in rr]);nz(A4.det())
 cf=sole(A4,[goal[i]for i in rr]);res=goal-sum((z*p for z,p in zip(cf,rest)),P([]))
 for i in rr:vanish(res[i])
 # Normalize away the projective scale of L.
 r0,r1=[res[i]/nz(T.L[3])for i in (0,1)]
 return A4.det(),r0,r1
if __name__=='__main__':print([x.str(12)for x in divided_hull()])
