"""Arb audit of all physical reads on one eleven-row later-repeat branch."""
from itertools import combinations
from later import ingress
from chart import B, D, Mx, ctx, dp, fit, guard, hull, nz, qb, rat
ctx.dps=150
def probe():
    sg=(-1,-1,-1,-1,-1)
    ys,hs,U,RP,C,f,d,M,t,t2,data=ingress(rat(1,2),D(B('-1/3')),D(B('-1/12')),sg)
    R,G,H,A,P,Q,Clo,Rlo,lam,v,w,hv,hw=data
    A0=[row.copy() for row in A]
    def cand(t3,sgn):
        guard(U(t3));guard(M(t3));guard(t3-t);guard(t3-t2)
        def eq(h):
            e=d(t3)*h+f(t3)
            V=C(t3)*h+f.J()(t3)
            K=RP(t3)*h/U(t3)-f.J().J()(t3)
            return ((t3-t2)*e+V)*K+(t3-t2)*V*V
        ec,ep,em=[eq(D(a)) for a in [0,1,-1]]
        h3=qb((ep+em-2*ec)/2,(ep-em)/2,ec,sgn)
        guard(h3)
        assert 0 in eq(h3).v
        return h3
    t3=D(2);h3=cand(t3,-1)
    YY=[*R,v,w,t,t2,t3]
    gg=[*G,D(0),D(0),D(0),D(0),D(0)]
    hh=[*H,hv,hw,hs[-2],hs[-1],h3]
    A=[row+[D(0)]*5 for row in A0]
    ff=[[y**k for y in YY] for k in range(6)]+[gg,hh,[y*h for y,h in zip(YY,hh)],
        [y**6 for y in YY],[y**2*h for y,h in zip(YY,hh)],[y**3*h for y,h in zip(YY,hh)]]
    low=lambda y,g,h:[y,y*y/2,y**3/3+g,y**4/4+rat(3,2)*g+lam*h,
                       y**5/5+rat(9,5)*g+P(y)*h,y**6/6+2*g+Clo(y)*h,
                       g/2+h,Q(y)*h,Rlo(y)*h]
    def get(i,idx,resp):
        B0=Mx([[z.v for z in ff[k][:i+1]] for k in idx])
        nz(B0.det())
        return [D(t) for t in B0.solve(Mx([[resp[k].v] for k in idx]))]+[D(0)]*(10-i)
    for i in [6,7]:
        A.append(get(i,range(i+1),low(YY[i],gg[i],hh[i])))
    ix=list(range(2,8))
    D0,S0,T0=(
        fit([YY[i] for i in ix],[(dp(A[i],ff[j])-g0(YY[i],gg[i]))/hh[i] for i in ix])
        for j,g0 in [(9,lambda y,g:y**7/7+rat(15,7)*g),(10,lambda y,g:D(0)),(11,lambda y,g:D(0))]
    )
    L6=hull(ys[:6]);mu=U[1]
    Dhi,Shi,Thi=[(U*p-mu*L6*p[5]).cut(5) for p in (D0,S0,T0)]
    def actual(y,g,h):
        return low(y,g,h)+[y**7/7+rat(15,7)*g+h*Dhi(y)/U(y),h*Shi(y)/U(y),h*Thi(y)/U(y)]
    base=[0,1,2,3,4,5,9,6]
    mark=[7,8,10,11]
    for i in [8,9,10]:
        tar=actual(YY[i],gg[i],hh[i])
        for jj in combinations(mark,i-7):
            try:
                A.append(get(i,base+list(jj),tar))
                break
            except ValueError:pass
        else:raise ValueError("no physical row pivot")
    for i,row in enumerate(A):
        assert all(0 in (dp(row,feat)-val).v
                   for feat,val in zip(ff,actual(YY[i],gg[i],hh[i])))
        assert all(v.v.is_zero() for v in row[i+1:])
    assert 0 in A[9][9].v
    print("All 132 actual reverse tests on the eleven-row later-repeat branch.",
          "t1",t.v.str(20),"t2",t2.v.str(20),"h3",h3.v.str(20),flush=True)
    return YY,gg,hh,A
if __name__=="__main__": probe()
