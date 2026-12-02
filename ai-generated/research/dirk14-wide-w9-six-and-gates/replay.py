#!/usr/bin/env python3
"""Genuine first-six rows and raw divided seventh and repeat interfaces."""
from frame import B,D,X,Z,I,ctx,d,dp,head,extension,deltas

def proof():
    ctx.dps=210
    r,u=d("1/2"),d("1/5")
    for z,h in (("33/50","1/50"),("16/25","1/50"),("33/50","1/40")):
        for sg in (-1,1):
            y,t,v=d(z),d(h),d("87/100")
            H=head(r,u,y,t,v,sg)
            assert H.Y[4] is y and H.h[4] is t
            assert H.Y[5] is v and [len(a)for a in H.A]==list(range(1,7))
            assert abs(H.P[2].v)>B(".01") and abs(H.Q[2].v)>B(".01")
            assert abs(H.S[3].v)>B("1")
            assert all(abs(q.v)>B(".001")for q in H.h[2:])
            assert all(abs((q-s).v)>B(".05")for i,q in enumerate(H.Y)for s in H.Y[:i])
            print("True first-six 60 reads with live quadratic P,Q and cubic new S:",z,h,sg)

    w,hw=d("3/5"),d("1/100")
    for sg in (-1,1):
        K=extension(r,u,d("33/50"),d("1/50"),d("87/100"),w,hw,sg)
        F,e,h,t,m,d0=deltas(K,w,hw)
        assert 0 not in m.v and 0 not in d0.v
        assert 0 in (t-K.full[6][-1]).v
        for x,y in zip(F,K.F[:3]):
            assert 0 in (m*x-y).v
        Fb,eb,hb,tb,mb,db=deltas(K,w,hw,True)
        assert 0 in (Fb[1]-w*Fb[0]).v
        n=K.full[-1];Y=K.all_y;H=K.all_h;G=K.all_g
        norm=K.tar(I,G[-1],H[-1])
        assert all(0 in (dp(n,[a**j for a in Y])-norm[j]).v for j in range(6))
        assert 0 in (dp(n,G)-norm[6]).v
        actual=[dp(n,[a**j*b for a,b in zip(Y,H)])-norm[7+j]for j in range(3)]
        assert 0 in (actual[0]-K.F[3]).v
        assert 0 in (actual[1]-actual[0]).v and 0 in (actual[2]-actual[1]).v
        assert 0 not in K.F[3].v
    print("All three deflated seventh comparisons equal the original physical errors divided by M.")
    print("The two actual shifted return marks hold after the linear height solve; the remaining exact h quadratic is independent at the tested off-shell fixtures.")
    print("No seventh/eighth compatibility root, scalar rule, or full order assertion.")

if __name__=="__main__":
    proof()
