"""Actual first four scalar recipients through fifth, in the new rank-three point chart."""
from point_two_old_low import *
from flint import fmpq_mat
def M(X):return fmpq_mat([[str(a)for a in r]for r in X])

def starter():
    J=literal_mesh()
    assert J and J['t']==F(9,10) and J['x']==F(18,13)
    t,x=J['t'],J['x']
    assert s*t*(s+t)+(s*s-4*s*t+t*t)*x==0
    assert all(s0 not in (Z,J['xi'])for s0 in (s,t,x))
    gs,gt,g0,gx=O,J['q'][0],J['q'][2],J['q'][1]
    Y0=[s,t,Z,x]
    gm=[gs,gt,g0,gx]
    eta=J['xi']
    CP=[o0 for o0 in (O,s,t,Z)]
    f=[-u/4,Z,Z,Z]
    h=[Z]+[ev(J['H'],y,Z)/q for y,q in zip(Y0[:3],gm[:3])]
    P=[Z]+[ev(J['poly'],y,Z)/q for y,q in zip(Y0[:3],gm[:3])]
    q3=[[v**k for v in CP[:3]]for k in (1,2)]+[f[:3]]
    def sol(y,g):
        rhs=[y*y/2,y**3/3,ev(J['H'],y,Z)/g]
        A=M(q3);vs=A.solve(M([[v]for v in rhs]))
        return [F(str(vs[i,0]))for i in range(3)]
    L=[[s*s/2],[J['pp'],J['rr']],sol(Z,g0),sol(x,gx)]
    def primitive(V):
        return [q*dot(V,L0,Z)for q,L0 in zip(gm,L)]
    hcof=[gm[i]*dot(h,L[i],Z)/(Y0[i]-eta) for i in range(3)]
    pH=linterp(Y0[:3],hcof,F,live)
    want=(x-eta)*ev(pH,x,Z)/gx
    h0=(want-dot(h,L[-1],Z))/h[3]
    assert h0 and abs(h0)>F(1,1000)
    L[-1].append(h0)
    for i,y in enumerate(Y0):
        assert gm[i]*(dot([v**3 for v in CP],L[i],Z)-y**4/4)==ev(J['G'],y,Z)
    c_H=primitive(h)
    c_P=primitive(P)
    c_Y=[g*(dot([v**4 for v in CP],L0,Z)-y**5/5)for g,L0,y in zip(gm,L,Y0)]
    for co in (c_H,c_P,c_Y):
        q=linterp(Y0[:3],[a/(y-eta)for a,y in zip(co,Y0[:3])],F,live)
        assert [(y-eta)*ev(q,y,Z)for y in Y0]==co
    print('Exact first x avoids clock and word guards; both opposite nominal contrasts and live transmitted fifth tap')
    print('Literal first fifth LY^4, L(H), L(P) all pass; actual x←origin =',h0)
    return J,L,(c_H,c_P,c_Y)
if __name__=='__main__':starter()
