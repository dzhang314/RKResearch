"""Exact paid rank-three old-bank viability for a new raw cubic read."""
from pathlib import Path
from hashlib import sha256
import sys,os
RDIR_LOCAL=Path(os.getenv('RK_RESEARCH_DIR',str(Path(__file__).resolve().parent.parent)))
ENTRANCE=RDIR_LOCAL/'erk12-f9-shared-endpoint-entrance'
PINS={
    'core.py':'b79836a08020c88d805877f2cb261efbf754c136274349cac09cdfa19507e30d',
    'physical.py':'b56e43dae4550471f87f7d40b1e1fabc68a0fd59893fdc43e5813fab71399fac',
}
for f,digest in PINS.items():assert sha256((ENTRANCE/f).read_bytes()).hexdigest()==digest,f
sys.path.insert(0,str(ENTRANCE))
from core import *
def rank(A):
    A=[list(r) for r in A]
    if not A:return 0
    n=len(A[0]);q=0
    for j in range(n):
        k=next((k for k in range(q,len(A))if A[k][j]!=Z),None)
        if k is None:continue
        A[q],A[k]=A[k],A[q]
        A[q]=s(A[q],O/A[q][j])
        for i in range(q+1,len(A)):
            A[i]=add(A[i],A[q],-A[i][j])
        q+=1
        if q==len(A):break
    return q
def rank3(dB):
    L0,_,_,H=canonical()
    L=[s(r,O/p)for r in L0[:5]]
    c=coords(L)
    d=[dt(r,c)-q*q/2 for r,q in zip(L,c,strict=True)]
    e3=[dt(r,[q*q for q in c])-q**3/3 for r,q in zip(L,c,strict=True)]
    Ld=[dt(r,d)for r in L]
    Cd=[q*x for q,x in zip(c,d,strict=True)]
    LCd=[dt(r,Cd)for r in L]
    U=[[d[i],c[i]*d[i]]for i in (1,2)]
    E=sol(U,[e3[i]for i in (1,2)])
    H0=sol(U,[Ld[i]for i in (1,2)])
    w=O/p
    eB,hB=ev(E,w),ev(H0,w)
    mu=sol([powrow(c[i],3)for i in (1,2,3)],[LCd[i]/d[i]for i in (1,2,3)])
    B=sol([[O]*5,c,[q*q for q in c],d,Cd],[w,w*w/2+dB,w**3/3+eB*dB,hB*dB,ev(mu,w)*dB])
    L.append(B)
    c.append(w);d.append(dB)
    M=[powrow(q,4)+[x,q*x]for q,x in zip(c,d,strict=True)]
    D=solve(M,[e(i,6)for i in range(6)])[:4]
    def pack(L,D):
        c=coords(L)
        W={():([O]*6,[O])}
        sig={}
        for k in range(1,5):
            for w0 in product('LY',repeat=k):
                x,q=W[w0[1:]]
                W[w0]=([dt(r,x)for r in L],I(q)) if w0[0]=='L' else ([a*b for a,b in zip(c,x,strict=True)],[Z]+q)
                x,q=W[w0]
                sd=add(q,[dt(r,x)for r in D],-O)
                assert x[4]==ev(q,c[4])
                if k<4:assert not any(sd),w0
                else:sig[w0]=sd
        return W,sig
    W,sig=pack(L,D)
    V_C=[s for w0,s in sig.items()if w0[0]=='Y']
    vc0=sig[('Y','Y','Y','Y')]
    vc1=add(sig[('Y','Y','L','Y')],vc0,-Q(1,2))
    assert rank(V_C)==rank([vc0,vc1])==2
    assert rank([pad(f,6)for f in (vc0,vc1)]+[[Z]+f for f in (vc0,vc1)])==4
    V=[v for v in sig.values()]
    assert rank(V)==3
    Wb=sig[('L','Y','Y','Y')]
    assert rank([vc0,vc1,Wb])==3
    for w0,ex in sig.items():
        lo=W[w0[1:]][1]
        if w0[0]=='L':
            assert rank([vc0,vc1,add(ex,Wb,-lo[3])])==2,w0
        else:assert rank([vc0,vc1,ex])==2,w0
    print('true rank-three fourth bank, true leading rank two/prefixed four; primitive quotient is precisely cubic coefficient')
    L=[s(r,p)for r in L]
    D=[s(r,O/p**j)for j,r in enumerate(D)]
    W,sig=pack(L,D)
    assert Efun(D,p)==e(4,6) and Ifun(D,p)==pad(L[4],6)
    return L,D,W,sig,H
if __name__=='__main__':
    rank3(O)
