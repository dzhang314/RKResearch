"""Low-degree projection of both original first-clean primitives. No finite-clock sampling."""
import runpy,itertools
from functools import lru_cache
from collections import Counter
from pathlib import Path
from flint import nmod_poly
u=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-multidirty-finite/check.py'))
s=u['s'];R,a,b,k=u['R'],u['a'],u['b'],u['k'];G=u['G'];p=u['p'];spec=u['spec'];half=u['half'];halfmod=u['halfmod'];rat=u['rat']
rows=[[rat(j+i+3)-(a+b)*rat(j+i+2)+a*b*rat(j+i+1) for j in range(3)] for i in (0,1)]
P=s['cross'](*rows);L=G+[a,b];D=[(P[2]*x+P[1])*x+P[0] for x in L]
def coeffs(f):
    ds=[{} for i in range(1+int(f.degrees()[1]))]
    for (i,j,l),c in f.items():ds[j][i,0,l]=c
    return [R.from_dict(c) for c in ds]
def sylvester(f,g):
    f,g=[list(reversed(coeffs(h))) for h in (f,g)];n=len(f)-1;m=len(g)-1;d=n+m;M=[]
    for k,t,l in ((m,f,n),(n,g,m)):
        for i in range(k):M.append([R.zero]*i+t+[R.zero]*(d-i-l-1))
    @lru_cache(None)
    def det(mask):
        if not mask:return R.one
        i=d-mask.bit_count();z=R.zero;j0=0
        for j in range(d):
            if mask>>j&1:
                if M[i][j]:z+=(-1)**j0*M[i][j]*det(mask^(1<<j))
                j0+=1
        return z
    return det((1<<d)-1)
def crop(f,guards):
    for x in guards:
        while True:
            h,r=f.div(x)
            if r:break
            f=h
    return f
def poly(f):
    assert all(j==0 for i,j in f.to_dict())
    return nmod_poly([int(f.to_dict().get((i,0),0)) for i in range(1+int(f.degrees()[0]))],p)
def main():
    ct=Counter(); proj={};norms=[];N={}
    for J in itertools.permutations(range(5),3):
        xx=[L[j] for j in J]
        n=s['inlet'](*xx,*[D[j] for j in J])
        N[J]=crop(n,[a-b,*[z-g for z in (a,b) for g in G]])
    for mode,w in enumerate((a,k)):
        C=6*P[0]+4*P[1]*w+3*P[2]*w*w
        if mode==0:
            c=coeffs(C);z=[poly(spec(h,1)) for h in c]
            assert len(z)==3 and all(zz.degree()==h.degrees()[0] for zz,h in zip(z,c)) and z[0].gcd(z[1]).gcd(z[2]).degree()==0
        for J in itertools.combinations(range(5),3):
            xx=[L[j] for j in J];s1=sum(xx);s2=xx[0]*xx[1]+xx[1]*xx[2]+xx[2]*xx[0];s3=xx[0]*xx[1]*xx[2]
            H=6*(P[0]*s2+s3*P[1])+4*(-P[0]*s1+s3*P[2])*w+3*P[0]*w*w
            exact=sylvester(C,H);assert exact
            h=crop(exact,[a,*[a-g for g in G]])
            for i,kv in enumerate(halfmod if mode else [1]):
                raw=spec(exact,kv);cm=spec(C,kv);hm=spec(H,kv)
                assert int(cm.degrees()[1])==C.degrees()[1] and int(hm.degrees()[1])==H.degrees()[1] and raw==cm.resultant(hm,1)
                mm=poly(spec(h,kv));assert mm.degree()==h.degrees()[0]
                for jx in itertools.permutations(J):
                    n=N[jx];mn=spec(n,kv);assert int(mn.degrees()[1])==n.degrees()[1]
                    nr=poly(cm.resultant(mn,1));d=int(mm.gcd(nr).degree())
                    if mode:assert d==0;ct['half_excluded']+=1
                    elif jx[2]!=3:assert d==0;ct['other_excluded']+=1
                    else:
                        cap=12 if 4 in jx else 6
                        assert d==cap
                        ct['survived_'+str(cap)]+=1
    assert ct==dict(half_excluded=1500,other_excluded=48,survived_6=6,survived_12=6),ct
    print('Known half first: all 1,500 exact projected inlets are coprime after genuine mixed-clock collision divisions.')
    print('Mixed clock first: 48 of 60 dirty orders excluded; the third dirty clock must equal the first nonzero clean clock.')
    print('Six orders leave degree at most 6 and six at most 12; at most 108 normalized first-clean clocks, 216 ordered pairs.')
def quadratic_resultant(C,H):
    # Res(C,H) = lc(C)^deg(H) times the norm of H evaluated at the two C-roots.
    n,m,l=coeffs(C);hs=coeffs(H);t=len(hs)-1;assert t>0
    U,V=hs[-1],hs[-2];den=R.one
    for h in reversed(hs[:-2]):
        den*=l;U,V=l*V-m*U,den*h-n*U
    num=l*V*V-m*U*V+n*U*U
    q,rem=num.div(den);assert not rem
    return q
def fourth():
    from math import prod
    guards=[a-b,*[z-g for z in (a,b) for g in G]]
    inlet={};four={};fourth_gate={}
    I=[x*x*(P[0]*rat(2)+P[1]*x*rat(3)+P[2]*x*x*rat(4)) for x in L]
    for J in itertools.permutations(range(5),3):
        xx=[L[j] for j in J];inlet[J]=crop(s['inlet'](*xx,*[D[j] for j in J]),guards)
        ix=tuple(sorted(J))
        if ix not in fourth_gate:fourth_gate[ix]=u['gates'](P,xx)[1]
    for B in itertools.combinations(range(5),4):
        f=sum((-1)**i*I[j]*prod(D[h] for h in B if h!=j)*s['vdm']([L[h] for h in B if h!=j]) for i,j in enumerate(B))
        four[B]=crop(f,guards)
    obs=Counter()
    for mode,w in enumerate((a,k)):
        C=6*P[0]+4*P[1]*w+3*P[2]*w*w
        for B,mat in four.items():
            exact=quadratic_resultant(C,mat);assert exact
            z=crop(exact,[a,*[a-g for g in G]])
            for h,kv in enumerate(halfmod if mode else [1]):
                cm=spec(C,kv);mm=spec(mat,kv);v0=poly(spec(z,kv))
                assert cm.degrees()[1]==C.degrees()[1] and mm.degrees()[1]==mat.degrees()[1] and spec(exact,kv)==cm.resultant(mm,1)
                if v0.degree()!=z.degrees()[0]:
                    assert mode;u['exact_top'](z,v0.degree(),half[h])
                for J in itertools.permutations(B,3):
                    M=tuple(sorted(J));n=spec(inlet[J],kv);g=spec(fourth_gate[M],kv)
                    assert n.degrees()[1]==inlet[J].degrees()[1] and g.degrees()[1]==fourth_gate[M].degrees()[1]
                    r=v0.gcd(poly(cm.resultant(n,1))).gcd(poly(cm.resultant(g,1)))
                    assert r.degree()==0,(mode,B,J,h,r)
                    obs[mode]+=1
    assert obs=={0:120,1:3000}
    print('Four dirty clocks before first clean: all 120 mixed-first plus 3,000 half-first original four-point matrices exclude.')
if __name__=='__main__':main();fourth()
