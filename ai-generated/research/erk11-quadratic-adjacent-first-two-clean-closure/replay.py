"""Exact low-degree exclusion when the first two nonorigin clean rows are adjacent."""
from itertools import combinations
from collections import Counter
from pathlib import Path
from time import monotonic
import resource,sys,runpy
from flint import fmpq as F,fmpq_poly as P, fmpq_mpoly_ctx, ctx, arb,arb_poly,nmod_poly
assert __debug__
sys.set_int_max_str_digits(0)
base=Path(__file__).resolve().parents[1]
front=runpy.run_path(str(base/'erk11-quadratic-before-ten-earliest-closure'/'replay.py'))
sys.path.insert(0,str(base/'erk11-quadratic-s-eight-u-nine-live-closure'))
proof=runpy.run_path(str(base/'erk11-quadratic-s-eight-u-nine-live-closure'/'replay.py'))
roots,prep,at_y,strict_main=[proof[x] for x in ('roots','prep','at_y','strict_main')]
R,r0,y0,axis=[front[k] for k in ('R','r0','y0','axis')]

def model():
    gs,lines,DD,Q=front['build'](False)
    r,y=R(r0),R(y0);E=6*r*r-16*r+12-6*y*y
    D,S,T=[d*E**2 for d in DD]
    assert all(x.q.is_constant() for x in (D,S,T))
    sn,sd=-4*Q[1]-3*Q[2]*r,3*Q[2]
    f=(D*sn**2-S*sd*sn+T*sd**2).p
    assert f.degrees()==(12,14)
    a=[]
    for x,y in (lines[0],lines[2]):
        assert x.q==y.q
        p=x.p*sd.p+y.p*sn.p
        assert p%y0**3==0
        a.append(p//y0**3)
    assert gs[0]%y0**3==0
    b=gs[0]//y0**3
    assert [p.degrees() for p in (*a,b)]==[(33,32),(35,34),(33,32)]
    # No extra factor is removed from F; the profile-leading factor is
    # live at any genuinely quadratic actual width.
    return (f,*a,b),(D.p,S.p,sn.p,sd.p)

def projection(g):
    f,*h=g
    from flint import fmpq_poly
    from functools import reduce
    def fold(a):return reduce(fmpq_poly.gcd,a)
    x=P([0,1]);L=x-F(3,4)
    axes=[]
    for k in (0,1):
        R=[axis(f.resultant(a,1-k),k) for a in h]
        assert [u.degree() for u in R]==([598,632,612] if k==0 else [606,640,612])
        a=fold(R);assert a.degree()==510
        q=(x-1)**2*L**78*((x*x-F(8,3)*x+2)**22 if k==0 else x**44)
        assert a%q==0
        g=(a//q).factor()[1]
        assert sorted((p.degree(),e) for p,e in g)==([(89,2),(208,1)] if k==0 else [(89,2),(104,2)])
        axes.append({p.degree():p/p[p.degree()] for p,m in g})
    def spec(p,r):
        q={}
        for (i,j),a in p.to_dict().items():q[j]=q.get(j,0)+a*r**i
        return P([q.get(i,0) for i in range(max(q)+1)])
    assert fold([spec(q,F(3,4)) for q in (f,*h)])==L**6
    print('Exact projection gcds degree 510, exact r=3/4 fibre (y-3/4)^6.')
    return axes

def match(g,model,axes):
    rpol,ypol=axes
    rr={i:roots(p.numer()) for i,p in rpol.items()}
    yy={i:roots(p.numer()) for i,p in ypol.items()}
    yy[1]=[arb(F(3,4))]
    assert {k:len(v) for k,v in rr.items()}=={89:17,208:24}
    assert {k:len(v) for k,v in yy.items()}=={1:1,89:17,104:14}
    for a in (rr,yy):assert all(not x.overlaps(y) for x,y in combinations(sum(a.values(),[]),2))
    g=list(map(prep,g));dd=list(map(prep,model))
    count=Counter();prev={};total=0
    for j,ys in yy.items():
        for l,y in enumerate(ys):
            pols=[at_y(p,y) for p in g];D,S,Ns,Ds=[at_y(p,y) for p in dd]
            for i,rs in rr.items():
                for k,r in enumerate(rs):
                    total+=1
                    if any(not a(r).contains(0) for a in pols):continue
                    if i==89:
                        assert j==89 and k not in prev
                        prev[k]=l
                        continue
                    assert (i,j)==(208,104)
                    d,d_s=D(r),Ds(r)
                    assert not (d.contains(0) or d_s.contains(0))
                    s=Ns(r)/d_s;u=S(r)/d-s
                    A=6*r*r-16*r+12;E=A-6*y*y
                    assert not E.contains(0)
                    t=(2*A+6*y*(2*r-3))/E;v,th=1-t*y,1-y
                    X=arb_poly([0,1]);Y=1-X
                    Q=12*(2*r-3+2*y)*(Y*Y)+3*E*Y-(2*A+6*y*(2*r-3))*y
                    zz=[arb(0),r,s,u,v,th,arb(1)]
                    assert all(not (a-b).contains(0) for a,b in combinations(zz,2))
                    label,verdict=strict_main(Q,zz,t)
                    count[label]+=1
                    print(f'Degree 208/104 real pair ({k},{l}): {label} {verdict}.')
    assert total==1312 and count=={'ratio':16,'inertia':8} and len(prev)==17
    print('1271 strict width-pair rejections; 16 further ratio, 8 further incompatible inertia.')
    return rr,yy,prev

def guard(axes,rs,ys,prev):
    _,gs,axs,spec=proof['model']()
    A,B=gs[89];r,y=axes[0][89],axes[1][89]
    R,Y=[axs(A.resultant(B,1-i),i) for i in (0,1)]
    assert R.degree()==Y.degree()==238 and R%r==Y%y==0
    p,x=37,21
    for f in (A,B):
        d=f.to_dict();L=f.degrees()[1]
        lead=P([d.get((j,L),0) for j in range(f.degrees()[0]+1)])
        assert r.gcd(lead)==1
        assert all(int(v.denominator)%p for v in d.values())
    assert int(r.numer()[89])%p and nmod_poly(list(r.numer()),p)(x)==0
    def red(w):
        return nmod_poly([int(c.numerator)*pow(int(c.denominator),-1,p)%p for c in w],p)
    a,b=[red(spec(f,F(x))) for f in (A,B)]
    assert (a.degree(),b.degree())==(10,16) and list(a.gcd(b))==[32,1]
    factors=Y.factor()[1]
    assert sorted((f.degree(),e) for f,e in factors)==[(1,2),(1,24),(1,24),(89,1),(99,1)]
    boxes=[];cand=[]
    for h,e in factors:
        if h/h[h.degree()]==y:
            cand.extend(range(len(boxes),len(boxes)+len(ys[89])))
            boxes+=ys[89]
        else:boxes+=roots(h.numer())
    assert len(boxes)==31 and len(cand)==17
    assert all(not a.overlaps(b) for a,b in combinations(boxes,2))
    vv=[[at_y(prep(f),y) for f in (A,B)] for y in boxes]
    for k,r in enumerate(rs[89]):
        j=[i for i,V in enumerate(vv) if all(a(r).contains(0) for a in V)]
        assert j==[cand[prev[k]]]
        print(f'Degree 89 real width {k}: exact D=0 joint guard in box {j[0]}.')
    print('Every adjacent-first-two real candidate is forbidden.')

def main():
    t=monotonic();ctx.prec=768
    g,d=model();p=projection(g);rs,ys,prev=match(g,d,p);guard(p,rs,ys,prev)
    print(f'Elapsed {monotonic()-t:.1f}s; peak {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB.')

if __name__=='__main__':main()
