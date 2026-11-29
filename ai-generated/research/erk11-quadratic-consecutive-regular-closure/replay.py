"""Full exact live-slope census, including the additional degree-22 y factor."""
from itertools import combinations
from flint import acb,acb_poly,ctx
from gate_model import F,UP,build,axis,spec_r
from crt import resultant,verify_evaluations
from pathlib import Path
from time import monotonic
import resource
import argparse
import sys

assert __debug__
sys.set_int_max_str_digits(0)
names={40:"slope_zero",70:"s_zero",92:"s_repeats_r",89:"ordinary_pivot",99:"ordinary_pivot"}
def monic(p):return p/p[p.degree()]
def key(p):return tuple(str(x) for x in monic(p))
def roots(p):
    z=p.complex_roots()
    assert len(z)==p.degree() and all(k==1 for _,k in z)
    rr=[a for a,k in z]
    assert all(a.imag.is_zero() or not a.imag.contains(0) for a in rr)
    return rr
def pre(p):
    z=p.to_dict();a=[[] for _ in range(p.degrees()[0]+1)]
    for (i,j),v in z.items():
        a[i].append((j,v))
    return a,p.degrees()[1]
def at_y(data,y):
    q,n=data
    a=[y**j for j in range(n+1)]
    return acb_poly([sum(v*a[j] for j,v in row) for row in q])

def audit(F0,FS,FR,guards,main):
    """Audit both exact monic projection gcds and jointly finite guards."""
    rr,yy=main
    z=UP([0,1]);l=z-F(3,4);one=z-1;p=z*z-F(8,3)*z+2
    assert rr.degree()==yy.degree()==1092
    r_big=rr//(z**22*one**5*l**200*p**84)
    y_big=yy//(z**168*one**5*l**200)
    assert r_big*z**22*one**5*l**200*p**84==rr
    assert y_big*z**168*one**5*l**200==yy
    r_f={q.degree():q for q,e in r_big.factor()[1]}
    y_f={q.degree():q for q,e in y_big.factor()[1]}
    assert sorted((q.degree(),e) for q,e in r_big.factor()[1])==[(40,2),(70,1),(89,4),(92,1),(99,1)]
    assert sorted((q.degree(),e) for q,e in y_big.factor()[1])==[(22,1),(40,2),(70,1),(89,4),(92,1),(99,1)]
    assert spec_r(F0,F(3,4)).gcd(spec_r(FS,F(3,4))).gcd(spec_r(FR,F(3,4)))==l**8
    print("Both exact projection gcds degree 1092, with extra y factor degree 22 retained.")
    print("Direct r=3/4 common fibre is (y-3/4)^8.")

    guard_axes={}
    for nm,(f,g) in guards.items():
        rj,yj=[axis(f.resultant(g,1-i),i) for i in range(2)]
        d=[p for p,x in names.items() if x==nm]
        want={"slope_zero":48,"s_zero":86,"s_repeats_r":108,"ordinary_pivot":238}[nm]
        assert rj.degree()==yj.degree()==want
        lead=UP([f.to_dict().get((i,f.degrees()[1]),0) for i in range(f.degrees()[0]+1)])
        for m in d:
            assert rj%r_f[m]==0 and r_f[m].gcd(lead)==1
        fo={"slope_zero":z**4*l**4,"s_zero":z**8*l**8,"s_repeats_r":z**8*l**8,
            "ordinary_pivot":z**24*l**24*one**2}[nm]
        for m in d:
            fo*=monic(y_f[m])
        assert monic(yj)==fo
        guard_axes[nm]=yj
    print("Five exact r factors paid by independent finite guard projections (40/70/92/89/99).")
    ctx.prec=512
    ypolys={}
    groups={}
    for nm,p in guard_axes.items():
        groups[nm]=[key(a) for a,e in p.factor()[1]]
        for a,e in p.factor()[1]:
            ypolys[key(a)]=monic(a)
    cand={key(a) for a,e in yy.factor()[1]}
    for a,e in yy.factor()[1]:
        ypolys[key(a)]=monic(a)
    boxes=[];guard_idx={};cand_idx=[]
    for k,p in sorted(ypolys.items(),key=lambda item:item[1].degree()):
        b=roots(p)
        js=list(range(len(boxes),len(boxes)+len(b)))
        boxes+=b
        for nm,ls in groups.items():
            if k in ls:
                guard_idx.setdefault(nm,[]).extend(js)
        if k in cand and p not in (z,one):
            cand_idx.extend(j for j in js if boxes[j].imag.is_zero())
    assert len(boxes)==415 and len(cand_idx)==57
    assert all(not a.overlaps(b) for a,b in combinations(boxes,2))
    print("415 disjoint complex y boxes; 57 real candidates after the forbidden y=0,1.")
    layers=list(map(pre,(F0,FS,FR)))
    frames=[{},{},{}]
    def reads(i,j,r):
        if j not in frames[i]:
            frames[i][j]=at_y(layers[i],boxes[j])
        return frames[i][j](r).contains(0)
    killed=0
    for d,nm in names.items():
        rs=sorted((r for r in roots(r_f[d]) if r.imag.is_zero()),key=lambda a:a.real.mid())
        assert len(rs)=={40:4,70:8,92:10,89:17,99:11}[d]
        gp=list(map(pre,guards[nm]))
        grow=[[at_y(p,boxes[j]) for p in gp] for j in guard_idx[nm]]
        for i,r in enumerate(rs):
            contacts=[j for j,t in zip(guard_idx[nm],grow) if all(c(r).contains(0) for c in t)]
            regular=[j for j in cand_idx if all(reads(k,j,r) for k in range(3))]
            assert len(contacts)==1 and regular==contacts
            j,=contacts
            assert boxes[j].imag.is_zero()
            print(f"width {d}:{i}: unique jointly finite guard {nm}, matched y box {j}.")
            killed+=1
    assert killed==50
    print("Every one of 50 candidate real widths is exactly forbidden; all 2800 other real width pairs strictly rejected.")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--workers",type=int,default=3)
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--write-axes",type=Path,help="also write exact archivable coefficients outside the packet")
    group.add_argument("--verify-axes",type=Path,help="verify archived exact coefficients by degree-bound integer evaluations")
    cfg=parser.parse_args()
    ts=monotonic()
    F0,FS,FR,guards=build()
    print(f"Scalar model built in {monotonic()-ts:.1f} seconds.",flush=True)
    if cfg.write_axes:
        cfg.write_axes.mkdir(parents=True,exist_ok=True)
    main=[]
    for j,a in enumerate(("r","y")):
        es=[]
        for label,g in (("square",FS),("ratio",FR)):
            nm=f"u10-{label}-crt-{a}.poly"
            if cfg.verify_axes:
                R=UP([int(x) for x in (cfg.verify_axes/nm).read_text().splitlines()])
                verify_evaluations(F0,g,j,R,cfg.workers)
            else:
                R=resultant(F0,g,j,cfg.workers)
                if cfg.write_axes:
                    (cfg.write_axes/nm).write_text("\n".join(str(z) for z in R)+"\n")
            es.append(R)
        assert [p.degree() for p in es]==[3902,2070]
        main.append(es[0].gcd(es[1]))
    audit(F0,FS,FR,guards,main)
    print(f"Complete elapsed {monotonic()-ts:.1f} sec; peak single-process RSS "
          f"(parent/children KiB): {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}/"
          f"{resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}.",flush=True)

if __name__=="__main__":
    main()
