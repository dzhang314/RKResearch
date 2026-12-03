#!/usr/bin/env python3
"""Make point proposals only; the real proof validates all disks in both backends."""
import json
from pathlib import Path
import flint
from setup import checked,key123
from early_extra import CV,DK,Geometry
G=CV.load("fast"); flint.ctx.prec=1000
M=checked(key123,"fast")
E=Geometry(G,M,"fast"); out=[]
def propose(poly,kind):
    # Each older root feeds up to three later polynomials. Propose far
    # tighter disks than for a single step, then validate as before.
    L=flint
    pt=L.acb_poly([v.mid() for v in poly.c])
    zs=pt.roots(L.arb('1e-162'),6000)
    assert len(zs)==len(poly.c)-1
    zs=sorted(zs,key=lambda z:(float(z.real),float(z.imag)))
    def mid(v):return v.mid().str(171,radius=False,more=True)
    cs=[[mid(z.real),'0' if z.imag.contains(0) else mid(z.imag)] for z in zs]
    for e in list(range(135,19,-3))+list(range(19,5,-1)):
        radius='1e-'+str(e)
        try:DK.sign_geometry(cs,radius)
        except AssertionError:continue
        if DK.fast_valid(poly.c,cs,radius):return [radius,cs]
    raise RuntimeError((kind,[(str(v.mid()),str(v.rad())) for v in poly.c]))

for j,group in enumerate(G['groups'],1):
    a=G['center'](group['a'],G['ra']); cases=[]
    for mi in range(3):
        initial=E.initial(a,mi);xd=propose(initial,"early x")
        xs=DK.validate(G,"fast",initial,xd)
        cs=[]; n4=n5=n6=0
        for x in xs:
            b=E.fourth(a,mi,x);p=propose(b['q4'],"fourth")
            vs=DK.validate(G,"fast",b['q4'],p);n4+=len(vs)
            pending=[]
            for u in vs:
                bb=E.fifth(b,u);q=propose(bb['q5'],"fifth")
                us=DK.validate(G,"fast",bb['q5'],q);n5+=len(us)
                w=[]
                for v in us:
                    _,si=E.sixth(bb,v)
                    wd=propose(si,"sixth")
                    n6+=sum(y=="0" for x,y in wd[1])
                    w.append(wd)
                pending.append([q,w])
            cs.append([p,pending])
        cases.append([xd,cs])
        print(f"Embedding {j}, mark {mi+1}: x {len(xs)}, fourth {n4}, fifth {n5}, sixth {n6}.",flush=True)
    out.append(cases)
Path('early_disks.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
