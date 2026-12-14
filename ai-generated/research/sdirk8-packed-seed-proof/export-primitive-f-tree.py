#!/usr/bin/env python3
"""Bound and cross-check the small actual F0 factor circuit; emits no large literals."""
import argparse
from hashlib import sha256
import json
import math
from pathlib import Path
import sys
from flint import fmpz_poly as Z

if not __debug__:
    raise RuntimeError("do not use Python -O")
if hasattr(sys,"set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

def sha(raw):
    return sha256(raw).hexdigest()

def load(path,pin):
    raw=path.read_bytes()
    assert sha(raw)==pin
    m={"__file__":str(path),"__name__":"_pinned_sd8_f"}
    exec(compile(raw,str(path),"exec"),m)
    return m

def make(data,cdata,tdata,packet):
    Att=load(packet/"export-primitive-e-attachment.py",
             "25fd3ae88e64e61ce354e6b3bb4675e6d4333a8427ceb1026ad4616e6e63bd29")
    A=load(packet/"export-primitive-centered-arms.py",
           "c4fd4b46ad7a15cf2bb9dcb94d4dd315dcb05516a5410fb6f9aa86d34d40afe2")
    C=load(packet/"export-primitive-c.py",
           "d600685ff5d574f72af704511451037a591da298a8287eb630d2fe15e9c4072f")
    f0,_,_,_,_,legacy=Att["make"](data,cdata,tdata,packet/"export-primitive-terminal-grid.py")
    fp,mag=C["fingerprint"],C["magnitude"]
    norm,pack,split=A["norm"],A["pack"],A["split"]
    P,D,cs=A["inputs"](data)
    assert D%13==0
    d=D//13
    Y=Z([0,1]); one=Z([1]); zero=Z([])
    shapes={}
    for key,pin in (("a","8dde942f336898db7d054df1d8e73809a615c10966be98f3e73048f709cda080"),
                    ("m","5810b353b061024ad4aa9cf18eb559846fd2636091ab806c0a75ad29a6962901")):
        _,s,v,g,h=A["make"](P,D,cs[key],key)
        assert sha(A["lean"](key,s,v,g,h))==pin
        v1=A["unpack"](v["rows"][0]["value"])
        assert v1==A["unpack"](g["leaves"][2]) and v1[0]*v1[1]==cs[key]**2%P
        shapes[key]=v1
    ga,a=shapes["a"];gm,m=shapes["m"]
    gs,sigma=split(ga*a+gm*m)
    gp,p=split((a*m)%P); gp*=ga*gm
    assert gp*p==(ga*a*gm*m)%P
    txt=data.read_text()
    da,ap=A["seed"](txt,"aSeed"); Dl,ld=A["seed"](txt,"lambdaSeed")
    gl,l=split(ld)
    assert gl==1 and math.gcd(*map(int,a))==math.gcd(*map(int,m))==1
    ad=(D//da)*ap
    zj=[(Y-j)**2 for j in (26,104,182)]
    zero=Z([])
    def prod(xs):
        return math.prod(xs,start=one)
    def leaf(terms):
        """Unscaled integer expression of scaled product terms."""
        raw=sum((k*prod(ps) for k,ps in terms),zero)
        return split(raw%P)

    def observe(terms, common=None):
        # Check one exact equality at a power-of-two point and an independent norm.
        # The expression common is not packed; it is restored symbolically.
        g=math.gcd(*(c for c,_ in terms)) if common is None else common
        assert g>0
        normterms=[(c//g,vs) for c,vs in terms]
        assert all(c==g*k and qs==vs for (c,qs),(k,vs) in zip(terms,normterms,strict=True))
        raw=sum((k*prod(vs) for k,vs in normterms),zero)
        q,r=divmod(raw,P)
        h,z=split(r)
        assert raw==P*q+h*z and leaf(terms)==(g*h,z)
        cost=sum(abs(k)*math.prod(norm(v) for v in qs) for k,qs in normterms)+norm(P)*norm(q)+h*norm(z)
        w=((cost.bit_length()+64)//64)*64
        assert cost<1<<w
        e=sum(k*math.prod(pack(v,w) for v in qs) for k,qs in normterms)
        assert e==pack(P,w)*pack(q,w)+h*pack(z,w)
        deg=max(sum(v.degree() for v in qs) for _,qs in terms)
        assert q.degree()<=deg-P.degree()
        return dict(cost=cost.bit_length(),w=w,degree=deg,quotient=q.degree(),
                    common_bits=g.bit_length(),local_bits=h.bit_length(),
                    residual_bits=norm(z).bit_length(),context_bits=max(abs(k).bit_length() for k,_ in normterms)), (q,z,h,normterms)

    labs = []
    moment_rows = []
    fixed_taps=[]
    leaves=[]
    lam=(80640*D**8*gl,[l])
    for i in range(5):
        if i<3:
            x,y=(zj[j] for j in range(3) if j!=i)
            A0=35*Y**8-45*Y**6*(x+y)+63*Y**4*x*y
            B0=45*Y**6-63*Y**4*(x+y)+105*Y**2*x*y
            C0=63*Y**4-105*Y**2*(x+y)+315*x*y
            T=[(Dl*d**8,[A0]),(-Dl*d**6*gs,[sigma,B0]),(Dl*d**4*gp,[p,C0]),lam]
            Tinline=[(Dl*d**8,[A0]),(-Dl*d**6*ga,[a,B0]),(-Dl*d**6*gm,[m,B0]),(Dl*d**4*ga*gm,[a,m,C0]),lam]
            assert leaf(T)==leaf(Tinline)
        else:
            x,y,z=zj
            e1=x+y+z;e2=x*y+x*z+y*z;e3=x*y*z
            A0=35*Y**8-45*Y**6*e1+63*Y**4*e2-105*Y**2*e3
            B0=45*Y**6-63*Y**4*e1+105*Y**2*e2-315*e3
            u,v=(gm,m) if i==3 else (ga,a)
            T=[(Dl*d**8,[A0]),(-Dl*d**6*u,[v,B0]),lam]
            Tinline=T
        leaves.append(leaf(T))
        # Check each leaf against four actual omitted roots, not just the
        # final product shared with the preceding independent exporter.
        vv=[d*d*f for f in zj]+[ga*a,gm*m]
        coeff=[one]
        for v in vv[:i]+vv[i+1:]:
            coeff=[(-v*coeff[0])%P]+[(f-v*g)%P for f,g in zip(coeff,coeff[1:])]+[coeff[-1]]
        raw_moment=sum((c*f*(d*Y)**(2*j) for j,(c,f) in
            enumerate(zip((315,105,63,45,35),coeff,strict=True))),zero)
        assert leaves[-1][0]*leaves[-1][1] == (Dl*raw_moment+80640*D**8*ld)%P
        sh, row=observe(T,d**8)
        assert sh["w"]==960 and row[1]==leaves[-1][1]
        moment_rows.append(row[:3])
        if i<3:
            fixed_taps.append((-row[3][1][0],row[3][2][0]))
        if i==3:
            moving_tap=-row[3][1][0]
        labs.append(dict(shared=sh,max_content=observe(T)[0]["common_bits"],
                         inline=observe(Tinline)[0],scales_bits=leaves[-1][0].bit_length(),
                         residue=fp(leaves[-1][1])))
        if i==4:
            qn,zn,kn,tt=row
            assert len(tt)==3 and tt[0][0]==Dl and tt[2][0]==80640*13**8
            q4=( -tt[1][0],kn,qn,zn )
    sx,xp=split(ad-4*D)
    # Normalization of the authored cubic using one size-81 quotient.
    # Ell is degree 27 already and may be read by coefficient-list equality.
    E=split(17*ad-54*D)
    Delta=[(-54*sx**3,[xp,xp,xp]),(486*D**2*sx,[xp])]
    de=leaf(Delta)
    assert de[0]*de[1]==-54*(ad-D)*(ad-4*D)*(ad-7*D)%P
    ex=leaves+[E,de]
    pair=lambda r:[(math.prod(v[0] for v in r),[v[1] for v in r])]
    left=pair([ex[0],ex[1],ex[5]])
    right=pair([ex[2],ex[3],ex[6]])
    terminal=pair([leaf(left),leaf(right),ex[4]])
    gf,f=leaf(terminal)
    assert f==f0 and sha(mag(gf))==legacy["F_content"]
    # Binary route as in the already-pinned attachment generator.
    prog=[["mul",i,j] for i,j in ((0,1),(7,5),(2,3),(9,6),(8,10),(11,4))]
    _,binary,out=A["block"](P,prog,ex)
    assert out==(gf,f)


    # There are only 127 proper nonempty leaf subsets; every subset's
    # reduced primitive lift is independent of the parenthesization.
    prim={}
    for i,(s,v) in enumerate(ex):
        prim[1<<i]=(s,v)
    sizes=[None]*128
    choices={}
    for mask in range(1,128):
        if mask in prim:
            sizes[mask]=(0,0)
            continue
        hib=mask&-mask
        su=(mask-1)&mask
        mats=[]
        while su!=0:
            if su&hib:
                v=mask^su
                sa,pa=prim[su];sb,pb=prim[v]
                q,rem=divmod(pa*pb,P);c,r=split(rem)
                if mask not in prim:
                    prim[mask]=(sa*sb*c,r)
                else:
                    assert prim[mask]==(sa*sb*c,r)
                wbits=(norm(pa)*norm(pb)+norm(P)*norm(q)+c*norm(r)).bit_length()
                la,lb=sizes[su],sizes[v]
                mats.append(((max(la[0],lb[0],wbits),la[1]+lb[1]+wbits),wbits,su,v))
            su=(su-1)&mask
        pick=min(mats)
        sizes[mask]=pick[0]
        choices[mask]=pick[1:]
    def tree(mask):
        if mask not in choices:
            return (mask.bit_length()-1)
        cost,a,b=choices[mask]
        return dict(cost=cost,children=[tree(a),tree(b)],
                    l1=norm(prim[mask][1]).bit_length())
    assert prim[127]==(gf,f)
    opt=tree(127)

    # Final binary product reuses the published 55-node scaled grid check.
    _,iml,imr=choices[127]
    lscale,u=prim[iml];rscale,v=prim[imr]
    fq,fr=divmod(u*v,P)
    k,rp=split(fr)
    assert rp==f0 and lscale*rscale*k==gf
    blocks=[]
    for lo in (-27,-16,-5,6,17):
        peak=0
        for x in range(lo,lo+11):
            term1=int(u(x))*int(v(x));term2=k*int(f0(x));term3=int(P(x))*int(fq(x))
            assert term1-term2==term3
            peak=max(peak,*(abs(w).bit_length() for w in (term1,term2,term3,term1-term2)))
        blocks.append(peak)
    assert int(f0[0])!=0 and int(u[0])*int(v[0])-(k+1)*int(f0[0])!=int(P[0])*int(fq[0])
    result=dict(binary_best=opt,final_grid_peak=blocks,Q=labs,commonSquare=dict(a=fp(a),m=fp(m),a_content_bits=ga.bit_length(),m_content_bits=gm.bit_length(),
            a_l1_bits=norm(a).bit_length(),m_l1_bits=norm(m).bit_length()),
        pi_packed=observe([(ga*gm,[a,m])])[0],sigma_content_bits=gs.bit_length(),
        ell=dict(content_bits=E[0].bit_length(),primitive=fp(E[1]),primitive_l1=norm(E[1]).bit_length()),
        delta=dict(observe=observe(Delta)[0],primitive=fp(de[1]),content_bits=de[0].bit_length()),
        binary=([x["cost_bits"] for x in binary]),
        triple=[observe(t)[0] for t in (left,right,terminal)],
        F0=fp(f),F_content=sha(mag(gf)))
    assert q4[0]>0 and math.gcd(Dl*d**8,Dl*d**6*ga,80640*D**8)==15210*d**8
    assert fixed_taps[0]==fixed_taps[1]==fixed_taps[2]
    st,pt=fixed_taps[0]
    pq,pr,pk,_=observe([(ga*gm,[a,m])])[1]
    assert pq.degree()==26 and gp==ga*gm*pk and pr==p
    assert d**2*st==Dl*gs and d**4*pt==Dl*gp and d**2*moving_tap==Dl*gm
    result["other_inputs"]=dict(sigma=fp(sigma),pi=fp(pr),moving_tap_bits=moving_tap.bit_length(),
         sigma_tap_bits=st.bit_length(),pi_tap_bits=pt.bit_length())

    # The Q leaves' small local scales already describe Q_i/d^8
    # via checked arithmetic. Do not normalize by division at a root.
    factors=[(c//d**8,r) for c,r in leaves]+[E,de]
    for (fc,fp0),(fq0,fv,fk),(fw,fz) in zip(leaves,moment_rows,factors):
        assert d**8*fk==fc and fp0==fv==fz and fw==fk
    prog=[["mul",i,j] for i,j in ((3,6),(0,7),(1,5),(2,4),(9,10))]
    rows,packed,check=A["block"](P,prog,factors,(1600,2048,1472,1792,2368))
    vL=A["unpack"](rows[1]["value"]);vR=A["unpack"](rows[4]["value"])
    assert vL[1]==u and vR[1]==v and vL[0]*vR[0]*k*d**40==gf

    _,drow=observe(Delta)
    dq,dr,dk,dt=drow
    db=math.gcd(*(c for c,_ in Delta))
    dcubic,dlinear=(c for c,_ in dt)
    assert db*dk==de[0] and dr==de[1] and db*dcubic==-54*sx**3 and db*dlinear==486*D**2*sx

    import re
    ct=cdata.read_text();tt=tdata.read_text()
    cc=int(re.search(r"^def groupedCommon : Int := (\d+)$",ct,re.M)[1])
    cl=int(re.search(r"^def groupedLocal : Int := (\d+)$",ct,re.M)[1])
    tau0=int(re.search(r"^def tau0 : Int := (\d+)$",tt,re.M)[1])
    _,_,Du,_,kE,_=Att["make"](data,cdata,tdata,packet/"export-primitive-terminal-grid.py")
    c0,crem=divmod(cc,d**20)
    t0,trem=divmod(tau0,d)
    f1,frem=divmod(gf,d**40)
    assert not(crem or trem or frem) and min(c0,cl,f1,kE,t0)>0
    small=c0*cl*f1*kE*t0
    assert small==4**20*161280**5*180*13**94*d**33*Dl**5*Du
    large=4**20*161280**5*180*D**94*Dl**5*Du
    assert large==cc*cl*gf*kE*tau0==d**61*small
    assert small.bit_length()==40248 and large.bit_length()==83637
    result["f_tree_actual"]=dict(
        binary_cost_bits=[z["cost_bits"] for z in packed],
        binary_widths=[z["width"] for z in packed],final_grid_peak=blocks,
        normalized_content_bits=f1.bit_length(),normalized_content=sha(mag(f1)),
        terminal_local_bits=k.bit_length(),terminal_local=sha(mag(k)),terminal_quotient=fp(fq),
        scalar_small_bits=small.bit_length(),scalar_large_bits=large.bit_length(),
        scalar_small=sha(mag(small)),scalar_large=sha(mag(large)))
    fdata=(E,(sx,xp,db,dcubic,dlinear,dq,dr,dk),rows,k,fq)
    return result,q4,(moment_rows[:4],moving_tap,st,pt,gs,sigma,(pq,pr,pk)),fdata

def q4_lean(tap,loc,q,res):
    def ls(p):
        return "[\n  "+",\n  ".join(str(int(x)) for x in p)+"\n]"
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF.Q4Data
open IntegerPolyRootReplay

def tap : Int := {tap}
def localScale : Int := {loc}

def quotient : ZP := {ls(q)}

def residue : ZP := {ls(res)}

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF.Q4Data
"""

def others_lean(rows,mt,st,pt,ss,sigma,pi):
    ns="RKResearch.Certified.SDIRK8ACWordWitness.CenteredF.OtherData"
    def ls(p):
        return "[\n    "+",\n    ".join(str(int(x)) for x in p)+"\n  ]"
    def obs(name,data):
        q,v,k=data
        return f"def {name} : Observation := ⟨{k}, {ls(q)}, {ls(v)}⟩\n\n"
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyRootReplay

@[expose] public section
namespace {ns}
open IntegerPolyRootReplay

structure Observation where
  localScale : Int
  quotient : ZP
  residue : ZP

def movingTap : Int := {mt}
def sigmaTap : Int := {st}
def piTap : Int := {pt}

def sigmaContent : Int := {ss}
def sigmaResidue : ZP := {ls(sigma)}

"""+obs("piObservation",pi)+"".join(obs(f"q{i}",r) for i,r in enumerate(rows))+f"end {ns}\n"

def fixed_gate(i):
    ns="RKResearch.Certified.SDIRK8ACWordWitness.CenteredF"
    return f"""module

public import AuditSDIRK8FixedCenteredMomentCircuit

public section
namespace {ns}
open IntegerPolyRootReplay

set_option exponentiation.threshold 960 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem q{i}_checked : fixedGate {i} := by
  unfold fixedGate PackedExprObservation.check
  decide +kernel

end {ns}
"""

def f_tree_lean(ell,delta,rows,k,fq):
    n="RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF.Data"
    def ls(p):
        return "[\n    "+",\n    ".join(map(str,p))+"\n  ]"
    def obs(name,q,r,k):
        return f"def {name} : Observation := ⟨{k}, {ls(q)}, {ls(r)}⟩\n\n"
    ec,er=ell
    s,x,db,dc,dl,dq,dr,dk=delta
    hdr=f"""module

public import RKCert.ReviewedNative.SDIRK8CenteredOtherMomentsData

@[expose] public section

namespace {n}
open IntegerPolyRootReplay
open CenteredF.OtherData (Observation)

def ellContent : Int := {ec}
def ellResidue : ZP := {ls(er)}

def centerContent : Int := {s}
def centerResidue : ZP := {ls(x)}

def deltaCommon : Int := {db}
def deltaCubic : Int := {dc}
def deltaLinear : Int := {dl}

"""
    out=hdr+obs("deltaObs",map(int,dq),map(int,dr),dk)
    for name,row in zip(("q3Delta","left","q1Ell","q2Q4","right"),rows,strict=True):
        _,r=row["value"];_,h,q=row["check"]["mul"]
        out+=obs(name,q,r,h)
    return out+f"def finalLocal : Int := {k}\ndef finalQuotient : ZP := {ls(map(int,fq))}\n\nend {n}\n"

def f_gate(i,grid):
    ns="RKResearch.Certified.SDIRK8ACWordWitness.PrimitiveF"
    if not grid:
        row=("q3Delta","left","q1Ell","q2Q4","right")[i]
        a,b=(("q3","deltaValue"),("q0","q3DeltaRow.out"),("q1","ellValue"),
             ("q2","q4"),("q1EllRow.out","q2Q4Row.out"))[i]
        w=(1600,2048,1472,1792,2368)[i]
        return f"""module

public import AuditSDIRK8PrimitiveFMultiplication

public section
namespace {ns}

set_option exponentiation.threshold {w} in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem {row}_checked : productOK {a} {b} {row}Row := by
  exact @of_decide_eq_true (productOK {a} {b} {row}Row)
    (productDecide {a} {b} {row}Row) rfl

end {ns}
"""
    lo=(-27,-16,-5,6,17)[i]
    lo=f"({lo})" if lo<0 else str(lo)
    return f"""module

public import RKCert.ReviewedNative.IntegerPolyScaledGridObservation
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.SDIRK8PrimitiveEAttachmentData
public import RKCert.ReviewedNative.SDIRK8PrimitiveFData

public section
namespace {ns}
open IntegerPolyRootReplay IntegerPolyRootReplay.GridObservation

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem final_block_{i}_checked :
    checkScaled Data.left.residue Data.right.residue P Data.finalQuotient
      PrimitiveEAttachment.Data.f0 Data.finalLocal
      ((List.range 11).map (fun j => {lo}+(Int.ofNat j))) = true := by
  decide +kernel

end {ns}
"""

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("seed","cdata","tdata","packet"):
        p.add_argument(n,type=Path)
    out=p.add_mutually_exclusive_group()
    out.add_argument("--q4-lean",action="store_true")
    out.add_argument("--other-lean",action="store_true")
    out.add_argument("--fixed-gate",type=int,choices=range(3))
    out.add_argument("--f-tree-lean",action="store_true")
    out.add_argument("--f-band",type=int,choices=range(5))
    out.add_argument("--f-grid",type=int,choices=range(5))
    a=p.parse_args()
    if a.fixed_gate is not None:
        return sys.stdout.write(fixed_gate(a.fixed_gate))
    if a.f_band is not None:
        return sys.stdout.write(f_gate(a.f_band,False))
    if a.f_grid is not None:
        return sys.stdout.write(f_gate(a.f_grid,True))
    summary,pilot,others,fdata=make(a.seed,a.cdata,a.tdata,a.packet)
    if a.q4_lean:
        sys.stdout.write(q4_lean(*pilot))
    elif a.other_lean:
        sys.stdout.write(others_lean(*others))
    elif a.f_tree_lean:
        sys.stdout.write(f_tree_lean(*fdata))
    else:
        print(json.dumps(summary,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
