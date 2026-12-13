#!/usr/bin/env python3
"""Held e/g guard and one fixed-point nonidentity check in the unpaid-h5 contact branch."""
import argparse
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import re

BASE = "ai-generated/research/"
CO = "erk12-live-terminal-rho-saturated-h5-coefficients/"
SG = "erk12-live-terminal-rho-singular-d0/"
SP = "erk12-live-terminal-rho-outer-cubic-sole-path-veto/"
MO = "erk12-live-terminal-rho-regular-h5-projection/"
CO_REC,SG_REC = CO+"receipt.json",SG+"receipt.json"
SP_PROOF = SP+"written-outer-cubic-sole-path-veto.md"
MO_CHECK,MO_PROOF = MO+"check_regular_h5_projection.py",MO+"written-regular-h5-projection.md"
PROOF = "c67589da2763d6f1e587966d957a2a0f2dc2ab6b50a406192e2b48733a06062c"
PIN = {
    CO_REC:"f7514a68ced1e1611e272fe0dd8729a8f4d20b8b28a9a520767b08f9e727ba0c",
    CO+"SHA256SUMS":"4afc4f83b3150db23f0524ca33cf5e90786ec374158ad8033beb30d663a39ac0",
    SG_REC:"5455c544ac86287ee5893a80b43144bfd8600b299deb9ea515329fda0b0b0f98",
    SG+"SHA256SUMS":"c92241b89bbe6b538fa40696812b9d8058bc7162dc5965f7392c64d04518f63f",
    SP_PROOF:"3ecbbd072bbf981b1fd55d21668af5bb7b1c27244a639bf7f1dec8cd613419fc",
    SP+"SHA256SUMS":"1485d3088cc7e75ffd13e3aea307bf8355be69eabe0d3ecd4b28b592fc633cbf",
    MO_CHECK:"1de0272c3f437016f702fbf1b7da23141f4bb8c6d09d2c1957195cc6e4835613",
    MO_PROOF:"eccbeaed9c37d8aba245c6d38d0b19c0efdd710944ff2ee2b78a438535e8f07a",
}
CO_CHECK = "1b53001dd4e11a0c929596f91c41bf3843e8a4f7ca01998f071e484ef08324bf"
SG_CHECK = "513c9a42011fdc9aec1763d8a4fac18aa4acfcd9e6646a16bbd82a2cf3e660ac"
CAP = {"bytes_each":65536,"receipt_bytes":16384,"interval_ops":900,
       "integer_divisions":0,"register_bits":4096,
       "external_wall_seconds":8,"external_memory_mib":128}
HEX = re.compile(r"-?0x[0-9a-f]+\Z")
SIXTY_OVER = (0,60,30,20,15,12)


def need(ok,why):
    if not ok:
        raise ArithmeticError(why)


def auth(path,sha):
    with path.open("rb") as f:
        raw = f.read(CAP["bytes_each"]+1)
    need(0<len(raw)<=CAP["bytes_each"] and sha256(raw).hexdigest()==sha,"pinned bytes: "+str(path))
    return raw


def read(a,v):
    need(isinstance(v,list) and len(v)==2 and all(isinstance(x,str) and len(x)<=1027
         and HEX.fullmatch(x) for x in v),"outward dyadic interval")
    a["tick"]("read")
    return a["I"](*(int(x,16) for x in v))


def ingress(repo,proof):
    auth(proof,PROOF)
    raw={k:auth(repo/BASE/k,h) for k,h in PIN.items()}
    for d,key in ((CO,CO_REC),(SG,SG_REC),(SP,SP_PROOF)):
        manifest={name:h for h,name in
                  (line.split() for line in raw[d+"SHA256SUMS"].decode("ascii").splitlines())}
        need(manifest[Path(key).name]==PIN[key],"same accepted exact archive: "+d)
    co,sg=map(json.loads,(raw[CO_REC],raw[SG_REC]))
    need(co["status"]=="SATURATED_H5_COEFFICIENT_ENCLOSURES" and co["checker_sha256"]==CO_CHECK
         and co["endpoint_scale"]=="2^-768" and co["moment_scale"]==3600
         and sg["status"]=="SEPARATED_RESULTANT_EXCLUDES_SINGULAR_D0"
         and sg["checker_sha256"]==SG_CHECK and sg["endpoint_scale"]=="2^-768"
         and sg["determinant_scale"]==3600**8 and sg["total_ops"]==105
         and sg["counts"]["divide"]==0 and sg["sylvester_sign"]==sg["comparison_sign"]==1
         and sg["inputs"][CO_REC]==PIN[CO_REC] and len(sg["g_p0_through_p2"])==3,
         "prior affine constant columns and signed singular polynomial g")
    filename=repo/BASE/MO_CHECK
    old={"__name__":"_accepted_fixed_moment_ingress_only","__file__":str(filename)}
    exec(compile(raw[MO_CHECK],str(filename),"exec",dont_inherit=True),old)
    a,gamma,Mbase=old["ingress"](repo,repo/BASE/MO_PROOF)
    need(a["NOPS"]<=27 and a["CT"]["divide"]==0,"only fixed old-moment ingress")
    a["CAP"]=dict(a["CAP"],interval_ops=CAP["interval_ops"],integer_divisions=0,
                  register_bits=CAP["register_bits"])
    Fp,Gp=co["reverse_read"]["F"],co["reverse_read"]["G"]
    need(len(Fp)==3 and len(Gp)==2 and all(len(x)==2 for x in (*Fp,*Gp)),
         "five affine F/G arrays, constants only for this point")
    F,G=tuple(tuple(read(a,x[0]) for x in z) for z in (Fp,Gp))
    g=list(read(a,x) for x in sg["g_p0_through_p2"])
    g[0]=g[0].meet(F[0]*G[1]-F[1]*G[0])
    f0=(F[0]*F[2]-F[1]*F[1]).meet(read(a,sg["f_p0_through_p2"][0]))
    return a,old,gamma,Mbase,F,G,g,f0


def omega_reads(a,gamma,m):
    rho,one=a["RHO"],a["O"]
    G,V=one-gamma,one-rho

    def t(k):
        return a["total"](m[j].by((-1 if j&1 else 1)*comb(k,j)) for j in range(k+1))

    T3,T4,T5=(t(k) for k in (3,4,5))
    centered=T5.by(3)-(G+V)*T4.by(5)+(G*V)*T3.by(10)
    mid=one+gamma
    Om=(rho*gamma,(gamma+rho*mid).by(-1),mid+rho,one.by(-1))
    J2=tuple((m[0]-m[k+2]).by(SIXTY_OVER[k+2])
             -(m[1]-m[k+2]).by(SIXTY_OVER[k+1]) for k in range(4))
    powered=a["total"](x*y for x,y in zip(Om,J2,strict=True))
    return centered.meet(powered),(centered,powered)


def guard_e_g(e0,e1,g):
    g0,g1,g2=g
    expanded=e1*e1*g0-e0*e1*g1+e0*e0*g2
    minor=e1*(e1*g0-e0*g1)+e0*(e0*g2)
    fit=expanded.meet(minor)
    good=expanded.sign()!=0 and expanded.sign()==minor.sign()
    return good, {
        "status":"NONZERO_PADDED_E_G_EXCLUDES_E_ZERO_ON_REGULAR_CANDIDATES" if good
                 else "UNRESOLVED_E_ZERO_GUARD",
        "padded_scale":3600**4,"sign":fit.sign(),
        "expanded":expanded.enc(),"minor":minor.enc(),"matched":fit.enc()}


def at_formal_zero(a,old,gamma,Mbase,F,G,g0,f0,e0):
    rho=a["RHO"]
    A,A1,A2=F
    B0,B1=G
    mm=Mbase[1:]  # 60 integral moments of X H2, i.e. p=0.
    mid=a["O"]+gamma
    M=tuple((mid*mm[i+1]-mm[i+2]-gamma*mm[i]).by(60) for i in range(4))
    d,S,W=(A1,A.by(-1)),(A2,A1.by(-1)),(B1,B0.by(-1))
    L0,L1,L2=tuple((M[i+1],M[i].by(-1)) for i in range(3))
    t=((rho*g0).by(-1),g0)
    mul,add,sub=old["poly"](a)
    K1,K2=sub(mul(d,L1),mul(W,L0)),sub(mul(d,L2),mul(W,L1))
    dt,St=mul(d,t),mul(S,t)

    def sc(f,x):
        return tuple(x*y for y in f)

    Q,U=add(dt,sc(K1,e0)),add(St,sc(K2,e0))
    need(len(Q)==len(U)==3,"two padded point quadratics")

    def bz(f,g):
        f0,f1,f2=f
        g0,g1,g2=g
        return f1*g0-f0*g1,f2*g0-f0*g2,f2*g1-f1*g2

    E0=bz(dt,K2)
    E1=bz(K1,St)
    E2=bz(K1,K2)
    E00,E01,E11=tuple(x+y+e0*z for x,y,z in zip(E0,E1,E2,strict=True))
    tr=f0*g0*g0*(E00+(rho*E01).by(2)+rho*rho*E11)
    Z=tr-e0*(E00*E11-E01*E01)
    q0,q1,q2=Q
    u0,u1,u2=U
    I,J,K=q2*u0-q0*u2,q2*u1-q1*u2,q1*u0-q0*u1
    direct=I*I-J*K
    match=direct.meet(e0*Z)
    good=(Z.sign()!=0 and e0.sign()!=0 and direct.sign()==e0.sign()*Z.sign())
    return good, {
        "status":"CERTIFIED_NONIDENTITY_Z_OMEGA" if good else "UNRESOLVED_POINT_NONIDENTITY",
        "formal_p":0,"physical_candidate":False,"p_degree_bound":11,
        "direct_padded_U_Q_resultant":direct.enc(),"matched_e_times_Z":match.enc(),
        "Z_omega":Z.enc(),"Z_omega_sign":Z.sign(),"Z_scale":3600**11,
        "resultant_point_scale":3600**12}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--repo",type=Path,required=True)
    ap.add_argument("--unpaid-proof",type=Path,required=True)
    args=ap.parse_args()
    a,old,gamma,M,F,G,g,f0=ingress(args.repo,args.unpaid_proof)
    e0,read0=omega_reads(a,gamma,M[1:])
    e1,read1=omega_reads(a,gamma,tuple(x.by(-1) for x in M[:-1]))
    guard,cert_g=guard_e_g(e0,e1,g)
    point,cert_p=at_formal_zero(a,old,gamma,M,F,G,g[0],f0,e0)
    need(a["CT"]["divide"]==0 and a["NOPS"]<=CAP["interval_ops"],"only fixed coefficient arithmetic")
    out={"scope":"distinct normalized live (rho,1) regular d!=0, including unpaid h5 necessary scalar projection",
         "not_claimed":"no real root isolation, finite u fibers, g_s=0 exclusion, tableau or overall stage bound",
         "e_g_guard":cert_g,"formal_point_nonidentity":cert_p,
         "p_bound_if_both_certified":11 if guard and point else None,
         "e_nonzero_subbranch_p_bound_if_nonidentity_certified":11 if point else None,
         "e_p0_p1":[e0.enc(),e1.enc()],
         "e_centered_and_power_reads":[[x.enc() for x in v] for v in (read0,read1)],
         "g_p0_p1_p2":[x.enc() for x in g],
         "endpoint_scale":"2^-768","new_old_moments":0,"new_real_p_samples":0,
         "inputs":PIN,"inherited_moment_pins":old["PIN"],"proof_sha256":PROOF,
         "checker_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
         "caps":CAP,"counts":a["CT"],"total_ops":a["NOPS"],"maximum_register_bits":a["PEAK"]}
    out=json.dumps(out,sort_keys=True,separators=(",",":"))
    need(len(out.encode("utf-8"))<=CAP["receipt_bytes"],"bounded fixed coefficient receipt")
    print(out)


if __name__=="__main__":
    main()
