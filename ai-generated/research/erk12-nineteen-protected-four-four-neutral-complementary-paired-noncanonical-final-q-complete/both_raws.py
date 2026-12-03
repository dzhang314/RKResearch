"""Exact original both-raws-before-first-P elimination and exceptional quadratic."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactmodels import *
from replay import d4
from flint import nmod_mpoly_ctx

@lru_cache(maxsize=None)
def places():
    out=[(44,479)]
    for p in (479,653,1373,2029,4051):
        assert all(p%i for i in range(2,isqrt(p)+1)) and 131769%p
        for w in range(p):
            if (131769*w**8-1197900*w**6+3314190*w**4-2689500*w**2+30625)%p==0 and (w,p) not in out:
                out.append((w,p))
    return out
def at(f,w,p):
    mc=nmod_mpoly_ctx.get(('T','M'),p)
    rr={}
    for (i,j,k),a in f.terms():
        rr[i,j]=(rr.get((i,j),0)+int(a.numer())*pow(int(a.denom())%p,-1,p)*pow(w,k,p))%p
    return mc.from_dict(rr)
def resU(a,b):
    def co(f):
        ff=[{} for _ in range(f.degrees()[1]+1)]
        for (i,j,k),c in f.terms():ff[j][i,0,k]=c
        return [ctx.from_dict(z) for z in ff]
    aa=co(a);bb=co(b);dm=len(aa)-1;dn=len(bb)-1
    ar=[[ZERO]*(dm+dn) for _ in range(dm+dn)]
    for k in range(dn):ar[k][k:k+dm+1]=aa
    for k in range(dm):ar[k+dn][k:k+dn+1]=bb
    @lru_cache(maxsize=None)
    def det(mask):
        k=mask.bit_count()
        if k==dm+dn:return ONE
        ret=ZERO
        for j,c in enumerate(ar[k]):
            if c and not (mask>>j)&1:
                z=rem(c*det(mask|1<<j))
                ret=ret-z if (mask>>(j+1)).bit_count()%2 else ret+z
        return ret
    return det(0)
def run(perm,pen,order):
    a,q,c,f,d1=[roots[j] for j in perm];t,u,v,d=[1-x for x in (q,c,f,d1)]
    nd=[K(0),*roots,K(1)]
    def card(i,nd):
        p=monic(j for j in nd if j!=i);return [e/ev(p,i) for e in p]
    beta=lambda j:J(card(j,nd),K(1))
    F=monic(nd[:-1]);Fa=monic(i for i in nd if i!=a and i!=1)
    Gf=lambda j:J(F,j)
    kt=lambda i:(J(Fa,i)-Gf(i)*J(Fa,a)/Gf(a))/ev(Fa,a)
    ustar=-kt(d1)*(d-v)/(t-v)
    gU=M-sp(ustar)
    HB0=-(ustar*(t-u)+kt(d1)*(d-u))/(kt(f)*(v-u))
    x,y=(d,t) if pen=='H' else (t,d)
    av=sp(v)+T*sp(3*y-2*v);chi=1+T*sp(2*(y-x)/x)
    gv=(1-2*T+2*T*(1+T)*sp(y/x))*sp(v)-T*(2*T-1)*sp(y)
    bp=rem(sp(beta(f)*v*v*(v-u))*av*(chi if pen=='D' else 1)-sp(beta(d1)*d*d*HB0*(d-u))*gv)
    assert bp.degrees()[0]==2
    bp=rem(bp*sp(1/lead(bp)[1]))
    def mb(f):return rem(f%bp)
    names=['6C','6B','7B','2C','2B','3_','k_']
    opts={('H','IRC'):[('0234','0345'),('1234','0123')],
          ('D','IRC'):[('0234','0345'),('0345','0123')],
          ('H','RIC'):[('0126','0346'),('0123','0126')],
          ('D','RIC'):[('0134','0126'),('0123','0126')]}[pen,order]
    clear();rows={k:c+[r] for k,c,r in prog(perm,pen,order)}
    fs={ks:d4([rows[names[int(i)]] for i in ks]) for ks in sorted(set(k for pair in opts for k in pair))}
    rs=[];degrees=[];counts=[]
    for (l,r) in opts:
        pr=sat(resU(fs[l],fs[r]))
        k=0
        while pr and (vv:=trydiv(pr,bp)) is not None:pr=vv;k+=1
        assert pr and pr.degrees()[1]==0
        rs.append(pr);degrees.append(pr.degrees()[0]);counts.append(k)
    for w,p in places():
        try:a0,a1=[at(f,w,p) for f in rs]
        except ValueError:continue
        if [a0.degrees()[0],a1.degrees()[0]]==degrees and a0.gcd(a1).total_degree()==0:break
    else:raise AssertionError((perm,pen,order,'projected-failed'))
    firstplace=(w,p)
    # On the exceptional slope quadratic, U=u_* is known to be forbidden.
    ff=[];counts2=[]
    for ks,f0 in fs.items():
        rr=mb(f0);k=0
        if not rr:continue
        while rr.degrees()[1]>0:
            d,r=divmod(rr,gU)
            if mb(rem(r)):break
            rr=mb(rem(d));k+=1
        if rr:
            ff.append(rr);counts2.append(k)
    for w,p in places():
        try:gg=at(bp,w,p);fff=[at(f,w,p) for f in ff]
        except ValueError:continue
        if gg.degrees()[0]!=2 or not all(im.degrees()[1]==f.degrees()[1] for f,im in zip(ff,fff)):continue
        for f,g in combinations(fff,2):
            gg=gg.gcd(f.resultant(g,'M'))
        if gg.total_degree()==0:break
    else:raise AssertionError((perm,pen,order,'quadratic-failed'))
    print('PASS',''.join(map(str,perm)),pen,order,degrees,counts,counts2,firstplace,(w,p),flush=True)
if __name__=='__main__':
    for pi in orbits()[int(sys.argv[1]) if len(sys.argv)>1 else 0:int(sys.argv[2]) if len(sys.argv)>2 else 15]:
        for pen in 'HD':
            for o in ('IRC','RIC'):run(pi,pen,o)
