"""All-live DIRK14 signed eight-clock check: no-late zero diagonal.

Usage: python -B <this file> \
  ai-generated/research/dirk14-no-late-six-weighted-nonzero-diagonal-replay.py \
  ai-generated/research/dirk14-six-proper-current-repeat-replay.py
The checked predecessor and current-repeat source run unchanged; add one
paid weighted-moment determinant to their existing finite-free replay.
"""
from hashlib import sha256
from pathlib import Path
from sys import argv

old = Path(argv[1]).resolve()
base = Path(argv[2]).resolve()
body = old.read_bytes()
assert sha256(body).hexdigest() == (
    "0ff4e187c9b83051ce5adf9697096c001e4f0174a5c9a34101518af0f35b34b9"
)
assert sha256(base.read_bytes()).hexdigest() == (
    "10efb6b95b9af45c7a08ac6b620189f644edcb0e98e729c1c1336b2a106ee567"
)
body = body.decode()

setup = """        zero_count=0
        zero_products=[1]*3
"""
probe = """            # The strict-consecutive zero-diagonal sixth has five proper
            # donors. Its degree-four p_Q is obtained without dividing
            # by either leading coefficient of the first-five cubic fit.
            hcoef=[fit(lambda i,j=j:C5[i][j]) for j in range(6)]
            hp=hull([0,*X])
            top2=bprod(top,top)
            pq=[]
            for j in range(5):
                term=bsub(bprod(top,hcoef[j-1]) if j else [],
                          bprod(nxt,hcoef[j]))
                pq.append(bsub(term,[sc(hp[j],g) for g in top2]))
            assert not any(bsub(bsub(bprod(top,hcoef[4]),bprod(nxt,hcoef[5])),
                                [sc(hp[5],g) for g in top2]))

            d3=ca((r,s),D3,r0)
            d4=ca((r,s,w),D4,r0)
            z1=ca((r,s),Z,r0)
            z2=ca((r,s,w),Y,r0)
            corr=[]
            for coeff in (pq[2],bprod([d3],pq[3]),bprod([d4],pq[4])):
                corr=bsub(corr,[neg(g) for g in coeff])
            den0=bsub(bsub(bprod(top,[z2]),bprod(nxt,[z1])),
                      [sc(c,g) for g in corr])
            num0=[]
            for j,coeff in enumerate(pq):
                num0=bsub(num0,[sc(-pow(r0,j+1,p)*inv(j+1),g) for g in coeff])
            assert len(den0)<=3 and len(num0)<=3

            # Actual pure-eighth current read is Jp(a), since delta=0.
            # Its projected v-pairing omits a. Clear H*H_a by H*num0;
            # a denominator H_a contributes den0 rather than num0.
            E=[]
            for n in range(2):
                row0=[]
                for t in fwd:
                    if t==a:
                        continue
                    for l in fwd:
                        projected=(M[t,l]-Gt[t]*M[a,l]*inv(Gt[a]))%p
                        value=BW[t]*pow(l,n,p)*inv(BW[l]*PW[l])*projected%p
                        ey=int(t==1-y)-int(l==1-y)
                        g=[value]
                        if t!=1-y and t!=l:
                            g=times(g,h[1-t])
                        if l not in (a,1-y) and t!=l:
                            g=times(g,ih[1-l])
                        row0=bsub(row0,[[]]*(1+ey)+
                                  [neg(times(g,u0)) for u0 in (den0 if l==a else num0)])
                E.append(row0)

            # The all-live source gives w/v equal to the measured H_t,
            # with w=T^{-T}(B*d^2) scaled. Clear its row by den0.
            W0=[]
            for n in range(2):
                terms=[sc(pow(a,n,p)*inv(PW[a]),g) for g in num0]
                for t in fwd:
                    if t==a:
                        continue
                    Ht=([[],[1]] if t==1-y else [h[1-t]])
                    terms=bsub(terms,[sc(-pow(t,n,p)*inv(PW[t]),g)
                                      for g in bprod(den0,Ht)])
                W0.append(terms)
            cut0=bsub(bprod(W0[0],E[1]),bprod(W0[1],E[0]))
            assert len(cut0)<=8
            zero_values=[two_norm(g) for g in (den0,num0,cut0)]
            assert all(zero_values),(X,a,zero_values)
            zero_products[:]=record(zero_products,zero_values)
            zero_count+=1
"""
report = """        assert zero_count==720 and zero_products==[21875,50316,8056]
        print("no-late all-live active weighted sixth, zero diagonal:",p,zero_count,zero_products)
"""
for anchor,extra in (
    ("        diag_count=0\n",setup),
    ("            diag_count+=1\n",probe),
    ('        print("no-late active weighted sixth, nonzero diagonal:",p,diag_count,diag_products)\n',report)
):
    assert body.count(anchor)==1
    body=body.replace(anchor,anchor+extra)
anchor='start.replace("no_late_count", "no_late_count,diag_count")'
assert body.count(anchor)==1
body=body.replace(anchor,anchor.replace("no_late_count,diag_count","no_late_count,diag_count,zero_count"))
argv[:]=[str(old),str(base)]
exec(compile(body,str(old),"exec"),{"__name__":"__main__","__file__":str(old)})
