"""Sparse repaired weights in two words: storage vs output accumulation."""
from two_moment_repair_probe import *
from storage_clock_controls import rne
from masks import A4,b4,A38,b38

def encode(b,z,q):
    high=[stored(x,q) for x in z]
    low=[stored(x-h,q) for x,h in zip(z,high)]
    u=Q(2)**(-q)
    for x,h,l,old in zip(z,high,low,b):
        assert h==rne(x,q) and l==rne(x-h,q)
        assert abs(x-h-l)<=u*min(abs(x-old),u*abs(x))
    return high,low

def simple_controls():
    methods=[]
    for i in range(64):
        c=Q(1,2)+Q(i,126);b2=1/(2*c)
        methods.append(([[],[c]],[1-b2,b2]))
    methods.extend([([[],[Q(1,2)],[Q(-1),Q(2)]],[Q(1,6),Q(2,3),Q(1,6)]),(A4,b4),(A38,b38)])
    methods.extend(euler_extrapolation(p) for p in range(2,13))
    wins=ties=losses=0
    for A,b in methods:
        for q in (11,24,53,113):
            a=[[stored(x,q) for x in row] for row in A];w=[stored(x,q) for x in b]
            z,_,_=repair(a,w);H,J=encode(w,z,q)
            c=[sum(row) for row in a]
            defect=lambda v:max(abs(sum(v)-1),abs(sum(x*y for x,y in zip(c,v))-Q(1,2)))
            x,y=defect(H),defect([h+l for h,l in zip(H,J)])
            wins+=y<x;ties+=y==x;losses+=y>x
    print("exact controls",wins,ties,losses,flush=True)

def dyadic(x):
    s,m,e,_=mp.mpf(x)._mpf_
    return (-1 if s else 1)*Q(m)*Q(2)**e

def solve_words(data,low,system,T,N,q,accurate):
    aa,c,bb=data
    with mp.workprec(q):
        name,y0,f,exact=system
        y=list(map(mp.mpf,y0));h=mp.mpf(T)/N
        # Keep each low word in its own product, appended after the high words.
        taps=list(enumerate(bb))+[(i,cast(x)) for i,x in enumerate(low) if x]
        exact_taps=[(i,dyadic(w)) for i,w in taps]
        for n in range(N):
            k=[]
            for i,row in enumerate(aa):
                Y=[z+h*sum(a*k[j][d] for j,a in row) for d,z in enumerate(y)]
                k.append(f((n+c[i])*h,Y))
            out=[]
            for d,z in enumerate(y):
                if accurate:
                    # Exact dyadic product sum, then one rounding to q.
                    # This is an oracle for an accurate dot, not a speed claim.
                    K=[dyadic(v[d]) for v in k]
                    inc=cast(sum(w*K[i] for i,w in exact_taps))
                else:
                    inc=sum(w*k[i][d] for i,w in taps)
                out.append(z+h*inc)
            y=out
        return y

def main():
    simple_controls()
    tables={}
    for file in FILES:
        for label,o in json.loads(file.read_text()).items():tables[label]=algebraic_table(o,1024)
    tables.update({"Euler":euler_extrapolation(12),"midpoint":midpoint_extrapolation(12),
                   "midpoint-low-B":midpoint_extrapolation(12,(1,2,3,4,6,17))})
    prior=json.loads(gzip.decompress((HERE/"affine-output-p12.json.gz").read_bytes()))
    rows=[];scores={}
    with mp.workprec(1024):
        T=mp.mpf(1)/8;W=268
        systems=test_systems()+extra_systems()
        systems=[(n,[mp.mpf(1)/4],f,lambda t:[1/(1+3*mp.exp(-t))]) if n=="logistic" else (n,y,f,e) for n,y,f,e in systems]
        diff=lambda a,b:max(abs(x-y) for x,y in zip(a,b))
        for label,(A,b) in tables.items():
            N=W//len(b);hi=prepare(A,b,1024,False)
            refs={s[0]:solve_prepared(hi,s,T,N,1024) for s in systems}
            for q in (24,53,113):
                a1=[[stored(x,q) for x in row] for row in A];b1=[stored(x,q) for x in b]
                z,ij,cost=repair(a1,b1);H,J=encode(b1,z,q);Z=[h+l for h,l in zip(H,J)]
                assert sum(bool(x) for x in J)<=2
                rH=residuals(a1,H);rZ=residuals(a1,Z)
                scores[label+"/"+str(q)]={"extra_words":sum(bool(x) for x in J),
                    "recast":list(map(str,[rH[0][0],rH[1][0]])),
                    "split":list(map(str,[rZ[0][0],rZ[1][0]]))}
                hiH=prepare(a1,H,1024,False);hiZ=prepare(a1,Z,1024,False)
                lo=prepare(a1,H,q,False);zeros=[Q(0)]*len(b)
                for s in systems:
                    p=next(r for r in prior["rows"] if r["method"]==label and r["q"]==q and r["model"]==s[0])
                    ref=refs[s[0]];truth=s[-1](T)
                    a=solve_prepared(hiH,s,T,N,1024);b_=solve_prepared(hiZ,s,T,N,1024)
                    vals={"recast_storage":diff(ref,a),"split_storage":diff(ref,b_)}
                    for tag,L,r in (("recast",zeros,a),("split",J,b_)):
                        for acc in ("serial","exactdot"):
                            y=solve_words(lo,L,s,T,N,q,acc=="exactdot")
                            vals[tag+"_"+acc+"_total"]=diff(truth,y)
                            vals[tag+"_"+acc+"_arithmetic"]=diff(r,y)
                    rows.append(dict(p,**{k:mp.nstr(v,20) for k,v in vals.items()}))
            print(label,flush=True)
            dump_panel(HERE/"two-word-repair-p12.json.gz",dict(rows=rows,scores=scores))
if __name__=="__main__":main()
