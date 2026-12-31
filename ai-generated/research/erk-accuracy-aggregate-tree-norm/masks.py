"""Exact state-degree masks and signed affine cancellation calibration."""
from aggregate import *
import json
from pathlib import Path

A4=[[0],[Q(1,2),0],[0,Q(1,2),0],[0,0,1,0]]
b4=[Q(1,6),Q(1,3),Q(1,3),Q(1,6)]
A38=[[0],[Q(1,3),0],[Q(-1,3),1,0],[1,-1,1,0]]
b38=[Q(1,8),Q(3,8),Q(3,8),Q(1,8)]

def direct_step(A,b,h,t,y,beta):
    k=[]
    for row in A:
        ti=t+h*sum(row)
        Y=[yj+h*sum(a*v[j] for a,v in zip(row,k)) for j,yj in enumerate(y)]
        k.append([Y[1],Y[2]+beta*ti**3,ti**2])
    return [yj+h*sum(a*v[j] for a,v in zip(b,k)) for j,yj in enumerate(y)]

def affine():
    out=[]
    # The exclusive grade-five Palm trees: two unary extensions of a
    # two-leaf bush, or one unary extension of a three-leaf bush.
    palm=((((),()),),)
    palm2=(((),(),()),)
    for name,A,b in (("RK4",A4,b4),("3/8",A38,b38)):
        B=augmented(A);w=np.array(b+[Q(-1)],dtype=object)
        rel=[w@tree_features(B,t,False)[0] for t in (palm,palm2)]
        conv=[w@tree_features(B,t,True)[0] for t in (palm,palm2)]
        expected=[Q(1,4),Q(-1,6)] if name=="RK4" else [Q(-1,6),Q(-2,27)]
        assert rel==expected and conv==[x/120 for x in rel]
        assert sum(x*x for x in rel)==(Q(13,144) if name=="RK4" else Q(97,2916))
        for beta in (Q(1,2),Q(-3,4)):
            for N in (1,2,3,4,8,16):
                h=Q(1,N);y=[Q(0)]*3
                for n in range(N):y=direct_step(A,b,h,n*h,y,beta)
                exact=[Q(1,60)+beta/20,Q(1,12)+beta/4,Q(1,3)]
                e=[a-v for a,v in zip(y,exact)]
                coef=(Q(1,240)-beta/120 if name=="RK4" else -Q(1,360)-beta/270)
                assert e==[h**4*coef,0,0]
                out.append([name,str(beta),N,str(e[0])])
    return out

def exclusive_class(t):
    if all(not u for u in t):return "bushy"
    u=t
    while len(u)==1:u=u[0]
    if not u:return "tall"
    if all(not v for v in u):return "palm"
    def degree(u):return max([sum(bool(v) for v in u)]+[degree(v) for v in u])
    d=degree(t)
    return "caterpillar" if d==1 else str(d)

def exclusive_check():
    checks=0
    for A,b in ((A4,b4),(A38,b38)):
        for scaled in (False,True):
            B=augmented(A);w=np.array(b+[Q(-1)],dtype=object)
            z=class_energies(A,b,10,scaled,3)
            for n in range(1,11):
                for key,values in z.items():
                    assert values[n-1]==sum((w@tree_features(B,t,scaled)[0])**2
                                            for t in direct_shapes(n)
                                            if exclusive_class(t)==key)
                    checks+=1
    return checks

def check():
    methods={"RK4":(A4,b4),"3/8":(A38,b38),"Euler":([[0]],[1])}
    reference=json.loads(Path(__file__).with_name("replay.json").read_text())
    # Preserve all unmasked results for three independently replayed controls.
    for name,(A,b) in methods.items():
        for scaled in (False,True):
            z=reference[name]["conventional" if scaled else "relative"]
            assert aggregate(A,b,z["N"],scaled)[0]==list(map(Q,z["squared_norms"]))
    audit=0;records={}
    for name,(A,b) in methods.items():
        records[name]={}
        for na in (False,True):
            for cap in (0,1,2,3):
                for scaled in (False,True):
                    # Exact full-grade comparisons for both normalizations.
                    N=21 if name=="Euler" and not scaled else 10
                    energy,count=aggregate(A,b,N,scaled,cap,na)
                    assert energy[:10]==direct(A,b,10,scaled,cap,na)
                    audit+=10
                    records[name][f"{na}/{cap}/{scaled}"]={"N":N,"small_admitted":count,
                               "squared_norms":[str(e) for e in energy]}
    # Euler relative norm squared counts the admitted trees at grades >=2.
    assert records["Euler"]["False/2/False"]["squared_norms"][-1]=="1563372"
    assert records["Euler"]["True/2/False"]["squared_norms"][-1]=="23282901"
    print(audit,"exact masked Gram/direct comparisons")
    result={"exclusive_comparisons":exclusive_check(),"masked_comparisons":audit,"records":records,"affine_runs":affine()}
    Path(__file__).with_name("masks-replay.json").write_text(json.dumps(result,indent=2)+"\n")

if __name__=="__main__":check()
