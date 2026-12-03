import sys
from q2 import build,A,O,Z,zr,val,dot,nz,P
sys.path.insert(0,str(P))
from rooted import graft,multi,phi_stage,phi_vec,key,density,size
sys.path.pop(0)
from itertools import combinations
def det(M):return sum(M[0][j]*(M[1][(j+1)%3]*M[2][(j+2)%3]-M[1][(j+2)%3]*M[2][(j+1)%3])for j in range(3))
def run(label,gen,rec):
    M,b,S=build()
    ev=rec(M); raw=S["raw"]; K=S["k"]; ds=S["ds"]; D=S["D"];old=S["old"]
    eta=S["eta"];N=S["N"]
    seen=stop=0;first=None;rr=[]
    bank=gen(11)
    for j in range(1,12):
        for t in bank[j]:
            v=ev(t);p=[dot(q,v[:12])for q in D]
            f=[v[12+i]-val(p,c)for i,c in enumerate(raw[:6])]
            if j<=6:
                v0=O
                for a in t:v0/=density(a)
                for i,c in enumerate(raw):zr(v[12+i]-v0*c**(j-1))
                for i,c in zip((0,7,8,9,10,11),old):zr(v[i]-v0*c**(j-1))
            if j<=8:zr(dot(eta,f))
            if j<=7:
                zr(dot(ds[2][:6],f))
                zr(sum(eta[i]*dot(N[i][:6],f)for i in range(6)))
            if j==7:rr.append((key(t),f))
            e=dot(b,v)-O/density(t)
            if j<=10:zr(e);seen+=1
            elif 0 not in e:
                stop+=1
                if first is None or key(t)<first[0]:first=(key(t),e)
    for u,v,w in combinations(rr,3):
        d=det([[z[i]for i in (0,1,2)]for _,z in (u,v,w)])
        if 0 not in d:break
    else:raise AssertionError("no literal rank three")
    assert seen==1205 and len(bank[11])==1842 and stop>0
    print(label,"actual size-seven rank-three minor",u[0],v[0],w[0],d.str(20))
    print(label,"through ten",seen,"next census",len(bank[11]),"separated",stop,"first true failure",first[0],first[1].str(22))
if __name__=="__main__":
    run("leaf-graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
