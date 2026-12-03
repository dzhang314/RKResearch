"""Two independent literal shape enumerators and stage recursions; not a residual fit."""
from itertools import combinations
from raw_ex import build,A,O,Z,zr,val,dot,det2,nz
from rooted import graft,multi,phi_stage,phi_vec,key,density,size

def replay(label,gen,rec):
    mat,b,F=build()
    D,Q,raw,eta=map(F.__getitem__,("D","Q","raw","eta"))
    ev=rec(mat); bank=gen(11)
    p6=[];p7=[];fail=[];cleared=0
    for j in range(1,12):
        for t in bank[j]:
            v=ev(t)
            p=[dot(q,v[:12])for q in D]
            f=[v[12+i]-val(p,x)for i,x in enumerate(raw[:6])]
            if j<=6:
                rho=O
                for child in t:rho/=density(child)
                for i,c in enumerate(raw):zr(v[12+i]-rho*c**(j-1))
                for i,c in zip(F["phys"],F["old"],strict=True):zr(v[i]-rho*c**(j-1))
            if j==6:
                q=[dot(a,v[:12])for a in Q]
                zr(q[2]);p6.append((key(t),q[:2]))
            if j==7:
                p7.append((key(t),f))
                for r in range(4):zr(dot(eta,[raw[i]**r*f[i]for i in range(6)]))
                zr(dot(F["ds"][2][:6],f))
            if j==8:
                zr(dot(eta,f))
            e=dot(b,v)-O/density(t)
            if j<=10:zr(e);cleared+=1
            elif 0 not in e:fail.append((key(t),e))
    low=next((x,y,Dm)for (x,u),(y,v) in combinations(p6,2)if 0 not in (Dm:=det2(u,v)))
    actual=next((x,y,i,j,Dm)for (x,u),(y,v) in combinations(p7,2)
                for i,j in combinations(range(6),2) if 0 not in (Dm:=u[i]*v[j]-u[j]*v[i]))
    assert cleared==1205 and len(bank[11])==1842 and fail
    fail.sort(key=lambda x:x[0])
    print(label,"original old-six low rank",low[0],low[1],low[2].str(19))
    print(label,"actual size-seven rank",actual[:4],actual[-1].str(19))
    print(label,"1205 through ten; size eleven",len(bank[11]),"separated failures",len(fail),fail[0][0],fail[0][1].str(22))
if __name__=="__main__":
    replay("leaf-graft",graft,phi_stage)
    replay("multisets",multi,phi_vec)
