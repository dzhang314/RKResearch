"""Two independent actual rooted recursions through order eleven and first failure at twelve."""
from itertools import combinations
from raw11 import build,O,Z,dot,val,det2,check0
from rooted import graft,multi,phi_stage,phi_vec,key,density,size

def replay(label,gen,rec):
    mat,b,S=build()
    D,Q,raw,eta=map(S.__getitem__,("D","Q","raw","eta"))
    ev=rec(mat);bank=gen(12)
    low=[];seventh=[];fail=[];clear=0; high_pair={}
    for j in range(1,13):
        for t in bank[j]:
            v=ev(t)
            p=[dot(row,v[:12])for row in D]
            f=[v[12+i]-val(p,c)for i,c in enumerate(raw)]
            if j<=6:
                k=O
                for a in t:k/=density(a)
                for i,c in enumerate(raw):check0(v[12+i]-k*c**(j-1))
                for i,c in zip(S["phys"],S["old"],strict=True):check0(v[i]-k*c**(j-1))
            if j==6:
                q=[dot(a,v[:12])for a in Q]
                check0(q[2]);low.append((key(t),q[:2]))
            if j==7:
                seventh.append((key(t),f))
                for m in range(4):check0(dot(eta,[c**m*x for c,x in zip(raw,f,strict=True)]))
                k=key(t)
                if k in ("[[][][][][][]]","[[[][][][]][]]"):
                    high_pair[k]=dot(Q[2],v[:12])*int(density(t)//7)
            if j<=9:
                check0(dot(S["ds"][1],f))
            if j<=8:
                check0(dot(S["ds"][2],f))
            if j<=7:
                check0(dot(S["ds"][3],f))
            r=dot(b,v)-O/density(t)
            if j<=11:check0(r);clear+=1
            elif 0 not in r:fail.append((key(t),r))
    a,b,lo=next((x,y,d)for (x,u),(y,v) in combinations(low,2)if 0 not in(d:=det2(u,v)))
    g=next((x,y,i,j,d)for (x,u),(y,v) in combinations(seventh,2)for i,j in combinations(range(6),2)
           if 0 not in(d:=u[i]*v[j]-u[j]*v[i]))
    h=high_pair["[[][][][][][]]"]-high_pair["[[[][][][]][]]"]
    assert 0 not in h
    assert clear==3047 and len(bank[12])==4766 and fail
    fail.sort(key=lambda v:v[0])
    print(label,"original size-six actual source minor",a,b,lo.str(18))
    print(label,"original size-seven rank minor",g[:4],g[-1].str(20))
    print(label,"genuine high safe-pair print",h.str(20))
    print(label,"3047 through eleven; size twelve",len(bank[12]),"separated failures",len(fail),fail[0][0],fail[0][1].str(24))
if __name__=="__main__":
    replay("leaf-graft",graft,phi_stage)
    replay("multisets",multi,phi_vec)
