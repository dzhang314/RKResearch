"""Two independent literal shape/entry recursions, rank, then exact order-nine separator."""
from itertools import combinations
from build import build,A,O,Z,zr,val,dot,det2,nz
from rooted import graft,multi,phi_stage,phi_vec,key,density,size

def replay(label,gen,rec):
    mat,b,S=build()
    D=S["D"];qs=S["Q"];raw=S["raw"]
    old=S["old"];k=S["k"]; eta=S["ds"][1][:6]
    ev=rec(mat)
    bank=gen(10)
    r0=[];r1=[]
    first=None;seen=0;nxt=0
    for j in range(1,11):
        for t in bank[j]:
            v=ev(t)
            p=[dot(q,v[:12])for q in D]
            f=[v[12+i]-val(p,x)for i,x in enumerate(raw[:6])]
            if j<=6:
                rho=O
                for child in t:rho/=density(child)
                for i,c in enumerate(raw):zr(v[12+i]-rho*c**(j-1))
                for i,c in zip((0,7,8,9,10,11),old,strict=True):zr(v[i]-rho*c**(j-1))
            if j==6:
                rr=[dot(q,v[:12])for q in qs]
                zr(rr[2])
                r0.append((key(t),rr[:2]))
            if j==7:
                for k0 in range(4):
                    zr(dot(eta,[c**k0*y for c,y in zip(raw[:6],f,strict=True)]))
                r1.append((key(t),f))
                if all(x==()for x in t):
                    for xx,y in zip(f,k,strict=True):zr(xx-y)
            e=dot(b,v)-O/density(t)
            if j<=9:
                zr(e);seen+=1
            elif 0 not in e:
                nxt+=1
                if first is None or key(t)<first[0]:first=(key(t),e)
    for (k0,u),(k1,v) in combinations(r0,2):
        delta=det2(u,v)
        if 0 not in delta:
            src=(k0,k1,delta);break
    else:raise AssertionError("true lower source rank was not attained")
    for (k0,u),(k1,v) in combinations(r1,2):
        hit=None
        for i,j in combinations(range(6),2):
            delta=u[i]*v[j]-u[j]*v[i]
            if 0 not in delta:
                hit=(i,j,delta);break
        if hit is not None:break
    assert hit is not None
    assert seen==486 and len(bank[10])==719 and nxt>0
    print(label,"literal true size-six source rank",src[0],src[1],src[2].str(18))
    print(label,"all 48 actual four-mark profiles, first independent pair",k0,k1,hit[:2],hit[2].str(18))
    print(label,"through nine",seen,"next census",len(bank[10]),"separated",nxt,
                 "first true failure",first[0],first[1].str(22))
if __name__=="__main__":
    replay("leaf-graft",graft,phi_stage)
    replay("multisets",multi,phi_vec)
