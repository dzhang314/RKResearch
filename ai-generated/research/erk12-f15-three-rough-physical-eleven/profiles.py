"""Independent actual old flags and safe mode growth, with signed outward pivots."""
from tableau import front,rank,zr,val,dot,ar,Z,O
from rooted import graft,multi,phi_stage,phi_vec,size,density

def checker(name,enum,compute):
    A,D,q,old,mu,U,LP=front()
    takes=compute(A)
    ww=[];saf=[[]for _ in range(11)];all7=[];hh9=[]
    for n,seq in enumerate(enum(10)[1:],1):
        for t in seq:
            safe=all(size(u)<=5 for u in t)
            if n>7 and not safe:continue
            phi=takes(t)
            k=O*n/density(t)
            F=[-dot(r,phi)for r in D]+[Z]*(max(n,9)-len(D))
            F[n-1]+=k
            qh=[dot(r,phi)for r in q[2:]]
            if n<=6:
                for v in qh+F:zr(v)
            if n<=7:ww.append(phi)
            if n==7:all7.append(qh)
            if safe:
                saf[n].append(qh)
                if n<=9:
                    for v in F:zr(v)
                else:
                    for c in old:zr(val(F,c))
                    hh9.append(F)
    L=[rank(ww[:j])for j in (17,37,85)]
    S=[rank(sum(saf[7:j+1],[]))for j in (7,8,9)]
    assert L==[8,11,14] and S==[2,3,4] and rank(all7)==3
    assert len(hh9)==142 and rank(hh9)==1
    print(name,"physical ranks through 5/6/7:",L,"; actual safe hyper-ranks through 7/8/9:",S)
    print(name,"full actual grade-seven high rank 3; safe discrepancy onset 10 (142 original K9 checks)")

if __name__=="__main__":
    checker("graft+stage",graft,phi_stage)
    checker("multisets+vectors",multi,phi_vec)
