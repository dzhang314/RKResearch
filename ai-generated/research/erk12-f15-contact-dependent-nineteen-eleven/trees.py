"""Independent original tree recursions, with strict next-order separation."""
from sys import path
from reduced import P,dot
from physical import build,nz,Z,O,zr
path.insert(0,str(P))
from rooted import density,graft,key,multi,phi_stage,phi_vec
path.pop(0)

def run(label,enum,calc):
    A,b,Q=build()
    D,hook,old,raw,lam,N,ds,G=Q
    bank=enum(12)
    f=calc(A)
    n0,n1=0,0
    failures=[]
    for n in range(1,13):
        for t in bank[n]:
            F=f(t)
            e=dot(b,F)-O/density(t)
            if n<=11:
                zr(e)
                n0+=1
            else:
                n1+=1
                if 0 not in e:
                    failures.append((key(t),e))
    assert n0==3047 and n1==4766 and failures
    k,v=min(failures,key=lambda p:p[0])
    chain=()
    for j in range(11):chain=(chain,)
    defect=nz(dot(b,f(chain))-O/density(chain))
    print(label,"all through11",n0,"size12 inputs",n1,"separated failures",len(failures))
    print("lex-first separated",k,v.str(22),"; true size12 chain",defect.str(22))

if __name__=="__main__":
    run("graft + scalar",graft,phi_stage)
    run("multisets + vectors",multi,phi_vec)
