from tableau import build
from rooted import graft,multi,phi_stage,phi_vec,density,key,dot,Z,O

def rec(name,enum,phi):
    A,b,_=build()
    v=phi(A)
    total=0; fail=0; largest=Z; sample=None
    for n,seq in enumerate(enum(12)[1:],1):
        for t in seq:
            e=dot(b,v(t))-O/density(t)
            if n<=11:
                assert 0 in e and e.rad()<O/10**93,(n,t,e)
                total+=1
                largest=max(largest,e.rad().upper())
            elif 0 not in e:
                fail+=1
                if sample is None:sample=(key(t),e)
    c=()
    for i in range(11):c=(c,)
    e=dot(b,v(c))-O/density(c)
    assert 0 not in e and total==3047 and sample is not None
    print(name,"all original through eleven",total,"; outward radii max < 1e-93; size-twelve failures",fail)
    print(name,"exact separation: size-twelve chain",e.str(22),"; another witness",sample[0],sample[1].str(20))
    return fail,e
if __name__=="__main__":
    a,x=rec("graft+stage",graft,phi_stage)
    b,y=rec("multisets+vectors",multi,phi_vec)
    assert a==b and x.overlaps(y)
