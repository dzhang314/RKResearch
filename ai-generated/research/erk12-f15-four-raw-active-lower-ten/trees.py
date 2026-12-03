from attach import build
from profiles import graft,multi,phi_stage,phi_vec,density,dot,Z,O
def rec(name,enum,phi):
    A,b,_=build()
    v=phi(A)
    kk=[0]*11;fails=[0]*11
    defect=None
    for n,seq in enumerate(enum(11)[1:],1):
        for t in seq:
            e=dot(b,v(t))-O/density(t)
            kk[n-1]+=1
            if n<=10:assert 0 in e and e.rad()<O/10**75,(n,t,e)
            elif 0 not in e:fails[n-1]+=1
    c=()
    for i in range(10):c=(c,)
    e=dot(b,v(c))-O/density(c)
    assert 0 not in e
    print(name,"exact checks through ten",sum(kk[:10]),"; size-eleven failures",fails[-1],"; chain",e.str(22))
if __name__=="__main__":rec("graft+stage",graft,phi_stage);rec("multisets+vectors",multi,phi_vec)
