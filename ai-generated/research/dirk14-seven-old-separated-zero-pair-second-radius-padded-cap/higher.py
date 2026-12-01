"""True order-12 padded h action at the guarded scalar contact root."""
from contact_box import A,C,atlas,polynomials,evaluators,arb,q,Z,O
from general_cofactor import calculation

def value(a,b,c,d,u):
    V=calculation(a,b,c,d,u,Z,O,lambda x:x.sqrt(),lambda x:x>0 or x<0)
    k=V['k'];A0=V['aff'];A2=V['axis']
    h=-A0[0]/k.check(A2[0])
    B=[V['alpha']-d*h,V['beta'],h]
    return V['compat']([Z]+B)

def certify(L,R,P):
    dd,uu=evaluators(P)
    a,c=arb(q(str(A))),arb(q(str(C)))
    def obj(t):
        return value(a,t,c,dd(t),uu(t))
    C0=obj(arb((L+R)/2))
    s=[1 if x>0 else -1 if x<0 else 0 for x in C0]
    assert all(s)
    print("Actual further padded h action signs at the contact root bracket midpoint",s,flush=True)
    todo=[(L,R,0)]
    formed=0;md=0
    while todo:
        l,r,i=todo.pop()
        try:
            f=obj(arb((l+r)/2)+arb(0,(r-l)/2))
            if all(x*z>0 for x,z in zip(f,s)):
                formed+=1;md=max(md,i);continue
        except ZeroDivisionError:pass
        assert i<18
        m=(l+r)/2
        todo.extend(((l,m,i+1),(m,r,i+1)))
    print("Both genuine padded U h actions are strictly nonzero throughout the exact contact bracket",
          formed,md,flush=True)

if __name__=="__main__":
    P=polynomials()
    L,R,_=atlas(P)
    certify(L,R,P)
