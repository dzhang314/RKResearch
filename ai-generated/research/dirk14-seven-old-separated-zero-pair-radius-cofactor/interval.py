"""Outward certification of the optional-tie cofactor determinant."""
from flint import arb,fmpq,ctx
from cofactor import calculation

ctx.prec=192
Z,O=arb(0),arb(1)
q=fmpq
A,B=q(23,75),q(8,25)
nz=lambda x:x>0 or x<0

def source(a):
    dd=(45331*a-32195)/(143*(477*a-317))
    uu=-39*(7*a-3)*(419903*a-112471)/(1190*(47619*a*a-62446*a+20363))
    return calculation(a,dd,uu,Z,O,lambda x:x.sqrt(),nz)

def val(a):
    res=source(arb(a))
    return res['numerator'],res['denominator']

def box(l,r):
    a=arb((l+r)/2)+arb(0,(r-l)/2)
    res=source(a)
    return res['numerator'],res['denominator']

def signs(maxdepth=18):
    aim=[1 if q>0 else -1 for q in val((A+B)/2)]
    assert all(nz(q)for q in val((A+B)/2)) and aim==[-1,1]
    print("Exact interval target signs",aim,flush=True)
    todo=[(A,B,0)]
    good=0;maxd=0
    while todo:
        l,r,dep=todo.pop()
        try:
            ims=box(l,r)
            ok=all(a*x>0 for a,x in zip(aim,ims))
        except (ZeroDivisionError,AssertionError):
            ok=False
        if ok:
            good+=1
            maxd=max(dep,maxd)
        elif dep>=maxdepth:
            print("Still undecided exact interval",l,r,"depth",dep,flush=True)
            return False
        else:
            m=(l+r)/2
            todo.append((m,r,dep+1));todo.append((l,m,dep+1))
    print("Certified both determinant signs on the whole rational interval with",good,
          "pieces, max depth",maxd,flush=True)
    return True

if __name__=="__main__":
    assert signs()
