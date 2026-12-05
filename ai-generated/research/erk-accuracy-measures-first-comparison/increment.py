import holdout as ho
from holdout import *
base=Path(__file__).resolve().parent
orig=st.sw.system # holdout assigned f; use original by loading new module
import importlib.util
spec=importlib.util.spec_from_file_location("orig_sweep",Path(st.sw.__file__));origsw=importlib.util.module_from_spec(spec);spec.loader.exec_module(origsw)
def fun(n,y):return ho.f(n,y) if n in ho.names else origsw.system(n,y)
def inc(n,tab,h,x):
    A,b=tab;K=[];d=len(x)
    for i,row in enumerate(A):
        v=[gp.mpfr(0)]*d
        for j in range(i):
            if not A[i][j]:continue
            for k in range(d):v[k]+=A[i][j]*K[j][k]
        y=tuple(x[k]+h*v[k] for k in range(d));K.append(fun(n,y))
    v=[gp.mpfr(0)]*d
    for i in range(len(b)):
        if not b[i]:continue
        for k in range(d):v[k]+=b[i]*K[i][k]
    return tuple(h*v[k] for k in range(d))
cases=[(n,h,origsw.initial[n][:8]) for n,h,*_ in origsw.specs]+[(n,F(1,16),ho.initial[n]) for n in ho.names]
def main():
    out=[]
    for m,tab in methods.items():
        for n,h,xx in cases:
            for j,x in enumerate(xx):
                for divisor in (1,8,64):
                    hh=h/divisor
                    for bits in (11,24,53):
                        with gp.context(precision=bits):
                            t=sw.cast_tableau(tab,hh);xxbit=tuple(sw.cast(v) for v in x)
                            lo=inc(n,t[:2],t[2],xxbit)
                            rnd=tuple(tuple(F(int(gp.mpq(v).numerator),int(gp.mpq(v).denominator)) for v in row) for row in t[0]),tuple(F(int(gp.mpq(v).numerator),int(gp.mpq(v).denominator)) for v in t[1])
                        with gp.context(precision=192):
                            # compare exact increment at the actually representable input
                            t=sw.cast_tableau(tab,hh);ref=inc(n,t[:2],t[2],xxbit)
                            tr=sw.cast_tableau(rnd,hh);rounded=inc(n,tr[:2],tr[2],xxbit)
                            den=norm(fun(n,xxbit))*sw.cast(hh)
                            if not den:continue
                            er=lambda a,b:float(norm(tuple(u-v for u,v in zip(a,b)))/den)*2**bits
                            out.append([m,n,j,divisor,bits,er(lo,ref),er(rounded,ref),er(lo,rounded)])
        print(m,flush=True)
    (base/'increment.json').write_text(json.dumps(out))
if __name__=='__main__':main()
