from increment import *
import importlib.util
spec=importlib.util.spec_from_file_location('leakage',Path(__file__).parent/'quant-leakage.py');L=importlib.util.module_from_spec(spec);spec.loader.exec_module(L)
spec=importlib.util.spec_from_file_location('q',Path(__file__).parent/'quant-proxies.py')
# implement rounded directly to avoid module-level dataset regeneration
def rounded(tab,bits):
    with gp.context(precision=bits):
        def conv(x):
            a=gp.mpq(sw.cast(x));return F(int(a.numerator),int(a.denominator))
        return tuple(tuple(conv(x) for x in row) for row in tab[0]),tuple(conv(x) for x in tab[1])
def coeff2(tab):return weights(tab)(((),))
def asymptotic2(tab,q):
    A,b=tab;Ar,br=rounded(tab,q);c=[sum(row) for row in A]
    return (sum((r-x)*v for r,x,v in zip(br,b,c))+sum(b[i]*(Ar[i][j]-A[i][j]) for i in range(len(b)) for j in range(i)))*2**q
def main():
    ms=dict(methods);ms.update(L.pairs)
    scores={}
    for m,t in ms.items():
        a=[float(asymptotic2(t,q)) for q in range(13,66) if q not in (24,53)]
        scores[m]=math.sqrt(sum(x*x for x in a)/len(a))
    (base/'quant-leakage-sampled.json').write_text(json.dumps(scores,indent=2))
    out=[]
    with gp.context(precision=192):
        eps=gp.mpfr(2)**-60
        for m,t in ms.items():
            for n,h,xx in cases:
                for j,x in enumerate(xx[:4]):
                    y=tuple(sw.cast(v) for v in x);f=fun(n,y)
                    # Jacobian-vector product by centered differences, contribution only for normalization
                    plus=fun(n,tuple(a+eps*b for a,b in zip(y,f)));minus=fun(n,tuple(a-eps*b for a,b in zip(y,f)))
                    Jf=tuple((a-b)/(2*eps) for a,b in zip(plus,minus));den=norm(Jf)
                    if den==0:continue
                    for div in (1,8,64):
                        hh=h/div;hmp=sw.cast(hh)
                        qref=sw.cast_tableau(t,hh);ref=inc(n,qref[:2],qref[2],y)
                        for bits in (24,53):
                            rt=rounded(t,bits);Q=sw.cast_tableau(rt,hh)
                            rr=inc(n,Q[:2],Q[2],y);d=sw.cast(sum(rt[1])-1)
                            raw=norm(tuple(a-b for a,b in zip(rr,ref)))
                            residual=norm(tuple(a-b-hmp*d*v for a,b,v in zip(rr,ref,f)))
                            out.append([m,n,j,div,bits,float(raw*2**bits/(hmp*norm(f))) if norm(f) else None,float(residual*2**bits/(hmp*hmp*den)),float(abs(asymptotic2(t,bits)))])
            print(m,flush=True)
    (base/'quant-leakage-test.json').write_text(json.dumps(out))
if __name__=='__main__':main()
