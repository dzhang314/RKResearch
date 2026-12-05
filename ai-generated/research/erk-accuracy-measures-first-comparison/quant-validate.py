from holdout import *
import importlib.util
spec=importlib.util.spec_from_file_location('period',Path(__file__).parent/'quant-period.py');P=importlib.util.module_from_spec(spec);spec.loader.exec_module(P)
tested=0
for m,(_,b) in methods.items():
    arr,L=P.data(b)
    for q in (24,53,64,113,127):
        with gp.context(precision=q):
            bq=[gp.mpq(sw.cast(v)) for v in b]
            qactual=gp.mpq((sum(bq)-1)*2**q)
        z=F(0)
        for d,r,k in arr:
            r=r*pow(2,q,d)%d
            z+=k*F((d-r) if 2*r>d else -r,d)
        # These tested precisions all exceed the transients for this ensemble.
        assert z==F(int(qactual.numerator),int(qactual.denominator)),(m,q,z,qactual)
        tested+=1
print('Exact modular defect equals MPFR-rounded consistency defect:',tested,'comparisons')
