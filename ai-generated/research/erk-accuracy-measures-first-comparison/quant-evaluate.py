from factors import *
from math import isfinite
from collections import defaultdict
Q=json.loads((B/'quant-proxies.json').read_text())
ks=['nondyadicB','nondyadicA','quantConsistencyRMS','quantConsistencyMax','quantOrderRMS','quantOrderMax','quantWeightRMS']
# reconstruct orthogonal axes from factor-robustness.py dynamic import
import importlib.util
spec=importlib.util.spec_from_file_location('robust',B/'factor-robustness.py');ro=importlib.util.module_from_spec(spec);spec.loader.exec_module(ro)
print('Coefficient quantization proxies on the rotated axes, held-out precisions 24/53')
for k in ks:
    x=ranks([float(f'{Q[m][k]:.12g}') for m in M])
    r2=np.mean([loo_r2(x[None,:],w) for a,n,w in F if a=='coefficient quantization'])
    print(k,np.round([cor(x,ro.axes[:,j]) for j in range(3)],3), 'quantization LOO R2',round(r2,3))
P=json.loads((B/'quant-period-results.json').read_text())
assert all(P[m]['rms'] is not None for m in M)
x=ranks([float(f'{P[m]["rms"]:.12g}') for m in M])
print('exact long-run RMS',np.round([cor(x,ro.axes[:,j]) for j in range(3)],3),'quantization LOO R2',round(np.mean([loo_r2(x[None,:],w) for a,n,w in F if a=='coefficient quantization']),3))
