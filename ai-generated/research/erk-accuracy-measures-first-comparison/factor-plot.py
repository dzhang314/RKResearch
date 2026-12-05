import importlib.util
from factors import *
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
spec=importlib.util.spec_from_file_location('robust',B/'factor-robustness.py');ro=importlib.util.module_from_spec(spec);spec.loader.exec_module(ro)
Q=json.loads((B/'quant-proxies.json').read_text())
sel=[('Tree error ℓ₁','treeL1'),('Tree error ℓ∞','treeLinf'),('Output weight ℓ₁','sumB'),('Absolute path sum','absolutePathMajorant'),('Order-condition sensitivity','orderCond'),('Binary consistency defect RMS','quantConsistencyRMS')]
P=json.loads((B/'quant-period-results.json').read_text())
for m in Q:Q[m]['quantConsistencyRMS']=P[m]['rms']
A=np.array([[cor(ranks([float(f'{Q[m][k]:.12g}') for m in M]),ro.axes[:,j]) for j in range(3)] for label,k in sel])
block=ro.blockload@ro.rot
fig,ax=plt.subplots(1,2,figsize=(11,6),gridspec_kw={'width_ratios':[1,1.6]},layout='constrained')
x=np.arange(1,9);ax[0].bar(x,e[:8],color=['#337eb4']*3+['#b7cbd9']*5,label='Observed')
ax[0].plot(x,np.quantile(null,.95,axis=0)[:8],'o--',color='#b95842',label='Permutation 95th percentile')
ax[0].set(xlabel='Principal direction',ylabel='Fraction of rank variance',xticks=x,ylim=(0,.42),title='Three dimensions stand out');ax[0].legend(loc='upper right',fontsize=8)
ax[0].text(.97,.71,'Top 3: 71%',transform=ax[0].transAxes,ha='right',fontsize=14,fontweight='bold')
D=np.vstack([block,A]);labels=blocks+[lab for lab,_ in sel]
im=ax[1].imshow(D,vmin=-1,vmax=1,cmap='RdBu',aspect='auto')
ax[1].set_xticks([0,1,2],['Arithmetic','Truncation','Quantization'],rotation=25,ha='right');ax[1].set_yticks(range(len(labels)),labels,fontsize=9)
ax[1].axhline(len(blocks)-.5,color='black',lw=1.3)
for i in range(D.shape[0]):
    for j in range(3):
        val=D[i,j];ax[1].text(j,i,f'{val:+.2f}',ha='center',va='center',color='white' if abs(val)>.6 else '#202020',fontsize=10)
ax[1].set_title('Rotated axes and mathematical proxies')
fig.colorbar(im,ax=ax[1],shrink=.8,label='Correlation')
fig.suptitle('Empirical accuracy directions in 45 RK tableaux',fontsize=16,fontweight='bold')
fig.savefig(B/'accuracy-factors.png',dpi=180)
