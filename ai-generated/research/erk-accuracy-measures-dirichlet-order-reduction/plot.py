"""Create a reproducible scientific illustration. Optional: not part of the numerical evidence."""
from pathlib import Path
import json,gzip,math
import numpy as np
import matplotlib;matplotlib.use('Agg')
import matplotlib.pyplot as plt
B=Path(__file__).resolve().parent;cfg=json.load(gzip.open(B/'dirichlet.json.gz'));R=cfg['methods']
oo=json.loads((B/'order4-precision.json').read_text())['methods']
plt.rcParams.update({'font.size':10,'axes.spines.top':False,'axes.spines.right':False,'figure.dpi':145})
fig,(a,b)=plt.subplots(2,1,figsize=(6.8,6.8),layout='constrained')
c=('#005f73','#a34619','#215d98','#a13b65')
for i,(key,label) in enumerate((('matched:1/1000:1/5','u = 1/5'),('matched:1/1000:6/25','u = 6/25'))):
 d=R[key]
 for joint,style in ((False,'--'),(True,'-')):
  t=d['joint_refinement'][:7] if joint else d['fixed_8_intervals'];x=np.array([v[0] for v in t]);y=np.array([v[2] for v in t])
  a.loglog(x,y,color=c[i],marker='o' if joint else None,ms=3,linestyle=style,lw=1.8,label=label+(' · grid + time' if joint else ' · time only'))
a.set(xlabel='Physical step size h',ylabel='Final physical RMS error',title='A. Refining time alone hides boundary order reduction')
a.grid(which='major',alpha=.2);a.legend(fontsize=8,loc='lower right',frameon=False,ncol=2)
xs=sorted((int(k.split('^')[1][1:]),v) for k,v in oo.items() if k.startswith('t=2^-'))
k=np.array([j for j,_ in xs]);b.semilogy(k,[v['one_third_boundary_amplitude']['trunc'] for _,v in xs],color='black',lw=1.5,ls='--',label='Exact arithmetic')
for i,q in enumerate(('11','24','53')):
 b.semilogy(k,[v['one_third_boundary_amplitude']['quad_compare'][q][2] for _,v in xs],marker='o',ms=3,lw=1.7,color=c[i],label=q+' binary bits')
b.set(xlabel='k with second stage time c₂ = 2⁻ᵏ   (larger k → larger coefficients)',ylabel='Final physical RMS error',title='B. Four-stage order four: roundoff reverses the ranking')
b.grid(which='major',alpha=.2);b.legend(fontsize=8,frameon=False,ncol=2)
fig.savefig(B/'boundary-forcing.png',dpi=145)
