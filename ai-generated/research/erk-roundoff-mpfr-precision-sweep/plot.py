from pathlib import Path
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import LogLocator
import numpy as np
from analyze import r,M,S,regular,per_system_corr,med_error
p=Path(__file__).resolve().parent
by={m['method']:m for m in M};bits=np.array(r['bits'])
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10.5,'axes.titleweight':'bold','axes.labelcolor':'#253952','xtick.color':'#40556d','ytick.color':'#40556d'})
fig,axes=plt.subplots(2,1,figsize=(6.3,8.4),dpi=180,gridspec_kw={'height_ratios':[1.2,1]},sharex=True)
fig.subplots_adjust(left=.18,right=.95,top=.745,bottom=.12,hspace=.35)
fig.text(.10,.962,'Roundoff across precision levels',fontsize=19,weight='bold',color='#172b43')
fig.text(.10,.928,'MPFR · 17 ODE systems · 13 tableaux · 38,896 solves',fontsize=10.9,color='#40556d')
styles=[('RK4','Classical RK4','#2367a1','o'),('RK4 3/8','Three-eighths','#2d8878','D'),
        ('RK2 a=0.01','RK2 a=0.01','#bc7623','s'),('RK2 a=0.001','RK2 a=0.001','#bb462d','s'),
        ('RK2 a=0.000001','RK2 a=10⁻⁶','#9a3c70','s'),('ERK5 u=100','ERK5 u=100','#8165ad','^')]
ax=axes[0]
for m,label,col,marker in styles:
    y=[med_error(by[m],b) for b in bits]
    ax.plot(bits,y,c=col,marker=marker,lw=1.6,markersize=4.2,label=label)
ax.plot(bits,2.**(-bits),c='#a9b3c0',ls=(0,(2,2)),lw=1.1)
ax.set(yscale='log',ylim=(1e-37,6),xlim=(2,116))
ax.set_title('Median of the 17 systems’ median peak errors',loc='left',fontsize=12.5,pad=8,color='#233b59')
ax.set_ylabel('Relative state error')
ax.yaxis.set_major_locator(LogLocator(base=10,numticks=9))
fig.legend(*ax.get_legend_handles_labels(),loc='upper left',bbox_to_anchor=(.096,.891),ncol=2,fontsize=9.1,frameon=False,columnspacing=1.8,handlelength=1.6)
ax=axes[1]
for group,label,c in [(M,'All 13 tableaux','#a34b20'),(regular,'Six regular tableaux','#2367a1')]:
    vals=np.array([np.quantile(per_system_corr(group,b),[.25,.5,.75]) for b in bits])
    ax.fill_between(bits, vals[:,0], vals[:,2],color=c,alpha=.13)
    ax.plot(bits,vals[:,1],color=c,lw=2,marker='o',ms=4,label=label)
ax.axhline(0,color='#8996a5',linestyle='-',lw=.9)
ax.set(ylim=(-1,1),xlim=(2,116),yticks=[-1,-.5,0,.5,1])
ax.set_title('Does the score rank measured errors?',loc='left',fontsize=13,pad=8,color='#233b59')
ax.set_ylabel('Spearman rank correlation')
ax.legend(loc='lower right',fontsize=9.4,frameon=False)
ax.set_xticks([4,8,16,24,32,40,53,80,113],labels=['4','8','16','24','32','40','53','80','113'])
ax.set_xlabel('Binary significand precision (bits)',labelpad=6)
for a in axes:
    a.set_axisbelow(True);a.grid(True,which='major',color='#e3e9f1',linewidth=.8)
    for sp in a.spines.values():sp.set_color('#cbd5e1')
fig.text(.10,.036,'Rank plot: median across systems; shaded bands are middle 50%.',fontsize=8.8,color='#52657a')
fig.savefig(p/'mpfr-precision-sweep.png',facecolor='white')
