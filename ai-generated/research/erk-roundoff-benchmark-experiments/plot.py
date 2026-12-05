#!/usr/bin/env python3
from pathlib import Path
import json
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import LogLocator, FuncFormatter, MultipleLocator
import numpy as np
base=Path(__file__).resolve().parent
dat=json.loads((base/'results.json').read_text())['results']
byname={d['method']:d for d in dat}
systems=[('decay','Linear decay','#1d6ba6'),('rotation','Damped rotation','#c05a26'),('nonlinear','Nonlinear decay','#14806b')]
groups=[('Ordinary / other RK2','o',['Euler','Heun','Midpoint','RK2 a=100','RK4','RK4 3/8']),
        ('Cancelling RK2','s',['RK2 a=0.1','RK2 a=0.01','RK2 a=0.001','RK2 a=0.000001']),
        ('Same-polynomial ERK5','^',['ERK5 u=0.3','ERK5 u=10','ERK5 u=100'])]
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10.5,'axes.titleweight':'bold','axes.labelcolor':'#203650','xtick.color':'#40556d','ytick.color':'#40556d'})
def decorate(ax):
    ax.set_axisbelow(True)
    ax.grid(True,which='major',color='#e2e8f0',linewidth=.8)
    for spine in ax.spines.values():spine.set_color('#cbd5e1')
fig,axes=plt.subplots(2,1,figsize=(6,8.5),dpi=180,sharex=True)
fig.subplots_adjust(top=.785,left=.19,right=.96,bottom=.105,hspace=.28)
fig.text(.19,.958,'Roundoff in actual ODE solves',fontsize=19.2,weight='bold',color='#182d45')
fig.text(.19,.922,'13 tableaux · 64 starts · 32 steps each',fontsize=10.7,color='#40556d')
fig.legend([Line2D([0],[0],color=c,lw=3) for _,_,c in systems],[l for _,l,_ in systems],loc='upper left',bbox_to_anchor=(.172,.899),frameon=False,fontsize=8.7,ncol=3,columnspacing=1.1,handlelength=1.25)
fig.legend([Line2D([0],[0],marker=m,ls='none',color='#53657a',markerfacecolor='#53657a',markersize=5.8) for _,m,_ in groups],
           ['Standard / other','Cancelling RK2','Same R, ERK5'],loc='upper left',bbox_to_anchor=(.172,.872),frameon=False,fontsize=8.4,ncol=3,columnspacing=1.0,handlelength=1.1)
for ax,prec,eps,ylo,yhi in zip(axes,['float32','float64'],[2**-24,2**-53],[4e-9,1e-26],[.12,2e-10]):
    for key,_,color in systems:
        for label,marker,names in groups:
            x=np.array([byname[n]['diskScore'] for n in names])
            y=np.array([byname[n]['systems'][key][prec]['peak'] for n in names])
            if marker!='o':
                ax.plot(x,y,ls='-' if marker=='s' else '--',color=color,alpha=.55,lw=.9,zorder=2)
            ax.scatter(x,y,c=color,marker=marker,s=26 if marker!='o' else 22,edgecolors='white',linewidths=.45,zorder=4)
    x=np.array([4.2,6e6]);ax.plot(x,eps*x,ls=(0,(2,3)),color='#99a5b4',lw=1.15,zorder=1)
    ax.set(xscale='log',yscale='log',xlim=(3.8,6e6),ylim=(ylo,yhi))
    ax.set_title('Single precision (float32)' if prec=='float32' else 'Double precision (float64)',loc='left',fontsize=13,color='#243b53',pad=8)
    ax.set_ylabel('Median peak relative error',fontsize=10.2)
    ax.yaxis.set_major_locator(LogLocator(base=10,numticks=9))
    decorate(ax)
axes[0].annotate('Smaller a → larger cancellation',(3.999999e6,0.0346),xytext=(0.47,.56),textcoords='axes fraction',fontsize=9.0,color='#394e64',ha='left',
                 arrowprops=dict(arrowstyle='-',color='#708296',lw=.9))
e=byname['Euler']['systems']['decay']['float64']['peak']
axes[1].annotate('Euler decay: unusually exact\nin binary arithmetic',(5,e),xytext=(.18,.13),textcoords='axes fraction',fontsize=8.3,color='#52657a',
                 arrowprops=dict(arrowstyle='-',color='#708296',lw=.75))
axes[1].set_xlabel('Weighted roundoff score on unit tangent disk (log scale)',fontsize=10.5,labelpad=7)
fig.text(.19,.025,'Gray dotted line: score × unit roundoff (scale reference, not a bound).',fontsize=8.1,color='#52657a')
fig.savefig(base/'roundoff-vs-score.png',facecolor='white')
plt.close(fig)
# Fine-scale comparison: standard methods, same normalization, actual errors.
names=['Euler','Heun','Midpoint','RK4','RK4 3/8','ERK5 u=0.3']
labels=['Euler','Heun','Midpoint','Classical RK4','Three-eighths','ERK5 (u = 0.3)']
fig,ax=plt.subplots(figsize=(6.2,4.7),dpi=180)
fig.subplots_adjust(top=.76,left=.31,right=.91,bottom=.18)
fig.text(.075,.94,'Zoom: ordinary tableaux',fontsize=20,weight='bold',color='#182d45')
fig.text(.075,.882,'Float32 · median peak relative state error',fontsize=11.5,color='#40556d')
fig.legend([Line2D([],[],color=c,marker='o',ls='none',markersize=6) for _,_,c in systems],[l for _,l,_ in systems],loc='upper left',bbox_to_anchor=(.06,.84),frameon=False,ncol=3,fontsize=9.5,columnspacing=1.2,handlelength=1)
yy=np.arange(len(names))
for ds,(key,label,color) in zip([-.20,0,.20],systems):
    x=[byname[n]['systems'][key]['float32']['peak']*1e8 for n in names]
    ax.scatter(x,yy+ds,c=color,s=30,edgecolors='white',linewidths=.55,zorder=4)
ax.set(xlim=(0,6.5),ylim=(-.55,len(names)-.45))
ax.invert_yaxis()
ax.set_yticks(yy,labels=[f'{l}   ({byname[n]["diskScore"]:.1f})' for n,l in zip(names,labels)])
ax.xaxis.set_major_locator(MultipleLocator(1))
decorate(ax)
ax.set_xlabel('Measured error (× 10⁻⁸)',labelpad=6)
fig.text(.075,.047,'Numbers in parentheses: the disk benchmark score. Smaller is better.',fontsize=9.4,color='#40556d')
fig.savefig(base/'ordinary-tableau-roundoff-zoom.png',facecolor='white')
plt.close(fig)
