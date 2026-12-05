"""No-fit log expected-RMS ratio R² against equal-error baseline."""
from pathlib import Path
import json,itertools,math,statistics
H=Path(__file__).resolve().parent
d=json.loads((H/'stochastic-results.json').read_text());s=json.loads((H/'energy-scores.json').read_text())
keys=['outputEnergy','smallStepEnergy','circleEnergy','negativeIntervalEnergy','sumBSquare','pointwise','finiteBound']
def report():
    for p in (5,6):
        ms=[m for m,z in s.items()if m in d and z['order']==p and z['family'] not in ('six-stage stress','contrived order2')]
        pairs=list(itertools.combinations(ms,2));v={k:[0.,0.,0]for k in keys}
        for a,b in pairs:
            if s[a]['family']==s[b]['family']:continue
            for cell,A in d[a].items():
                B=d[b][cell];x,y=A['conditionalVarianceMean'],B['conditionalVarianceMean']
                if min(x,y)<=0:continue
                z=cell.split('|')[1];zz={'-1/16':'minus1_16','-1/2':'minus1_2','-1':'minus1','-2':'minus2'}[z];target=.5*math.log(x/y)
                for k in keys:
                    if k=='pointwise':u=s[a]['rms']['energy_'+zz]**2;w=s[b]['rms']['energy_'+zz]**2
                    elif k=='finiteBound':u=A['finiteBound'];w=B['finiteBound']
                    else:u=s[a]['rms'][k]**2;w=s[b]['rms'][k]**2
                    if min(u,w)<=0:continue
                    pred=.5*math.log(u/w);a0=v[k];a0[0]+=(pred-target)**2;a0[1]+=target**2;a0[2]+=1
        print('p',p,'SR log RMS ratio R² vs equal-error baseline, no fit',{k:(round(1-a/b,4),n)for k,(a,b,n)in v.items()if b})
    positive=[3*z['varianceRatioToBound']for q in d.values()for z in q.values()if z['varianceRatioToBound'] is not None and z['conditionalVarianceMean']>0]
    print('SR relative phase model observed/predicted RMS ratio (bound/3)',len(positive),*[round(math.sqrt(sorted(positive)[int((len(positive)-1)*f)]),4)for f in (0,.1,.5,.9,1)])
    for q in (8,16,24,53):
        t=[z['varianceRatioToBound']for D in d.values()for k,z in D.items() if k.startswith(str(q)+'|') and z['varianceRatioToBound']is not None]
        if t:print('q',q,'ratio to finite bound min/median/max',min(t),statistics.median(t),max(t))
if __name__=='__main__':report()
