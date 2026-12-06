#!/usr/bin/env python3
"""Moderate/larger steps, no true-flow reference: same-map arithmetic errors only."""
from benchmark_analytic import *

def main():
    cells=[]
    for i in IDS:
        sp=S[i];P=AnalyticProgram(sp);c=REF[i]
        for r in c['references']:
            if r['div']!=2:continue
            t=Q(r['t']);y=tuple(map(Q,r['y']));H=2*Q(r['h'])
            for mul in (1,2):
                h=H*mul
                for p in (8,16):
                    q=p//2;mode=f'head-{q}';ideal,g0=separated(P,sp,t,y,h,p,mode,576);x,wx,g1=safe(P,sp,t,y,h,p,q,576)
                    high=dict(index=i,id=c['id'],domain=c['domain'],mul=mul,state=r['state'],p=p,oldGuard=g0,newGuard=g1)
                    if ideal is not None and x is not None:
                        den=norm(ideal)
                        with G.context(precision=256):d=norm(dif(ideal,x))/den;floor=(64*norm(dif(ideal,x))+(1+den)*G.mpfr(2)**-500)/den
                        assert d<G.mpfr(2)**-400,(i,mul,p,lg(d));high['log2Difference']=lg(d)
                    else:floor=None
                    rows=[]
                    for bits in (11,24,53,113):
                        a,ga=separated(P,sp,t,y,h,p,mode,bits);b,w,gb=safe(P,sp,t,y,h,p,q,bits)
                        row=dict(bits=bits,oldGuard=ga,newGuard=gb,newWork=w,oldWork=separate_work(P,p,mode))
                        if floor is not None:
                            with G.context(precision=256):
                                for k,xx in (('old',a),('new',b)):
                                    if xx is not None:
                                        e=norm(dif(xx,ideal))/den;row[k+'Arithmetic']=lg(e);row[k+'Resolved']=bool(e>16*floor)
                        rows.append(row)
                    cells.append(dict(**high,rows=rows))
    gzwrite(OUT/'stress-cells.json.gz',cells)
    print('high groups',len(cells),'passed',sum('log2Difference'in c for c in cells),'guards',[(c['id'],c['oldGuard'],c['newGuard'])for c in cells if 'log2Difference'not in c])
    for p in (8,16):
        for mul in (1,2):
            for bits in (11,24,53,113):
                r=[a for c in cells if c['p']==p and c['mul']==mul for a in c['rows']if a['bits']==bits];z=[a['oldArithmetic']-a['newArithmetic']for a in r if a.get('oldResolved')and a.get('newResolved')];print(p,mul,bits,len(z),'of',len(r),'gain',median(z)if z else None,'wins',sum(x>0 for x in z),'losses',sum(x<0 for x in z),flush=True)
if __name__=='__main__':main()
