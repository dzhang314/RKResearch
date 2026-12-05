#!/usr/bin/env python3
"""Exact relative-noise transfer polynomials for direct Butcher increments.
Coefficients are exact or separately rounded. h is a power of two, f=zY
evaluated exactly on scalar test; final state addition is excluded."""
from pathlib import Path
import sys,json,math,importlib.util
import gmpy2 as G
Q=G.mpq
H=Path(__file__).resolve().parent
def add(a,b):
    r=[Q(0)]*max(len(a),len(b))
    for i,v in enumerate(a):r[i]+=v
    for i,v in enumerate(b):r[i]+=v
    return r
def sc(a,b):return [Q(b)*v for v in a]
def mul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:r[i+j]+=x*y
    return r
def val(p,x):
    r=Q(0)
    for a in reversed(p):r=r*x+a
    return r
def Z(p):return [Q(0)]+p
def power2(x):
    v=Q(x);a=abs(int(v.numerator));b=int(v.denominator)
    return bool(a and a&(a-1)==0 and b&(b-1)==0)
def sparse(T):
    A,b=T;return [[(j,Q(v))for j,v in enumerate(row[:i])if v]for i,row in enumerate(A)],[(j,Q(v))for j,v in enumerate(b)if v]
def tape_polys(T,oracle=False,mask=True):
    rows,bw=sparse(T);s=len(rows);b=[Q(0)]*s
    for i,v in bw:b[i]=v
    P=[]
    for row in rows:
        t=[Q(0)]
        for j,a in row:t=add(t,sc(P[j],a))
        P.append(add([Q(1)],Z(t)))
    W=[[Q(0)]for i in range(s)]
    for i in reversed(range(s)):
        t=[b[i]]
        for j in range(i+1,s):
            A=dict(rows[j])
            if i in A:t=add(t,sc(W[j],A[i]))
        W[i]=Z(t)
    fs=[]
    def push(lab,x,g):
        p=mul(x,g);assert p[0]==0
        p=p[1:] or [Q(0)]
        fs.append((lab,p))
    for i,row in enumerate(rows):
        t=[Q(0)]
        for k,(j,a) in enumerate(row):
            x=Z(sc(P[j],a))
            if not(mask and power2(a)):push('stageproduct',x,W[i])
            t=add(t,x)
            if k:push('stagesum',t,W[i])
        if row:push('stageadd',P[i],W[i])
        if oracle:push('oracleStore',P[i],W[i])
    t=[Q(0)]
    for k,(j,a) in enumerate(bw):
        x=Z(sc(P[j],a))
        if not(mask and power2(a)):push('outputproduct',x,[Q(1)])
        t=add(t,x)
        if k:push('outputsum',t,[Q(1)])
    return fs
def integral_negative(p):
    # Squared norm of polynomial under uniform x in [-1,0].
    r=mul(p,p);return sum(v*((-1)**i)/Q(i+1)for i,v in enumerate(r))
def measures(T):
    P=tape_polys(T);Pa=tape_polys(T,oracle=True);Pnomask=tape_polys(T,mask=False)
    def ss(f):return sum((f(p)for _,p in P),Q(0))
    def ss1(f,Pt):return sum((f(p)for _,p in Pt),Q(0))
    C0out=sum((p[0]**2 for l,p in P if l.startswith('output')),Q(0))
    C0stage=sum((p[0]**2 for l,p in P if l=='stageadd'),Q(0))
    A,b=T;bb=[Q(x)for x in b if x];pref=[];z=Q(0)
    for v in bb:z+=v;pref.append(z)
    # Explicit sanity formula for the small-z constant.
    assert C0out==sum(x*x for x in bb if not power2(x))+sum(x*x for x in pref[1:])
    assert C0stage==sum(Q(x)**2 for i,x in enumerate(b)if any(A[i][:i]))
    bb0=sum(x*x for x in bb)
    out={'outputEnergy':C0out,'stageAddEnergy':C0stage,'smallStepEnergy':C0out+C0stage,
         'smallStepWithOracle':C0out+C0stage+bb0,'circleEnergy':ss(lambda p:sum(v*v for v in p)),
         'negativeIntervalEnergy':ss(integral_negative),
         'circleWithOracle':ss1(lambda p:sum(v*v for v in p),Pa),'negativeIntervalWithOracle':ss1(integral_negative,Pa),
         'circleUnmasked':ss1(lambda p:sum(v*v for v in p),Pnomask),'negativeIntervalUnmasked':ss1(integral_negative,Pnomask),
         'bNorm2Energy':bb0,'prefixEnergy':sum(x*x for x in pref[1:]),
         'dotMajorant':bb0+sum(x*x for x in pref[1:]),'sumBSquare':sum(map(abs,bb))**2}
    for k,x in [('minus1_16',Q(-1,16)),('minus1_2',Q(-1,2)),('minus1',Q(-1)),('minus2',Q(-2))]:
        out['energy_'+k]=ss(lambda p:val(p,x)**2)
    assert min(out.values())>=0
    return out
def load(base,baseline=None):
    sys.path.insert(0,str(base));import tables
    out={m:(z['p'],z['family'],z['tab'])for m,z in tables.load().items()}
    if baseline:
        sp=importlib.util.spec_from_file_location('old_baseline',baseline);old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
        for m,tab in old.methods.items():
            p=1 if m=='Euler'else 2 if m in ('Heun','Midpoint')or m.startswith('RK2')else 4 if m.startswith('RK4')else 5
            f='contrived order2'if m.startswith('RK2')else 'six-stage stress' if m.startswith('ERK5')else m
            A,b=tab;T=tuple(tuple(Q(v)for v in row[:i])for i,row in enumerate(A)),tuple(Q(v)for v in b)
            out[m]=(p,f,T)
    return out
def main(base,baseline):
    out={}
    for m,(p,f,T)in load(base,baseline).items():
        E=measures(T)
        out[m]={'order':p,'family':f,'stages':len(T[1]),'squaredExact':{k:str(v)for k,v in E.items()},'rms':{k:math.sqrt(float(v))for k,v in E.items()}}
        print(m,'Cout Cstage E0 circle neginterval',*[float(f'{out[m]["rms"][k]:.6g}')for k in ('outputEnergy','stageAddEnergy','smallStepEnergy','circleEnergy','negativeIntervalEnergy')],flush=True)
    (H/'energy-scores.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()if len(sys.argv)>2 else None)
