from broad_study import *
# Compare exact-flow formula to independent derivative at t=0 and semigroup for linear.
with gp.context(precision=256):
    eps=gp.mpfr(2)**-70;maxerr=gp.mpfr(0);maxmat=gp.mpfr(0)
    for n,domain,h,T,starts in S.specs:
        for x in starts:
            y=tuple(S.cast(v) for v in x)
            a=S.exact(n,x,F(1,2**70));b=S.exact(n,x,F(-1,2**70))
            derivative=tuple((u-v)/(2*eps) for u,v in zip(a,b))
            err=nrm(tuple(u-v for u,v in zip(derivative,S.f(n,y))))
            maxerr=max(maxerr,err)
        if n in S.LINEAR:
            a=S.transition(n,F(1,16),70);b=S.transition(n,F(1,16),100)
            maxmat=max(maxmat,max(abs(gp.mpfr(u)-gp.mpfr(v)) for r,s in zip(a,b) for u,v in zip(r,s)))
    print('Max exact flow derivative at zero residual, including decimal matrix exponential:',float(maxerr))
    print('Max discrepancy in 70 versus 100 digit matrix exponential:',float(maxmat))
    assert maxerr<gp.mpfr('1e-35') and maxmat<gp.mpfr('1e-65')
    # Verify all prior score definitions on controls; exact principal errors, derivative sensitivity via reverse accumulation.
    prev=json.loads((prior/'refined-scores.json').read_text())
    for m,(p,t) in suite.items():
        if m not in prev:continue
        sc=fast_scores(t,p)
        for name in ('treeL1','treeL2','treeLinf','relativeTreeLinf','orderCond','sumB','absolutePathMajorant','firstPathMoment'):
            assert abs(sc[name]-prev[m][name])<=1e-10*max(1,abs(prev[m][name])),(m,name,sc[name],prev[m][name])
    print('All 12 old method score controls agree with original implementation.')
with gp.context(precision=256):
    maxref=0
    for m in ('Heun','Dormand-Prince 5','Euler extrapolation p=8','Euler geometric p=6'):
        p,t=suite[m]
        for n,domain,h,T,starts in S.specs:
            lo=trajectory(n,t,h,starts[0],int(T/h),192);hi=trajectory(n,t,h,starts[0],int(T/h),256)
            assert lo is not None and hi is not None
            den=nrm(tuple(S.cast(v) for v in starts[0]))
            maxref=max(maxref,max(normalized(a,b,den) for a,b in zip(lo,hi)))
    print('192 vs 256 bit same-tableau trajectories: maximum normalized disagreement',maxref)
    assert maxref<1e-45
