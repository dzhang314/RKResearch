from derivatives import *
x=[sc,mu,a,b,r9,r10];rs,j=check(x)
assert all(0 in v and abs(v)<A('1e-118')for v in rs[:4])
assert A('-.779176')<rs[4]<A('-.779175') and A('-.306937')<rs[5]<A('-.306936')
sel=lambda ro,co:M([[j[r,c]for c in co]for r in ro])
i4=[1,3,4,5];i2=[0,2];r4=list(range(4));r2=[4,5]
g=sel(r4,i4);v=sel(r2,i2)-sel(r2,i4)*g.inv()*sel(r4,i2)
assert A('1.03211e-11')<g.det()<A('1.03213e-11')
vs=[v[i,k]for i in range(2)for k in range(2)]
assert all(A(d)<z<A(y)for z,(d,y)in zip(vs,[('20.584','20.586'),('4.491','4.493'),('6.703','6.705'),('1.082','1.084')]))
assert A('-7.81938')<v.det()<A('-7.81936')
print('actual order-thirteen seed: four constrained forward residuals contain zero, absolute bound 1e-118; raw rank minors in (-0.779176,-0.779175), (-0.306937,-0.306936)')
print('dependent coordinates (m,c8/s,c9,c10) forward Jacobian determinant in (1.03211,1.03213)e-11')
print('on the exact two-parameter forward solution surface the rank-minor derivative in (s,c7/s) is [[20.5850,4.4924],[6.7039,1.0832]] to four decimals, determinant in (-7.81938,-7.81936)')
print('independent first variations, not existence of a simultaneous zero and not an order-14 tableau')
