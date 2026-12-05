from holdout import *
import importlib.util
spec=importlib.util.spec_from_file_location('leakage',Path(__file__).parent/'quant-leakage.py');L=importlib.util.module_from_spec(spec);spec.loader.exec_module(L)
a,b=L.pairs.values()
for n in range(1,4):
    for t in trees(n):assert weights(a)(t)==weights(b)(t),(n,t)
assert scores(a,2)==scores(b,2) or all(scores(a,2)[k]==scores(b,2)[k] for k in ('treeL1','treeLinf','orderCond','sumB'))
def path(tab):
    A,b=tab;v=[]
    for i,row in enumerate(A):v.append(1+sum(abs(row[j])*v[j] for j in range(i)))
    return sum(abs(x)*y for x,y in zip(b,v))
assert path(a)==path(b)==F(13,8)
def ro(t,q):
    with gp.context(precision=q):
        def conv(x):
            y=gp.mpq(sw.cast(x));return F(int(y.numerator),int(y.denominator))
        return tuple(tuple(conv(x) for x in row) for row in t[0]),tuple(conv(x) for x in t[1])
for q in range(2,129):
    ar,br=ro(a,q),ro(b,q)
    assert ar==a
    d2=(weights(br)(((),))-F(1,2))*2**q
    d3=(weights(br)((((),),))-F(1,8))*2**q
    assert abs(d2)==F(1,16) and d2==d3
print('Controlled pair matches all rooted-tree weights through order 3, shortlisted scores, stability polynomial; exact rounding differences verified at 127 precisions.')
