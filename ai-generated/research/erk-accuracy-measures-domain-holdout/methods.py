"""Independent rational named methods plus composition/extrapolation controls."""
import sys
from pathlib import Path
prior=Path(__file__).resolve().parent.parent/'erk-accuracy-measures-first-comparison'
if not prior.exists():prior=Path(__file__).resolve().parent.parent/'rk-accuracy-study'
sys.path.insert(0,str(prior))
from holdout import *
new={}
def add(name,p,tab):new[name]=(p,tab)
# independent published classical rational methods
add('Bogacki-Shampine 3',3,old.method([[],[F(1,2)],[0,F(3,4)],[F(2,9),F(1,3),F(4,9)]],[F(2,9),F(1,3),F(4,9),0]))
add('Bogacki-Shampine 2',2,old.method([[],[F(1,2)],[0,F(3,4)],[F(2,9),F(1,3),F(4,9)]],[F(7,24),F(1,4),F(1,3),F(1,8)]))
# Fehlberg pair
rows=[[],[F(1,4)],[F(3,32),F(9,32)],[F(1932,2197),F(-7200,2197),F(7296,2197)],[F(439,216),-8,F(3680,513),F(-845,4104)],[F(-8,27),2,F(-3544,2565),F(1859,4104),F(-11,40)]]
add('Fehlberg 4',4,old.method(rows,[F(25,216),0,F(1408,2565),F(2197,4104),F(-1,5),0]))
add('Fehlberg 5',5,old.method(rows,[F(16,135),0,F(6656,12825),F(28561,56430),F(-9,50),F(2,55)]))
# Cash-Karp pair
rows=[[],[F(1,5)],[F(3,40),F(9,40)],[F(3,10),F(-9,10),F(6,5)],[F(-11,54),F(5,2),F(-70,27),F(35,27)],[F(1631,55296),F(175,512),F(575,13824),F(44275,110592),F(253,4096)]]
add('Cash-Karp 5',5,old.method(rows,[F(37,378),0,F(250,621),F(125,594),0,F(512,1771)]))
add('Cash-Karp 4',4,old.method(rows,[F(2825,27648),0,F(18575,48384),F(13525,55296),F(277,14336),F(1,4)]))
# Dormand-Prince pair, literal seven-stage including FSAL
rows=[[],[F(1,5)],[F(3,40),F(9,40)],[F(44,45),F(-56,15),F(32,9)],[F(19372,6561),F(-25360,2187),F(64448,6561),F(-212,729)],[F(9017,3168),F(-355,33),F(46732,5247),F(49,176),F(-5103,18656)],[F(35,384),0,F(500,1113),F(125,192),F(-2187,6784),F(11,84)]]
add('Dormand-Prince 5',5,old.method(rows,[F(35,384),0,F(500,1113),F(125,192),F(-2187,6784),F(11,84),0]))
add('Dormand-Prince 4',4,old.method(rows,[F(5179,57600),0,F(7571,16695),F(393,640),F(-92097,339200),F(187,2100),F(1,40)]))
# SSPRK3, two-stage third-order impossible; 4-stage SSPRK3, and SSPRK(3,3)
add('SSPRK33',3,old.method([[],[1],[F(1,4),F(1,4)]],[F(1,6),F(1,6),F(2,3)]))
add('SSPRK43',3,old.method([[],[F(1,2)],[F(1,2),F(1,2)],[F(1,6),F(1,6),F(1,6)]],[F(1,6),F(1,6),F(1,6),F(1,2)]))
def compose(tab,weights_):
    A,b=tab;s=len(b);rows=[];out=[]
    for k,w in enumerate(weights_):
        prefix=list(out)
        for i in range(s):rows.append(prefix+[w*a for a in A[i][:i]])
        out.extend(w*z for z in b)
    return old.method(rows,out)
for n in (2,3):
    for m in ('Heun','RK4'):
        p=2 if m=='Heun' else 4
        add(f'{m} equal {n} substeps',p,compose(methods[m],[F(1,n)]*n))
for m in ('Heun','RK4'):
    p=2 if m=='Heun' else 4
    add(f'{m} unequal two substeps',p,compose(methods[m],[F(1,4),F(3,4)]))
# Euler extrapolation, simple exact order-p constructions with increasing stage counts.
# Average each independent n-substep path with Lagrange weights evaluating at 0.
def extrap(ns):
    rows=[];bb=[]
    for n in ns:
        w=math.prod(F(-1,k)/(F(1,n)-F(1,k)) for k in ns if k!=n)
        j=len(rows)
        for i in range(n):rows.append([F(0)]*j+[F(1,n)]*i)
        bb.extend([w/n]*n)
    return old.method(rows,bb)
for p in range(2,9):
    add(f'Euler extrapolation p={p}',p,extrap(tuple(range(1,p+1))))
for p in (3,4,5,6):
    add(f'Euler geometric p={p}',p,extrap(tuple(2**j for j in range(p))))
if __name__=='__main__':
    for m,(p,tab) in new.items():
        w=weights(tab)
        assert all(w(t)==F(1,fac(t)) for n in range(1,p+1) for t in trees(n)),m
        print(m,p,len(tab[1]))
