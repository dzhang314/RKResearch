#!/usr/bin/env python3
"""Build denominator-cleared physical head coefficients as integer polynomials."""
from pathlib import Path
from sympy import symbols, Poly, QQ, Integer, cancel
import json
D=Path(__file__).resolve().parent
w=symbols('w')
O=Integer(1)
zero=Integer(0)
head=json.loads((D.parent/'erk11-seventeen-double-real'/'head.json').read_text())
dA=48*(w-1)
dB=48*w*w*(w-1)*(w-2)**2
nv=lambda xs:sum(Integer(v) if isinstance(v,int) else QQ(v).numerator/Integer(QQ(v).denominator)*w**j
                 for j,v in enumerate(xs))
# The explicit sum below handles rational strings and their powers, including integer strings.
def series(xs):
    return sum(O*QQ(v).numerator/QQ(v).denominator*w**j for j,v in enumerate(xs))
def read(q):
    return series(q[0])/series(q[1])
def lean(P):
    p=Poly(cancel(P),w,domain='ZZ')
    if p.is_zero:return '[]'
    vals=[int(p.nth(k)) for k in range(p.degree()+1)]
    return '['+', '.join(str(a) if a>=0 else f'({a})' for a in vals)+']'
def arr(ls):return '#['+', '.join(ls)+']'
low0=[[],[2*O/3],[O/4,3*O/4],[O,-3*O,4*O],[-O,6*O,-4*O,O],[
    w*(4*w*w-13*w+12)/12, -3*w*w*(w-2)/4, w*w*(w-1)/3,
    -w*w*(w-3)*(w-1)/12, w*w*(w-2)*(w-1)/12],[
    (4*w**3-27*w*w+38*w-12)/12, -3*w*(w*w-6*w+4)/4, w*(w*w-6*w+2)/3,
    -w*(w-1)*(w*w-6*w+6)/12, w*(w-4)*(w-1)**2/12,O]]
m=-(w*w-6*w+4)/(w*(w-2))
low=low0[:6]+[[(y+m*x)/(1+m) for x,y in zip(low0[5]+[zero],low0[6])]]
B0=[[zero]+[read(q)for q in l]for l in head['B']]
B=B0[:5]+[[x-m*y for x,y in zip(B0[5],B0[6])],[(1+m)*x for x in B0[6]]]
Adata=arr(arr(lean(dA*x) for x in r+[zero]*(7-len(r)))for r in low)
Bdata=arr(arr(lean(dB*B[i][k]) for i in range(7))for k in range(6))
Lstar=[zero,zero,60*w,-20*(3*w+2),15*(w+3),-12*O]
print('import HeadTreeCover\n\nnamespace ERK11HeadNumerators')
print('abbrev P := List Int')
print('def Adata : Array (Array P) := '+Adata)
print('def Bdata : Array (Array P) := '+Bdata)
print('def dA : P := '+lean(dA))
print('def dB : P := '+lean(dB))
print('def Ldata : Array P := '+arr(lean(x) for x in Lstar))
print('end ERK11HeadNumerators')
