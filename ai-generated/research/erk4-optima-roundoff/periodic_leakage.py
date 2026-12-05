"""Exact Q1/Q2 format periodicity for the short rational relative-L1 approximant.

For a rational coefficient in binade [2^e,2^(e+1)), the normalized relative
quantizer's *absolute* perturbation delta=2^q*(fl_q(c)-c) is periodic once the
scaled denominator is odd. Ties are absent for a nondyadic rational. A
same-binade boundary rounding remains on the same grid (endpoint included).
Then the leading two order-condition errors are u L1 and u L2+u² Q2.
"""
import json,math
from fractions import Fraction as F
from tableaux import reconstruct,casttable,roundT,flat
from pathlib import Path
import gmpy2 as G
def pow2(k):return F(2)**k
def v2(n):return (n&-n).bit_length()-1
def exponent(v):
    v=abs(F(v));assert v>0
    k=v.numerator.bit_length()-v.denominator.bit_length()
    return k if pow2(k)<=v else k-1
T=casttable(reconstruct(F(2,5),F(3,5)))
period=60;qs=list(range(4,4+period))
for c in flat(T):
    if not c:continue
    den=int(c.denominator);odd=den>>v2(den);e=exponent(F(str(c)))
    assert 4>=e+1+v2(den) and pow(2,period,odd)==(1%odd)
A,b=T;c=[sum(row)for row in A]
classes={};zeroes=[]
for q in qs:
    A1,b1=roundT(T,q);u=G.mpq(1,1<<q)
    db=[(v-w)/u for v,w in zip(b1,b)];dc=[(sum(v)-sum(w))/u for v,w in zip(A1,A)]
    first=sum(db);second0=sum(a*w for a,w in zip(db,c))+sum(a*w for a,w in zip(b,dc));second1=sum(a*w for a,w in zip(db,dc))
    assert sum(b1)-1==u*first
    assert sum(x*sum(row) for x,row in zip(b1,A1))-G.mpq(1,2)==u*(second0+u*second1)
    # As q increases by period, second0/second1 remain unchanged; check any
    # possible isolated positive zero in that progression exactly.
    grade=1 if first else 3 if not second0 and not second1 else 2
    if grade==2 and second1 and -second0/second1>0:
        z=F(str(-second0/second1))
        if z.numerator==1 and z.denominator&(z.denominator-1)==0:
            q0=z.denominator.bit_length()-1
            if q0>=q and (q0-q)%period==0:zeroes.append(q0)
    classes[q%period]={'firstSigned':str(first),'secondLinearSigned':str(second0),'secondQuadraticSigned':str(second1),'grade':grade}
assert not zeroes
assert all(classes[k]['grade']==classes[(k+30)%60]['grade']for k in range(60))
third=[q for q in range(30)if classes[q]['grade']==3]
second=[q for q in range(30)if classes[q]['grade']==2]
first=[q for q in range(30)if classes[q]['grade']==1]
assert third==[2,8,10,20,22,28]
print('Period-30 minimum-leakage-grade residue classes, for all q>=4:')
print('grade1:',first,'grade2:',second,'grade3:',third)
out={'tableau':[[list(map(str,row))for row in T[0]],list(map(str,T[1]))],
     'provedFor':'all integer significand precisions q>=4, RNE, unbounded exponents',
     'absoluteCoefficientErrorPeriod':period,'gradePeriod':30,'gradeClasses':{1:first,2:second,3:third},'signedLinearQuadraticExpansion':classes}
Path(__file__).with_name('periodic.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
