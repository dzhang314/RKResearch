#!/usr/bin/env python3
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import runpy,sys
def main(D):
 literal=runpy.run_path(str(D/'dirk12-fifteen-midpoint-real-upper/construct.py'))
 p=literal['GHOST_P'];A=literal['GHOST_A'];w=literal['GHOST_ELL'];a=Q(1,2)
 h=[sum(y*z*z for y,z in zip(r,p))-x**3/3 for r,x in zip(A,p)]
 x=[a*z for z in p];hh=[a**3*z for z in h]
 assert len(set(x))==4 and hh==list(map(Q,('1/3072','-1/1296','1/7986','-1/4272')))
 print('true old ghost clocks',list(map(str,x)),'and cubic amplitudes',list(map(str,hh)))
 cof=[z*prod(y-u for u in x if y!=u)for y,z in zip(x,hh)]
 assert all(cof)
 print('four nonzero physical isolation factors',list(map(str,cof)))
 m=[sum(v*z*u**k for v,z,u in zip(w,h,p)) for k in range(4)]
 assert m==[0,0,0,-Q(1,47520)]
 print('four normalized ghost moment entries',list(map(str,m)))
 runpy.run_path(str(D/'dirk12-fifteen-midpoint-real-star/verify-star.py'))['check'](D)
 # Degree-five Gram for the all-moving grade-six obstruction, checked
 # by its positive rational leading principal minors.
 M=[[Q(1,(i+j+2)*(i+j+3)) for j in range(6)]for i in range(6)]
 piv=[];import copy
 for i in range(6):
  q=M[i][i];piv.append(q)
  for j in range(i+1,6):
   r=M[j][i]/q;M[j]=[x-r*y for x,y in zip(M[j],M[i])]
 assert all(v>0 for v in piv)
 print('pivots of integral(X(1-X) X^(i+j)), i,j<=5:',list(map(str,piv)))
if __name__=='__main__': main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent)
