"""Transcribe coefficient data, not solver implementations, and reconstruct radicals.

Source data and exact verification are independent.  Expressions are parsed by
the small arithmetic grammar in algebra.py.
"""
from pathlib import Path
from algebra import Algebra,clocks,store,load
from core import REPO,sha,dump,Q
import argparse

def literal(names,squares,A,b,c=None):
 ring=Algebra(names,squares)
 A=tuple(tuple(map(ring.expr,row.split()))for row in A.splitlines())
 b=tuple(map(ring.expr,b.split()))
 assert len(A)==len(b)
 assert all(len(row)==i for i,row in enumerate(A)),[(i,len(row))for i,row in enumerate(A)]
 T=A,b
 if c is not None:assert tuple(map(ring.expr,c.split()))==clocks(ring,T),(clocks(ring,T),c)
 return ring,T

def cooper_verner():
 return literal(['x'],[[21]],"""
1/2
1/4 1/4
1/7 -1/14+3*x/98 3/7-5*x/49
11/84-x/84 0 2/7-4*x/63 1/12+x/252
5/48-x/48 0 1/4-x/36 -77/120-7*x/180 63/80+7*x/80
5/21+x/42 0 -48/35-92*x/315 211/30+29*x/18 -36/5-23*x/14 9/5+13*x/35
1/14 0 0 0 1/9+x/42 13/63+x/21 1/9
1/32 0 0 0 91/576+7*x/192 11/72 -385/1152+25*x/384 63/128-13*x/128
1/14 0 0 0 1/9 -733/2205+x/15 515/504-37*x/168 -51/56+11*x/56 132/245-4*x/35
0 0 0 0 -7/3-7*x/18 -2/5-28*x/45 -91/24+53*x/72 301/72-53*x/72 28/45+28*x/45 49/18+7*x/18
""".rstrip(),"1/20 0 0 0 0 0 0 49/180 16/45 49/180 1/20","0 1/2 1/2 (7-x)/14 (7-x)/14 1/2 (7+x)/14 (7+x)/14 1/2 (7-x)/14 1")

def golden():
 return literal([],[],"""
1/6
1/12 1/12
0 -4/33 5/11
-1/4 -29/44 31/22 0
3/11 8/33 -4/11 1/11 14/33
-17/48 -5/12 1 1 -13/12 11/16
20/39 12/39 -31/39 -1/39 34/39 -11/39 16/39
""".rstrip(),"13/200 0 4/25 11/40 0 11/40 4/25 13/200","0 1/6 1/6 2/6 3/6 4/6 5/6 1")

def luther():
 return literal(['x'],[[21]],"""
1
3/8 1/8
8/27 2/27 8/27
(-21+9*x)/392 (-56+8*x)/392 (336-48*x)/392 (-63+3*x)/392
(-1155-255*x)/1960 (-280-40*x)/1960 -320*x/1960 (63+363*x)/1960 (2352+392*x)/1960
(330+105*x)/180 2/3 (-200+280*x)/180 (126-189*x)/180 (-686-126*x)/180 (490-70*x)/180
""".rstrip(),"1/20 0 16/45 0 49/180 49/180 1/20","0 1 1/2 2/3 (7-x)/14 (7+x)/14 1")

def shanks():
 # Published 12-evaluation formula, each row transcribed with its common denominator.
 R=[[],[1],[1,3],[1,0,3],[29,0,33,-12],[33,0,0,4,125],
    [-21,0,0,76,125,-162],[-30,0,0,-32,125,0,99],
    [1175,0,0,-3456,-6250,8424,242,-27],
    [293,0,0,-852,-1375,1836,-118,162,324],
    [1303,0,0,-4260,-6875,9990,1030,0,0,162],
    [-8595,0,0,30720,48750,-66096,378,-729,-1944,-1296,3240]]
 D=[1,9,24,16,500,972,36,243,324,324,1620,4428]
 b=[41,0,0,0,0,216,272,27,27,36,180,41]
 return literal([],[],"\n".join(" ".join(f"{x}/{d}"for x in row)for row,d in zip(R,D))," ".join(f"{x}/840"for x in b),"0 1/9 1/6 1/4 1/10 1/6 1/2 2/3 1/3 5/6 5/6 1")

def butcher7():
 return literal(['x'],[[21]],"""
(7+x)/42
0 (7+x)/21
(7+x)/56 0 (21+3*x)/56
(8-x)/16 0 (-21+6*x)/16 (21-5*x)/16
(-1687+374*x)/196 0 (969-210*x)/28 (-381+83*x)/14 (84-20*x)/49
(583-131*x)/128 0 (-2373+501*x)/128 (4221-914*x)/288 (-9+4*x)/18 (189+35*x)/576
(-623+169*x)/392 0 (435-81*x)/56 (-1437+307*x)/252 (-2028-1468*x)/7497 (-21-4*x)/126 (384+80*x)/833
(579-131*x)/24 0 (-791+167*x)/8 (8099-1765*x)/108 (-1976+784*x)/459 (70+7*x)/54 (160-80*x)/153 (49-7*x)/18
""".rstrip(),"1/20 0 0 0 0 49/180 16/45 49/180 1/20","0 (7+x)/42 (7+x)/21 (7+x)/14 1/2 (7-x)/14 1/2 (7+x)/14 1")

def stepanov(source):
 assert sha(source)=='72b63e2ea2aaf3a4cf340e65d2ebc8f56e34accce5f36026543260c398ca869f'
 ring=Algebra(['x','y','z'],[[3],[7,0],[147,0,42,0]])
 raw=[list(map(int,r.split()))for r in source.read_text().splitlines()]
 assert len(raw)==135 and all(len(r)==9 and r[-1]>0 for r in raw)
 # Source basis: 1,x,y,xy,z/21,z*x*(y-2)/63,y*z/21,x*z*(7-2*y)/63.
 # Last identity follows by multiplying original sixth basis element by y.
 def cv(r):
  a,b,c,d,e,f,g,h,q=r
  basis=(63*a,63*b,63*c,63*d,3*e,-2*f+7*h,3*g,f-2*h)
  return tuple(Q(i,63*q)for i in basis)
 r=tuple(map(cv,raw));c=r[:15];b=r[15:30];A=tuple(r[30+i*(i-1)//2:30+i*(i+1)//2]for i in range(15))
 T=A,b
 assert c==clocks(ring,T)
 return ring,T

def methods(source):
 for key,p,fam,ringT in [('CV8',8,'Verner classical pairs',cooper_verner()),('Golden6',6,'Golden',golden()),('Stepanov10',10,'Stepanov',stepanov(source)),('Luther6',6,'Luther',luther()),('Shanks8',8,'Shanks',shanks()),('Butcher7',7,'Butcher historical',butcher7())]:
  ring,T=ringT
  yield key,dict(order=p,family=fam,**store(ring,T))

if __name__=='__main__':
 parser=argparse.ArgumentParser()
 parser.add_argument('--stepanov',type=Path,default=REPO/'erk10-stepanov-five-opening/stepanov15-source.txt')
 parser.add_argument('--external-data',action='append',type=Path,default=[Path('sciml-exact-coefficients.json'),Path('devtools-exact-coefficients.json')])
 args=parser.parse_args()
 D=dict(methods(args.stepanov))
 import json
 for path in args.external_data:
  z=json.loads(path.read_text());assert not(set(D)&set(z));D.update(z)
 dump('external-tables.json',D)
