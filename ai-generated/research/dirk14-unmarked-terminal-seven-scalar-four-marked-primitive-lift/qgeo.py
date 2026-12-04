from j5 import *
from ugeo import h2,B as B0,EE,WW
values=[0.015165305245668262, -1.3344419511665364, 0.830009373727047, -2.483447117341669, -1.1050564492528983, -2.9986689795314425, -1.3629629615810779, 0.8901318429605023, -0.410001385795522, -0.9826917591675373, 0.06459276175642797, 0.14258163700441517, 0.26598923313076617, 0.31246068758095685, 0.47699154792758336, 0.5222102438739091, 0.7217920584284027, 0.8434771098832957, 1.6180025989885876]
fg=(3,0);order=(2,5,7);five=(9,1,6);pin=(4,0)
box,ge,cer=certify(values,fg,order,pin,five=five)
class Params:pass
gg=Params()
q=ge;old=[v.v for v in q['og']];oz=[v.v for v in q['zz']];new=[v.v for v in q['rr']];newz=[v.v for v in q['ff']]
F=P([v.v for v in q['F']]);L=P([v.v for v in q['L']]);S=P([v.v for v in q['S']]);kap=q['kp'].v;G=F**2+S*F*L-kap*T0*L**2
def wt(t,f):
 rr=old+new;nf=[t-x for x in rr if 0 not in t-x];assert len(nf)==15;return kap*L(t)/(f*G[16]*prod(nf,start=O))
def rough(t,z):return t,wt(t,z),z
def meas(t):return t,(H_0(t)+O/nz(F(t)))/nz(T0.derivative()(t)),Z
def gen():
 bb=[b+v.v*K3 for b,v in zip(B,ge['eta'])];pre=[meas(Z),(u*s,Z,oldmark[1]*s**4),rough(old[0],oz[0]),rough(old[1],oz[1]),rough(old[2],oz[2]),meas(s)]+[rough(t,z)for t,z in zip(old[3:],oz[3:])]
 pm=list(fg)+list(five)+[i for i in range(10)if i not in fg and i not in order and i not in five]+list(reversed(order))
 rows=pre+[rough(new[i],newz[i])for i in pm]+[meas(O)]
 c,w,f=map(list,zip(*rows));h=[Z,s**3*h2]+[Z]*18
 E=[];W=[]
 for k in range(3):
  p=P([z.v for z in ge['JPs'][k]]);q=(X-s)*X**k;eh=-(p(c[1])+f[1]*q(c[1]))/h[1];E.append([p(t)+ff*q(t)+eh*hh for t,ff,hh in zip(c,f,h)]);cum=ge['W'];W.append([Z]*9+[cum[i][k].v/w[9+j]for j,i in enumerate(pm)]+[cum[10][k].v/w[-1]])
 return c,w,f,h,bb,E,W,pm

