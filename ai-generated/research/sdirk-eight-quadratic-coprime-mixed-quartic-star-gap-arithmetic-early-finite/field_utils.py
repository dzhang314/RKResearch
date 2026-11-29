from ratios import *
def quo(E,a,b):
 b=E.mon(b);a=E.tr(list(a));qs=[U([])]*(len(a)-len(b)+1)
 while len(a)>=len(b):
  k=len(a)-len(b);v=a.pop();qs[k]=v
  for j,z in enumerate(b[:-1]):a[k+j]-=E.mul(v,z)
  a=E.tr(a)
 assert not a;return E.mon(qs)
def source_guards():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();W,N=middle()
 return {'Tt':ev(T,0,g),'St':ev(S,0,g),'ts':g-s,'tY':g-Y,'tAB':ev(E,0,g),'Ht':ev(H,1,g),'z':z,'e':e,'FC':FC,'B0':bs[0],'B1':bs[1],'TL2':op(TL,0,2),'T2':op(T,0,2),'D0':inputs()[8],'Wt':ev(W,0,g),'t+1':g+1}
