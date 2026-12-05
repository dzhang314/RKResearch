"""Exact coefficient transcription from the original source tables (data, not copied solver code)."""
from core import *
def fehlberg67():
 # E. Fehlberg, NASA TR R-287 (1968), Table VIII, printed p.49.
 A=tuple(tuple(map(Q,r.split()))for r in (
 '', '2/33','0 4/33','1/22 0 3/22','43/64 0 -165/64 77/32',
 '-2383/486 0 1067/54 -26312/1701 2176/1701',
 '10077/4802 0 -5643/686 116259/16807 -6240/16807 1053/2401',
 '-733/176 0 141/8 -335763/23296 216/77 -4617/2816 7203/9152',
 '15/352 0 0 -5445/46592 18/77 -1215/5632 1029/18304 0',
 '-1833/352 0 141/8 -51237/3584 18/7 -729/512 1029/1408 0 1'))
 b6=tuple(map(Q,'77/1440 0 0 1771561/6289920 32/105 243/2560 16807/74880 11/270 0 0'.split()))
 b7=tuple(map(Q,'11/864 0 0 1771561/6289920 32/105 243/2560 16807/74880 0 11/270 11/270'.split()))
 assert tuple(map(sum,A))==tuple(map(Q,'0 2/33 4/33 2/11 1/2 2/3 6/7 1 0 1'.split()))
 return (A,b6),(A,b7)
def huta_penjak():
 # A. Huta and V. Penjak, Apl. Mat. 29 (1984), eq. (14), p.421.
 nums=[[],[1],[4,1],[-181,171,30],[-902,2937,-2040,30],[-15,48,-31,1,1],[17,-48,31,-1,-1,12],[192,-528,341,-11,-11,32,25],[54,-144,93,-3,-3,32,-17,32],[-22876,64464,-41633,1343,1343,-656,-460,-40,1815],[16139,-45120,29140,-940,-940,1828,-769,2752,-1980,792]]
 den=[1,18,60,180,180,24,30,80,66,3960,902]
 A=tuple(tuple(Q(a,d)for a in row)for row,d in zip(nums,den))
 b=tuple(Q(x,840)for x in [41,0,0,0,0,216,27,272,27,216,41])
 assert tuple(map(sum,A))==tuple(map(Q,'0 1/18 1/12 1/9 5/36 1/6 1/3 1/2 2/3 5/6 1'.split()))
 return A,b
def fails(T,n):
 return [sum(fac(t)*w!=1 for t,w in zip(trees(j),r))for j,r in enumerate(weights(T,n),1)]
def main():
 T6,T7=fehlberg67();z=[fails(T6,7),fails(T7,8)];print('Fehlberg',z)
 for p,r in zip((6,7),z):assert not any(r[:p]) and r[p]>0
 H=huta_penjak();z=fails(H,8);assert z==[0,0,0,0,0,6,27,107];print('Huta order',z)
 from fractions import Fraction as F
 A,b=H;A=tuple(tuple(F(str(a))for a in r)for r in A);b=tuple(F(str(v))for v in b)
 c=tuple(map(sum,A));Ac2=[sum(a*x*x for a,x in zip(r,c))for r in A]
 w=sum(v*x*x*u for v,x,u in zip(b,c,Ac2));assert w==F(2854889,51321600)
 print('Huta independent b^T C² A(c²)',w,'instead of',F(1,18),'relative',18*w-1)
if __name__=='__main__':main()
