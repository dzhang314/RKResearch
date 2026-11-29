"""Both literal SILENCE placements, not just the two labelings of one fixed placement."""
from other_early import *
def main():
 A,B,H,C,L,Y,E,D,e,z,TC,TL,FC,FL,S,T,bs=head();u=y;t=g;k=1+2*u-u*u;c=t-u
 def planes(i):
  a,w,f=early(i);ra=div(rv((t-a)*ev(S,0,c)*ev(T,0,t)-k*(c-a)*ev(S,0,t)*ev(T,0,c)),u)
  return [a,w,f,ra,geom()[-1],ev(w,0,t-2*u),placement(i)[-1],sixth()]
 q2,q3=planes(2),planes(3)
 for ix,(aa,bb) in enumerate(zip(q2,q3)):
  a=conj(aa,3);assert scalar(a)==scalar(bb),(ix,a.degrees(),bb.degrees());print('literal gate conjugacy',ix,aa.degrees()[:4],flush=True)
 # The shared rear pair is itself defined over Q.
 assert all(not k[3] for k in save_pair(0).to_dict())
 print('complete original second/third silence conjugacy for true sixth, cubic and every companion',flush=True)
if __name__=='__main__':main()
