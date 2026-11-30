"""Exact scalar candidates for the genuinely silent eighth, with four true ordinary alternate-star head pegs."""
from pathlib import Path
import sys
from alt_source import *
@lru_cache(None)
def planes():
 S,T,W,F,J,gs=source();u=y;phi=u**3-4*u*u-u+2;F,co=strip(F);S0=ev(S,0,g);T0=ev(T,0,g);H=rv(2*ev(S,0,g-u)*T0-(1+2*u-u*u)*S0*ev(T,0,g-u))
 print('true x,c amplitude and quotient',H.degrees()[:3],J.degrees()[:3],'F',F.degrees()[1:3],co,flush=True)
 rs=[F]
 for i,z in enumerate((J,H)):
  z=rv(z%phi);R=rv(phi.resultant(z,0));R,cost=strip(R);print('derivative-free rational proper gap projection',i,z.degrees()[:3],R.degrees()[1:3],cost,flush=True);rs.append(R)
 return rs
@lru_cache(None)
def spectra():
 F,J,H=planes();op0=[]
 for z in (J,H):
  jj=outer(F.resultant(z,1));jj=jj//jj.content();op0.append(jj);print('true q-terminal original result degrees',jj.degree(),flush=True)
 G=op0[0].gcd(op0[1]);print('original joint projective terminal degree and factors',G.degree(),[(f.degree(),j,str(f)[:86]) for f,j in G.factor()[1]],flush=True)
 return op0,G
if __name__=='__main__':spectra()
