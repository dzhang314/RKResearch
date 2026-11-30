"""Original active fourth/fifth calibration in Q(v); the fifth compatibility below uses literal strict moments at amplitudes 0 and 1."""
from pathlib import Path
import sys,itertools
R=Path(__file__).resolve().parent.parent
OLD=R/'sdirk-eight-silent-one-eight-coprime-one-front-finite'
sys.path.insert(0,str(OLD))
import check_coprime_diagonal_minor
import coprime_generic_front as cc
from coprime_generic_front import *
from coprime_one_front_finiteness import tail
from flint import nmod_poly
def divide(f,d):
 q,rr=exdiv(f,d)
 if rr:q,rr=divmod(can(f*conj(d)),can(d*conj(d)));q=can(q)
 assert not rr and can(q*d)==can(f);return q
def cf(P,i,j):
 d=co(P,i);return d[j] if j<len(d) else Z
def directfield(front,slot):
 Et,Ea,D,q0,q1,guards,ds=cc.setup_front(front,slot);A,B,m,ha,hb,a,quiet,hact,H4=ds;A,B,m,ha,hb,a,quiet,ha0=map(expr,(A,B,m,ha,hb,a,quiet,hact));H=lambda X:term(H4,X);hs=H(s);delta=can(hs*(s-a));t4=(s-1-2*hs);t1=s*s/2-s-2*hs
 vA=can((B*t4-t1)*expr((ds[1]-ds[0]).inv()));vB=can(t4-vA);rsA=can(hs+vA*ha+vB*hb);rsT=can(s**3-s**4/4+2*hs+vA*A**3+vB*B**3);qa=O if slot==0 else can((hb+m*ha)*expr(ds[7].inv()));qt=can((a**3-a**4/4+2*ha0+(m*A**3 if slot else 0))*expr(ds[7].inv()))
 MT=can(delta*qt+(rsT-hs*qt)*(y-a));MA=can(delta*qa+(rsA-hs*qa)*(y-a));F3=can((r-A)*(r-B)*(r-s));ct=can(r**3-F3);ch=can(H(r)-expr(H4[-1])*F3);assert max(ct.degrees()[3],ch.degrees()[3])<=2
 def evalh(h):
  M=[y-1-2*h,y*y/2-y-2*h,y**3/3-y*y-FlQ(4,3)*h];t0=can(y**3-y**4/4+2*h+sum(cf(ct,3,i)*v for i,v in enumerate(M)));a0=can(h+sum(cf(ch,3,i)*v for i,v in enumerate(M)))
  return can(delta*t0-MT*h),can(delta*a0-MA*h)
 T0,A0=evalh(0);t1,a1=evalh(1);T1,A1=can(t1-T0),can(a1-A0);K=divide(can(T0*A1-A0*T1),can((s-a)**2*hs*(y-a)*(y-s)));assert can(Et*A1-Ea*T1-(s-a)*(q0+y*q1)*K)==0;assert K.degrees()[:3]==(3,3,0)
 return D,K,T0,T1,A0,A1,ds
def seval(m):
 import sympy as sy
 V=sy.symbols('y s g r')
 return sum(sy.Rational(int(a.p),int(a.q))*(sy.sqrt(2)/2)**t*V[0]**y*V[1]**s*V[2]**g*V[3]**r for (y,s,g,r,t),a in m.to_dict().items())
def gcdK(m,coefidx,var):
 import sympy as sy
 acc=None
 for u in co(m,coefidx):
  z=sy.Poly(seval(u),sy.Symbol(var),extension=sy.sqrt(2));acc=z if acc is None else acc.gcd(z)
 return acc.monic().as_expr()
def phase(front,slot):
 D,K,*H=directfield(front,slot);assert gcdK(D,1,'g')==1 and gcdK(K,0,'s')==1
 if front:
  a=expr(H[-1][5]);b=expr(H[-1][6]);w=divide(K,2*y-3*s+1);assert w.degrees()[:2]==(2,2) and can(32*cf(w,0,2)-(s-b))==0
 print('original primitive tilted-independent fourth/fifth, no vertical exceptional center',front,slot,D.degrees()[1:3],K.degrees()[:3],'star-linear+quadratic' if front else 'cubic',flush=True)
 return D,K
