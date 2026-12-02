"""Original ordered-donor field: the two mandated sink readings give inconsistent equations."""
from pathlib import Path
from hashlib import sha256
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs'))
from wide import field,curve,Bi,x,y,q,u
from flint import fmpz_mod_ctx as NC
places=((233,85,86),(1009,277,440),(65537,3669,4081),(786433,744278,156437))
def head(q,u,x,y,cn,iv):
 g=curve.head(q,u,x,y,cn,iv);I=7*q;S=[I*(g['Y']-I*g['D']),-g['Y'],g['D']];B=g['B'](S[0]);return curve.ev(B,I),g,S,B
def source(q,u,cn,iv):
 z=cn(0);e=cn(1);I=7*q;c=3*q
 use=lambda y:head(q,u,I,y,cn,iv)
 b0=use(z)[0];s=use(e)[0]-b0;assert s!=z and use(cn(-3))[0]==b0-3*s
 y=-b0*iv(s);val,g,S,B=use(y);assert val==z and curve.ev(S,I)==z
 U=curve.fac(g['old'][:4]);V=curve.fac([u,2-u,y]);M=g['m'];L3=g['L'](3);Uc=curve.ev(U,c);w=g['sc'];den=Uc*curve.ev(V,I)
 psi=lambda P:M(2,curve.mul(S,P))-M(3,curve.mul(B,P))
 nd=Uc*psi(V)-w*psi(L3)*curve.ev(V,c)
 assert all(f!=z for f in (den,w,g['D'],nd));return [b0,s,y,nd,den,nd*iv(den)]
def run():
 bg,g,_,_=head(q,u,x,y,Bi,Bi.inverse)
 fs=[g['D'],g['Y'],bg];assert all(set(f.d)=={(0,0),(0,1),(1,0)} and f.d[0,1]==f.d[1,0] for f in fs)
 print('exact D,Y,B(I) with S(I)=0 are affine in x+y; all three slopes nonzero')
 out=source(field.q,field.u,field.nf,lambda a:field.nf(1)/a)
 print('K=Q(q,u), exact six gate values sha256',sha256(repr(out).encode()).hexdigest(),'residual nonzero',not out[-1].is_zero())
 for n,a,b in places:
  k=NC(n);v=source(k(a),k(b),k,lambda a:k(1)/a);print(n,'intercept slope mate numerator denominator true-second delta',*map(int,v))
if __name__=='__main__':run()
