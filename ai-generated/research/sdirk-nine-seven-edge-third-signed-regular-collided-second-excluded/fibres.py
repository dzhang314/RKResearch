"""At each complete joint field, eliminate the actual individual mass and evaluate the true two-fifth Gram."""
from algebra import *
from flint import nmod_poly as P,fmpz_mod_poly_ctx as PC,fq_default_ctx as FC,fq_default_poly_ctx as QC
import json
here=Path(__file__).resolve().parent
def residue(p,qp,up,gr):
 K=FC(modulus=PC(p)(gr['f']),fq_type='FQ_NMOD');z=K(list(map(int,P([0,1],p)%P(gr['f'],p))));o,i=K(0),K(1);fe=lambda a:sum((K(v)*z**j for j,v in enumerate(a)),o);t,pi,C,kk=map(fe,gr['co']);q,u=K(qp),K(up);c=3*q;y,g,uni,cards=pooled.setup(q,u,K,lambda z:i/z);E=[pi,C,i];S=[t,-g['Y'],g['D']];L=g['L'];mu=g['m'];B=g['B'](t);ev=curve.ev;mul=curve.mul;l=7*q-c;L2=ev(L(2),l);L3=L(3);l3=ev(L3,c);F=QC(K);Z=F.gen();Et=F(E);psi=lambda f:mu(2,mul(S,f))-mu(3,mul(B,f))
 assert kk!=o and C*C-4*pi!=o and g['D']!=o and all(ev(V,h)!=o for h in uni for V in (E,S))and Et.gcd(F(S)).is_one()
 def at(h,f):
  a=mu(3,mul(E,f));d=psi(f);w=ev(B,h)*a+ev(E,h)*d;l=7*q-h;L2=ev(L(2),l);s=ev(S,h);v=(2*l-(l-4)*L2)*w+3*L2*s*a;b=4*l*w+kk*((l-4)*w-3*s*a);return a,w,v,b
 old=[at(h,f)for h,f in zip(uni,cards)];a0,w0,v0,u0=at(c,L3);ac,wc,vc,uc=old[2]
 num=u0*vc;den=l3*(u0*vc-uc*v0)+u0*v0
 assert num!=o and den!=o;m=num/den # the actual nonzero 1/F3,c has now been earned in the local ring
 r3=[a/ev(E,h)for h,(a,_,_,_)in zip(uni,old)];r2=[w/(ev(E,h)*ev(S,h))for h,(_,w,_,_)in zip(uni,old)]
 f3c=a0/ev(E,c);f2c=w0/(ev(E,c)*ev(S,c));s0=mu(3,[i])-sum(r3);s1=mu(3,[o,i])-sum(h*w for h,w in zip(uni,r3));t0=mu(3,L3)-f3c;t1=mu(3,[o]+L3)-c*f3c
 def inv(z):d,a,b=z.xgcd(Et);assert d.is_one();return a%Et
 h=inv(F([C,2]));wr=((s1+(C+Z)*F([s0]))*h)%Et;vr=((t1+(C+Z)*F([t0]))*h)%Et
 tr=lambda v:2*(v%Et)[0]-C*(v%Et)[1];bq=F(B)*inv(F(S))%Et
 ms=[mu(2,[o]*j+[i])-sum(v*h**j for v,h in zip(r2,uni))-tr(bq*wr*Z**j)for j in range(3)]
 ns=[mu(2,[o]*j+L3)-f2c*c**j-tr(bq*vr*Z**j)for j in range(2)]
 q0=mu(2,mul(L3,L3))-f2c/m-tr(bq*vr*vr*inv(wr));m0,m1,m2=ms;n0,n1=ns
 residual=(m0*m2-m1*m1)*q0-m2*n0*n0+2*m1*n0*n1-m0*n1*n1;assert residual!=o
 cv=lambda v:list(map(int,v.polynomial()));return dict(f=gr['f'],m=cv(m),num=cv(num),den=cv(den),gram=cv(residual),fourthNorm=cv((wr*F([wr[0]-C*wr[1],-wr[1]])%Et)[0]))
def main():
 input=json.loads((here/'carrier.json').read_text());ans={}
 for tag,d in sorted(input.items(),key=lambda s:int(s[0])):
  p=int(tag);r=[residue(p,d['q'],d['u'],a)for a in d['parts']];print('all 38 directions in the same field; mass numerator and denominator, both fourth readings, and the literal-order Gram determinant are units',p,[len(a['f'])-1 for a in r]);ans[tag]=r
 s=json.dumps(ans,sort_keys=True,separators=(',',':'))+'\n';file=here/'fibres.json'
 if '--emit'in sys.argv:file.write_text(s)
 else:assert file.read_text()==s
if __name__=='__main__':main()
