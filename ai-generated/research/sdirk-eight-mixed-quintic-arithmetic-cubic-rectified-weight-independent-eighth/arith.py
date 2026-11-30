"""True symmetric arithmetic fifth, after the exact primitive diagonal cut. No derivative row."""
from flint import fmpq_mpoly_ctx,fmpq_poly as QP,fmpq as Q,nmod_poly as NP,fmpz_poly as ZP
from functools import lru_cache,reduce
from pathlib import Path
import sys
K=fmpq_mpoly_ctx.get(('g','u','z','p','X'));g,u,z,p,X=K.gens();zero=K.constant(0);one=zero+1
def P(q,Y):return sum((v*Y**i for i,v in enumerate(q)),zero)
hz=[-7,160,7120,-276000,3015840,-13036800,23385600,-16934400,2822400];hp=QP(hz);phi=P(hz,g)/hz[-1];psi=u**3-4*u*u-u+2
def rd(q):return (q%phi)%psi
def c(q,k,n):return K.from_dict({a[:k]+(0,)+a[k+1:]:v for a,v in q.to_dict().items() if a[k]==n})
def div(q,w,k=4):
 v=zero;n=w.degrees()[k];assert c(w,k,n)==1
 while q and q.degrees()[k]>=n:
  j=q.degrees()[k]-n;a=c(q,k,j+n)*K.gens()[k]**j;q=rd(q-a*w);v+=a
 return v,q
def mod(q,w,k=4):return div(q,w,k)[1]
def qu(q,w,k=4):
 v,r=div(q,w,k);assert not r and rd(v*w)==q;return v
def at(q,x,k=4):
 t=zero
 for j in range(q.degrees()[k],-1,-1):t=rd(t*x+c(q,k,j))
 return t
def inv(q):
 assert all(not any(a[1:]) for a in q.to_dict());q0=QP([q.to_dict().get((i,0,0,0,0),0) for i in range(q.degrees()[0]+1)]);d,a,b=q0.xgcd(hp);assert d.degree()==0;v=P((a/d[0])%hp,g);assert rd(v*q)==1;return v
def primitive():
 # The degree-eight diagonal is proved by the signed, literal fifth taps before any terminal law.
 path=Path(__file__).resolve().parents[1]/'sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed';sys.path.insert(0,str(path));import fifth_graph as G
 (Ea,Et,Pa,Pt,Q5,J,rs),(A,B,m,ha,hb,H,D,RA,RT,ell,_,_)=G.geometry('arithmetic');ys=G.rd(6+4*G.tt-G.ss)
 assert G.Az(RA,4,ys)==RA and G.Az(RT,4,ys)==RT and G.gcds(RA,RT)==1
 diag,rem=G.divs(G.Az(Pa,5,ys),RA);assert rem==0 and G.rd(RT*diag)==G.Az(Pt,5,ys)
 a,b=[QP([diag.to_dict().get((j,0,k,0,0,0),0) for k in range(5)]) for j in (0,1)];kap=G.rd(Q(729,56)-Q(129,7)*G.tt);assert G.rd(rs-kap*(G.ss+G.yy-6-4*G.tt))==0 and G.rd(kap*G.invc(kap))==1
 assert all(not (u or r or s or y) for v,u,g,r,s,y in diag.to_dict());norm=a*a-b*b/2;assert norm/norm.leading_coefficient()==hp/hp.leading_coefficient();red=NP(hz,37);assert red.degree()==8 and [(q.degree(),e) for q,e in red.factor()[1]]==[(8,1)]
 V=rd(-P(a,g)*inv(P(b,g)));assert rd(2*V*V)==1 and rd(P(a,g)+P(b,g)*V)==0;return V
def det(A):
 if len(A)==1:return A[0][0]
 return rd(sum(((-1)**i*rd(z*det([w[:i]+w[i+1:] for w in A[1:]])) for i,z in enumerate(A[0])),zero))
def W(q,U):
 out=zero
 for j in range(1,q.degrees()[4]+1):
  a=c(q,4,j);w=sum((rd(U**i)/(i+1)*X**(j-i-1) for i in range(j)),zero);out=rd(out+a*w)
 return out
@lru_cache(None)
def src():
 v=primitive();U=inv(g);t=rd(U-1);rr=rd(t-u);k=1+2*u-u*u;A=rd(2+2*v);B=rd(3+4*v);m=rd((1+6*v)/2);ha=rd((A-1)/2);hb=rd((B-1-m)/2);L=X**4-2*U*X**3+Q(9,7)*rd(U**2)*X**2-Q(2,7)*rd(U**3)*X+rd(U**4)/70;C=X**3-Q(3,2)*U*X**2+Q(3,5)*rd(U**2)*X-rd(U**3)/20;ES=rd((X-A)*(X-B));ss=rd(6+4*v);Q0=X*X-ss*X+p;N4=rd(ES*Q0);H=rd((A*B-(A+B+A*B)*X+(1+(A+B)/2)*X**2-X**3/3)*inv(rd(-Q(4,3)+2*(A+B)-2*A*B)));assert at(H,A)==ha and at(H,B)==hb
 def li(f):return rd(((B-X)*rd(at(f,A)*inv(ha))+(X-A)*rd(at(f,B)*inv(hb)))*inv(rd(B-A)))
 l,lC=li(L),li(C);D=qu(rd(L-H*l),ES);w=qu(rd(C-H*lC),ES);d=mod(D,Q0);assert d.degrees()[4]==0;P0=mod(rd(z*H-w),Q0);S=rd(P0*L+d*C);T=rd(P0*l+d*(lC+z*ES));assert not mod(rd(S-H*T),N4)
 hr=mod(H,Q0);a,b=c(hr,4,0),c(hr,4,1);adj=rd(a+ss*b-b*X);HH=mod(rd(hr*adj),Q0);assert HH.degrees()[4]==0;J=rd(HH*T*l+d*ES*mod(rd(T*adj),Q0));K4=qu(rd(HH*T*T*L-S*J),N4);G=rd(2*at(S,rr)*at(T,t)-k*at(S,t)*at(T,rr));fs=[G,at(K4,t)]
 N6=rd(N4*(X-t)*(X-rr));cols=[W(rd(N6*X**j),U) for j in (2,1,0)];lin=[rd(H*q) for q in cols]+[-c(T,2,j) for j in (0,1)];rows=[[c(mod(q,e),4,j) for q in lin] for e in (ES,Q0) for j in (0,1)];M=[rd((-1)**j*det([r[:j]+r[j+1:] for r in rows])) for j in range(5)];PZ=lambda f:rd(M[3]*c(f,2,0)+M[4]*c(f,2,1));s0,t0=PZ(S),PZ(T);M0=rd(2*at(s0,rr)*at(t0,t)-k*at(s0,t)*at(t0,rr));H0=sr2(*fs)
 assert [(a.degrees()[2],a.degrees()[3]) for a in fs]==[(2,2),(2,4)] and M0.degrees()[3]==H0.degrees()[3]==12
 print('actual sixth-free cubic arithmetic shape grades (ratio, paired product)',[(a.degrees()[2],a.degrees()[3]) for a in fs],'original paired-product parent degrees',[M0.degrees()[3],H0.degrees()[3]],flush=True);return M0,H0
def ev(z,m,v,u0,var=3,p0=None):
 aa={}
 for (a,b,e,d,x),q in z.to_dict().items():
  assert not x;s=(pow(v,a,m)*pow(u0,b,m)*int(q.p)*pow(int(q.q),-1,m))%m
  if var==3:assert not e;j=d
  else:j=e;s=s*pow(p0,d,m)%m
  aa[j]=(aa.get(j,0)+s)%m
 return NP([aa.get(i,0) for i in range(1+max(aa.keys(),default=-1))],m)
def sr2(f,h):
 a,b,c0=[c(f,2,j) for j in (2,1,0)];d,e,g=[c(h,2,j) for j in (2,1,0)];return rd(rd(a*g-c0*d)**2-rd(a*e-b*d)*rd(b*g-c0*e))
