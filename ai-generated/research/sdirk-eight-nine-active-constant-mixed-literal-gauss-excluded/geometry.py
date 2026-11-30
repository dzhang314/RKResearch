from flint import nmod_mpoly_ctx,nmod_poly
from itertools import combinations
from math import prod
def hor(cs,z):
 y=0*z
 for c in list(cs)[::-1]:y=y*z+c
 return y
def pilot(p,v,front,rear,slot,ig=0,second=False):
 L=[1,-20,90,-140,70];M=[-1,12,-30,20];G=nmod_poly(L,p);nodes=sorted(int(z) for z,e in G.roots());assert len(nodes)==4;xi=nodes[ig];C=nmod_mpoly_ctx.get(('u','s'),p);u,s=C.gens();one=C.constant(1);zero=one-1;iv=lambda n:pow(n%p,-1,p);A=(2+2*v)%p;B=(2-2*v if front else 3+4*v)%p;m=(0 if front else (1+6*v)*iv(2))%p;ha=(A-1)*iv(2)%p;hb=(B-1-m)*iv(2)%p;ze,aa,hh,ha0=(A,B,ha,hb) if slot==0 else (B,A,hb,ha);g=xi*iv(ze)%p;x=(1-g)%p;gp=lambda z:hor(L,g*z);mp=lambda z:hor(M,g*z);MS=hh*iv(mp(ze))%p;bas=(ha0-MS*mp(aa))*iv(gp(aa))%p
 def hs(z):return -(z**3*iv(3)-z*z-(A+B)*(z*z*iv(2)-z)+A*B*(z-1))*iv((-4*iv(3)+2*(A+B)-2*A*B)%p)
 def div(z,a):q,r=divmod(z,a);assert not r;return q
 Den=div(gp(s),s-ze);Num=div(hs(s)-MS*mp(s)-bas*gp(s),(s-aa)*(s-ze));hraw=lambda X:(MS*hor(M,X)+bas*hor(L,X))*Den+(X*iv(g)-aa)*hor(L,X)*Num
 k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;c=x-g*u;d=x-g*(2-u) if rear else x-2*g*u;hx,hc,hd=map(hraw,(x,c,d));T=div((2-u)*hc-u*hd+2*(u-1)*k*hx,u*(u-1)*(u-2)) if rear else div(H*hd+2*J*hc-k*J*hx,u*u)
 LP=G//nmod_poly([-xi,1],p);little=lambda z:hor(list(map(int,LP.coeffs())),z);rho=lambda z:(z-c)*k*hx+(x-z)*hc;sites=[g*aa,g*s,x,c,d];RR=[k*(x-c)*Den*ha0,k*(x-c)*Den*hs(s),one,k,k if rear else -k*J];PP=[rho(sites[0]),rho(sites[1]),one,one,one if rear else H]
 if second:
  r8=k if rear else -k*J;n8=one if rear else H;rd=lambda z:(z-d)*r8*hx+(x-z)*n8*hd;RR[:2]=[r8*(x-d)*Den*t for t in (ha0,hs(s))];PP[:2]=[rd(sites[0]),rd(sites[1])]
 F=zero
 for i,site in enumerate(sites):
  rest=[j for j in range(5) if j!=i];F+=(-1)**i*little(site)*PP[i]*prod([RR[j] for j in rest],start=one)*prod([sites[b]-sites[a] for a,b in combinations(rest,2)],start=one)
 pc=d if second else c;cuts=[(k,3),(Den,1),(s-aa,1),(x-g*s,1),(pc-g*aa,1),(pc-g*s,1)]
 if rear:cuts += [(u,1 if second else 3),(d-x,3 if second else 1),(d-c,1)]
 else:cuts += [(u,5)]+([(J,2)] if second else [])
 for z,n0 in cuts:
  for j in range(n0):F=div(F,z)
 return locals()
