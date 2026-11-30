from cross_shape import *
def pr(r,xs):
 z=I
 for f in xs:z=r(z*f)
 return z
@lru_cache(None)
def nod(ix,loc):
 rd,ii,n,A,B,s,Y,C,L,S,T,*_=regular(ix);x=y;pegs=[A,B,s,Y];zeta=pegs[loc-2] if loc<6 else None
 if zeta is not None:pegs=[a for a in pegs if a!=zeta]+[g]
 at=lambda f,h:rd(ev(f,0,h));mass=pr(rd,[at(S,j) for j in pegs]);vd=pr(rd,[bb-aa for i,aa in enumerate(pegs) for bb in pegs[i+1:]]);D=pr(rd,[x-j for j in pegs]);base=rd(T*T*L);R0=O
 for j,jp in enumerate(pegs):
  ks=[k for k in range(4) if k!=j];vm=pr(rd,[pegs[v]-pegs[u] for ii,u in enumerate(ks) for v in ks[ii+1:]]);r0=pr(rd,[at(S,pegs[k]) for k in ks]);w=rd((-1)**(3-j)*vm*r0*at(base,jp));R0=rd(R0-w*pr(rd,[x-pegs[k] for k in ks]))
 k=rd(vd*mass*base+S*R0);W0,b0=divmod(k,D);assert not rd(b0);W=rd(W0);assert W.degrees()[0]==4;u=y;c=g-u;k=1+2*u-u*u
 if zeta is not None:
  f=div(rd((g-zeta)*at(S,c)*at(T,g)-k*(c-zeta)*at(S,g)*at(T,c)),u)
 else:f=div(rd(at(W,c)-at(W,g)),u)
 guards=[('U',g+1),('T-terminal',at(T,g)),('S-terminal',at(S,g)),('T2',op(T,0,2)),('ST-resultant',rd(S.resultant(T,0))),('cubic',op(S,0,3)+2*(g+1)*op(S,0,4)),('quartic',op(S,0,4)),('ordinary-mass',mass),('nodal-gap',vd)]
 for j,k0 in enumerate([A,B,s,Y]):guards += [('T'+str(j),at(T,k0)),('tGap'+str(j),rd(g-k0))]
 return rd,n,S,T,W,f,guards
