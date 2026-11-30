from globalparts import *
def tor(f):
 d=f.to_dict();assert all(e[0]==e[1]==0 and not any(e[3:]) for e in d);return fmpq_poly([d.get((0,0,i,0,0,0),0) for i in range(f.degrees()[2]+1)])
def lamcontent(re):
 H,U,(D,n1,n0),ts,_=raw('star',re);g,w=gg,rr;k9=rd(g*g+2*g*w-w*w)
 if re=='star':ks=[k9,k9,g*g]
 else:
  K=rd(-2*g**3+g*g*w+4*g*w*w-w**3);ks=[rd((g*g+4*g*w-4*w*w)*K+4*g*g*w*w*(3*w-2*g)),rd(k9*K),rd(g*g*K)]
 Ws=[];I=lambda q:rd(sum(cz(q,5,j)/(j+1) for j in range(1+q.degrees()[5])))
 for i in range(3):
  j,k=[v for v in range(3) if v!=i];bs=I(rd((yy-ts[j])*(yy-ts[k])*U));Ws.append(rd((-1)**i*(ts[k]-ts[j])*ks[i]*bs))
 return Ws[0].gcd(Ws[1]).gcd(Ws[2])
@lru_cache(None)
def r1(re,shift):
 h,U,(D,b,c),ps,*unused=lam(re);g,w=gg,rr;k=rd(g*g+2*g*w-w*w);d=2*g-w if re=='star' else 2*w;h3=(-2*g**3+w*g*g+4*w*w*g-w**3) if re=='arithmetic' else 1;wc=lamcontent(re);gate=rd(g*k*w*d*(w-d)*h3*wc);tr=lambda f:Az(f,2,g-shift*w);H=tr(h);H=rd(H*invc(cz(H,3,9)));assert wc==(rr if re=='arithmetic' else 1);Z=tr(gate);hh=tor(H.resultant(Z,3));us=[tr(q) for q in (c,b,D)];base=None
 for j in range(19):
  N=tor(H.resultant(rd(us[0]+j*us[1]+j*j*us[2]),3));base=N if base is None else base.gcd(N)
 b0=base;kept=base
 while True:
  bb=kept.gcd(hh)
  if bb.degree()==0:break
  kept=kept//bb
 assert base.degree()==18 and base.leading_coefficient()==1 and base.gcd(base.derivative())==1 and kept==base and base.gcd(hh)==1;print('original three-coefficient Hankel content and regular normalization resultant',re,shift,base.degree(),hh.degree(),'coprime, squarefree',flush=True);return base,hh
