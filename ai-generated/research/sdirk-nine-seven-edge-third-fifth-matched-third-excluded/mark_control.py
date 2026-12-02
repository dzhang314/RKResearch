"""Literal generic seven-site mark controls, with two arbitrary unpaid extensions, before any fifth coincidence."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from flint import fmpz_mod_poly_ctx as PC,fq_default_ctx as FC
sp=spec_from_file_location('physical_prefix',Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-double-fifth-matches-excluded/direct.py');P=module_from_spec(sp);sp.loader.exec_module(P);L=P.m0
def run():
 for p,q in((271,192),(1009,277)):
  F=FC(modulus=PC(p)([0,1]),fq_type='FQ_NMOD');m=L.Model(F,p,q);cnt=0
  for c0 in range(2,p):
   z=F(c0);r=F(2*c0+3);s=F(3*c0+7);c=3*m.q;old=m.old(z)
   if len(set(map(str,old+[r,s])))<7:continue
   try:head=P.prefix(m,z,r,s)
   except (ValueError,AssertionError,ZeroDivisionError):continue
   hs,w,f,cols,mods,D,Y=head;E=L.fac([r,s]);U=L.fac(old[:4]);sc=L.ev(U,c)/f[4];alpha=m.I;el=[alpha,-m.one]
   for tau in (F(1),F(5)):
    W,actual=P.reads(m,head,tau);B1=(W[5]/w[5]-W[6]/w[6])/(r-s);B0=W[5]/w[5]-r*B1;B=[B0,B1];delta=[v-L.ev(B,h)*wi for v,wi,h in zip(W,w,hs)];assert delta[5]==delta[6]==0
    def plus(*fs):return[sum(row[j]for row in fs if j<len(row))for j in range(max(map(len,fs)))]
    def scf(f,s):return[s*a for a in f]
    E1=lambda f:[m.zero]+f;LL=plus([m.L[2][0]],scf(el,m.L[2][1]),scf(L.mul(el,el),m.L[2][2]));pd=plus(scf(el,2),scf(L.mul([alpha-4,-m.one],LL),-1));S=[tau,-Y,D];ps=plus(L.mul(pd,B),scf(L.mul(LL,S),3));x0=scf(L.mul(el,B),4);x1=plus(L.mul([alpha-4,-m.one],B),scf(S,-3));df=lambda v:sum(L.ev(v,h)*d for h,d in zip(hs,delta));dfg=lambda v:sum(L.ev(v,h)*d*(ff-L.ev(m.L[3],h))for h,d,ff in zip(hs,delta,f))
    for last in (F(0),F(7)):
     ref=lambda v:L.dot(v,m.mm[3]+[last]);ew=sc*m.mu(3,L.mul(E,m.L[3]))-ref(L.mul(E,U));eg=-ref(L.mul(L.mul([-c,m.one],E),m.L[3]));fullW=lambda v:ref(v)+(v[6]if len(v)>6 else 0)*ew;fullF=lambda v:ref(L.mul(v,m.L[3]))+(v[3]if len(v)>3 else 0)*eg
     rr=[fullW(E1(ps))+df(E1(pd)),fullW(E1(L.mul(el,ps)))+df(E1(L.mul(el,pd))),fullF(E1(x0))-fullW(E1(L.mul(x0,m.L[3])))+dfg(E1(scf(el,4))),fullF(E1(x1))-fullW(E1(L.mul(x1,m.L[3])))+dfg(E1([alpha-4,-m.one]))];assert rr==[sum(h*row[i]for h,row in zip(hs,actual))for i in range(4)] and rr[0]==0
   cnt+=1
   if cnt==20:break
  assert cnt==20;print('independent unconditioned global marked signed-row identity',p,cnt,'genuine seven-site strict prefixes, two arbitrary fifth parameters and both unpaid top continuations 0,7')
if __name__=='__main__':run()
