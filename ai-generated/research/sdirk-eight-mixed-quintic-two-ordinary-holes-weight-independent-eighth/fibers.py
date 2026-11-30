from common import *
import star as st,arithmetic as ar

def univariate(z,p):
 d=z.to_dict();assert all(not a and not b for i,a,b in d);return nmod_poly([d.get((i,0,0),0) for i in range(z.degrees()[0]+1)],p)
def named(fr,v,p):return fr+('Plus' if v>0 else 'Minus')+('Main' if p==1031 else 'Control')
def unique(f):return f//f.gcd(f.derivative())/f.leading_coefficient()
def store(p,n,out,name):
 h=unique(n);assert h.gcd(h.derivative()).degree()==0 and sum(x.degree() for x,v in out)==h.degree();assemble(p,h,out,name,'twoOrdinaryHoles')

def star(p,v,u,direct=False):
 check(p,v,u);R0,M0,E,V,R,M,F,ax,bx,Hb=st.orig();r0,m0=[st.reduced(z,p,u) for z in (R0,M0)];assert (r0.degree(),m0.degree())==(3,9) and r0.gcd(m0).degree()==0;rec=[]
 for f,e in r0.factor()[1]:
  K,P,g=field(f,p);z=P(list(map(int,m0.coeffs())))(g)
  if direct:
   X=P.gen();a,b=K(2+2*v),K(2-2*v);h,_=HC(K,X,g,a,b,K(0));L=X**4-2*X**3+K(9)*X**2/7-K(2)*X/7+K(1)/70;C=X**3-3*X**2/2+3*X/5-K(1)/20;cs=[t%h for t in (X*L,-L,C)];n0=sum((cs[0][i]*(cs[1][j]*cs[2][k]-cs[1][k]*cs[2][j]) for i,j,k in ((0,1,2),(1,2,0),(2,0,1))),K(0));assert not n0.is_zero()
  rec.append((f,int(z.norm())*int(r0.leading_coefficient())*int(m0.leading_coefficient())%p))
 if not direct:store(p,r0,rec,named('cubic',v,p))
 print('literal cubic quotient, original true gap and moment gcd',p,v,u,3,9,0,flush=True)
 F0=F//st.g**12;assert st.red(F0*st.g**12)==F and F.degrees()==(2,126,0,0) and min(e[1] for e in F0.to_dict())==0;n=st.reduced(F0,p,u);assert n.degree()==114 and n[0];rec=[];rows=[]
 for f,e in n.factor()[1]:
  K,P,g=field(f,p);assert not g.is_zero()
  def gv(z):
   out=[K(0)]*(z.degrees()[2]+1)
   for (i,j,a,b),c in z.to_dict().items():assert not b;out[a]+=K(int(c.p))*pow(int(c.q),-1,p)*K(u)**i*g**j
   return P(out)
  Z=[R,M,Hb];h,gate=box(K,P,list(map(gv,Z)),[z.degrees()[2] for z in Z]);unit=int((gate*g).norm())*int(n.leading_coefficient())%p;sz=[]
  for ff,ee in h.factor()[1]:
   nf,W,ip,s=extend(K,P,ff);g0=ip(g);y=(3*s-1)/2;u0=nf(u);v0=nf(v);A=2+2*v0;B=2-2*v0
   if direct:sh=alt_taps('star',nf,g0,s,y,u0,v0);ck=nodal
   else:
    x=W.gen();h4=6*g0**3-18*g0*g0*x+9*g0*x*x-x**3;q=(x*x-4*g0*x+2*g0*g0)*(x-g0*s);a,b,ap,bp=[W([ip(t) for t in gv(z).coeffs()])(s) for z in (E,V,ax,bx)];sh=[a*h4+8*b*q,ap*h4-bp*q];ck=cardinal
   ans=[ck(nf,g0,s,y,z,u0,A,B) for z in sh];a=next((z for z in ans if not z.is_zero()),None);assert a is not None,(p,v,'star',f.degree(),ff.degree());unit=unit*int(a.norm())%p;sz.append((ff.degree(),ee))
  assert unit;rec.append((f,unit));rows.append((f.degree(),e,h.degree(),sz))
 print('star complete degree 114; projected-field degree/multiplicity, fourth-gcd degree, remaining actual clock rows',p,v,u,sorted(rows),flush=True)
 if not direct:store(p,n,rec,named('star',v,p))

def arithmetic(p,v,u,direct=False):
 check(p,v,u);bo=ar.orig();K,A,B,q5,L,Pg,F,T,ea,et,pa,pt,j,cc,pF,pT,X0,G0=[ar.md(z,p,v,u) for z in bo];pr=[Pg,K,pF,pT];gr=[ar.degree(z)[1] for z in (bo[5],bo[0],bo[14],bo[15])];assert Pg==q5.resultant(L,2) and pF==q5.resultant(F,2) and pT==q5.resultant(T,2);assert Pg.resultant(K,1)==X0;n=univariate(G0,p);assert n.degree()==117 and n[0];rec=[];rows=[]
 for f,e in n.factor()[1]:
  k,P,g=field(f,p);assert not g.is_zero()
  def mapg(z):
   out={}
   for (i,j,a),c in z.to_dict().items():out[j,a]=out.get((j,a),k(0))+int(c)*g**i
   return out
  def sp(z):
   di=mapg(z);assert all(not a for j,a in di);return P([di.get((i,0),k(0)) for i in range(z.degrees()[1]+1)])
  h,gate=box(k,P,list(map(sp,pr)),gr);unit=int((gate*g).norm())*int(n.leading_coefficient())%p;saz=[]
  for sf,se in h.factor()[1]:
   k1,P1,ip,s=extend(k,P,sf);g1=ip(g)
   def sy(z):
    ds=mapg(z);return P1([sum((ip(c)*s**j for (j,a),c in ds.items() if a==i),k1(0)) for i in range(z.degrees()[2]+1)])
   yrows=list(map(sy,(q5,L,F,T)));EH=[sy(ea),sy(et)];PH=[sy(pa),sy(pt)];jr,cr=map(sy,(j,cc));yrows+= [EH[0]*PH[1]-EH[1]*PH[0],jr*PH[0]-cr*EH[0],jr*PH[1]-cr*EH[1]];d,a=box(k1,P1,yrows,[ar.degree(z)[2] for z in (bo[3],bo[4],bo[6],bo[7])]);unit=(unit*int(a.norm()))%p;yy=[]
   for yf,ye in d.factor()[1]:
    k2,P2,i2,y=extend(k1,P1,yf);g2=i2(g1);s2=i2(s);u2=k2(u);v2=k2(v);a,b=2+2*v2,3+4*v2
    if direct:sh=alt_taps('arithmetic',k2,g2,s2,y,u2,v2);ck=nodal
    else:
     pw=lambda z:P2([i2(c) for c in z.coeffs()])(y);H0,PP=HC(k2,P2.gen(),g2,a,b,s2);kk=1+2*u2-u2*u2;c=1-g2*(1+u2);t=1-g2;sh=[(2*PP(c)-kk*PP(t))*H0-(2*H0(c)-kk*H0(t))*PP]+[pw(j)*H0-pw(l)*PP for j,l in zip(EH,PH)];ck=cardinal
    ans=[ck(k2,g2,s2,y,z,u2,a,b) for z in sh];z=next((q for q in ans if not q.is_zero()),None);assert z is not None,(p,v,'arithmetic',f.degree(),sf.degree(),yf.degree());unit=unit*int(z.norm())%p;yy.append((yf.degree(),ye))
   saz.append((sf.degree(),se,d.degree(),yy))
  assert unit;rec.append((f,unit));rows.append((f.degree(),e,h.degree(),saz))
 print('arithmetic complete degree 117; projected-field degree/multiplicity, fourth gcd and fifth fibers',p,v,u,sorted(rows),flush=True)
 if not direct:store(p,n,rec,named('arithmetic',v,p))
