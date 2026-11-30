from charts import *
from fiber import localshape
from common import check,field,FP,extend,box,assemble,TR
from fiber import field
import os,json

def terms(q,p):return [int(c.p)*pow(int(c.q),-1,p)%p for c in q.coeffs()]
def mp(q,p):return nmod_poly(terms(P(q),p),p)
def solve(p,v,u0,fac,alt=False,pre=None,heights=None):
 check(p,v,u0);xs,*_=orig();F,G,Z,H=[mr(z,p,u0) for z in xs] if pre is None else pre;A,B=[G.resultant(z,2) for z in (Z,H)];n1,n2=[uni(F.resultant(z,1),p) for z in (A,B)];assert (n1.degree(),n2.degree())==(759,759);hg=n1.gcd(n2)
 if heights is not None:assert [n1,n2]==[uni(mr(z,p,u0),p) for z in heights]
 print('source-height images and complete yes/yes gcd',p,u0,hg.degree(),flush=True);rec=[];base=nmod_poly([1],p)
 for fq,ex in fac:
  if len(fq)<=5:continue
  q=mp(fq,p);assert len(fq)==q.degree()+1 and q.gcd(q.derivative()).degree()==0;base*=q/q.leading_coefficient();rem,r0,gpay=split(fq);out=[];nlast=0;piv=0;ox=gap_chart(fq) if alt and len(fq)==28 and fq[-1]==1 else None
  for f,e in q.factor()[1]:
   k,pp,t=field(f,p);vx=lambda x:pp(terms(P(x),p))(t);g0=1;tgate=hg%f
   if not tgate.is_zero():
    # A nonzero evaluation of either actual original norm-before-rational-norm suffices.
    z0=next(vx(P(list(map(int,a.coeffs())))) for a in (n1,n2) if not (a%f).is_zero());unit=int(z0.norm())%p;rec.append((f,unit));continue
   def fc(z):
    di={}
    for (i,j,a),c in z.to_dict().items():di[j,a]=di.get((j,a),k(0))+int(c)*t**i
    return di
   def rpol(z):return pp([fc(z).get((j,0),k(0)) for j in range(z.degrees()[1]+1)])
   rr=pp([vx(z) for z in rem]);cases=[(rr,False)] if rr.degree()>0 else []
   if r0 is not None:cases.append((pp.gen()-vx(r0),True))
   Ar,Br=map(rpol,(A,B));gg=[fc(z) for z in (G,Z,H)];unit=int(q.leading_coefficient())*int(n1.leading_coefficient())*int(n2.leading_coefficient())%p;tags=[]
   for rj,pay in cases:
    h,w0=box(k,pp,[rj,Ar,Br],[rj.degree()]);unit=unit*int(w0.norm())%p;tags0=[]
    for rf,ee in h.factor()[1]:
     k1,W,ip,r=extend(k,pp,rf);t1=ip(t)
     def yp(z):return W([sum((ip(c)*r**j for (j,a),c in z.items() if a==b),k1(0)) for b in range(1+max((a for j,a in z),default=-1))])
     ss=list(map(yp,gg));grades=[2,5,5]
     if ox is not None:
      ua,un,pg0=ox;isact=(vx(ua)-u0).is_zero();compl=sum((vx(z)*u0**i for i,z in enumerate(un)),k(0));assert isact!=compl.is_zero()
      if isact:
       pnew=W([sum((ip(vx(row[h]))*r**j for j,row in enumerate(pg0) if h<len(row)),k1(0)) for h in (0,1)]);ss=[pnew]+ss;grades=[1]+grades
     if pay:
      ps=[]
      for j in range(2):ps.append(sum((ip(vx(a[j]))*u0**i for i,a in enumerate(gpay) if j<len(a)),k1(0)))
      ss=[W(ps)]+ss;grades=[1]+grades
     ph,pg=box(k1,W,ss,grades);unit=unit*int(pg.norm())%p;zs=[]
     for ff,m in ph.factor()[1]:
      nk,E,i2,prod=extend(k1,W,ff);ok=localshape(nk,i2(t1),i2(r),prod,nk(u0),nk(v));assert not ok.is_zero(),(p,ex,len(fq)-1,f.degree(),rf.degree(),ff.degree());assert not alt;unit=unit*int(ok.norm())%p;zs.append((ff.degree(),m,'true cardinal unit'));nlast+=f.degree()*rf.degree()*ff.degree()
     tags0.append((rf.degree(),ee,ph.degree(),zs))
    tags.append((pay,h.degree(),tags0))
   assert unit;rec.append((f,unit));out.append((f.degree(),tags))
  print('original component and honest surviving cardinal controls',p,q.degree(),int(q.leading_coefficient()),'total final before cardinal check',nlast,out,flush=True)
 assert sum(z.degree() for z,w in rec)==base.degree()==63;return base,rec
