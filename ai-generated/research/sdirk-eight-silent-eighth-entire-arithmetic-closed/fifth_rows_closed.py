"""Original-fifth compatibility projections; all divisions are by paid physical factors."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-arithmetic-original-fifth-bound'))
from fifth_primary import *
from fifth_graph import ley,invc
def sr0(which):
 W4,Q5=fifth()
 (ea,et,pa,pt,_,_,_),(A,B,_,ha,hb,H,D,*_)=geometry('arithmetic')
 delta=rd(gg*gg*(B-A)*(ss-A)*(ss-B)*H);a,b,q,y=map(rd,(gg*A,gg*B,gg*ss,gg*yy));x=1-gg;c=x-gg*uu
 gu=[gg,ss-A,ss-B,x-a,x-b,c-a,c-b,x-q,c-q,H,D,yy-A,yy-B,yy-ss,x-y,c-y,rr]
 w=[];ws=[]; e3=rd((yy-A)*(yy-B)*(yy-ss)); J0,rs=geometry('arithmetic')[0][-2:];Mc=rd(J0*Az(H,4,yy)-e3*rs)
 def pp(xs):
  o=iY
  for v in xs:o=rd(o*v)
  return o
 def van(xs):return pp(xs[j]-xs[i] for i,j in combinations(range(len(xs)),2))
 heads=(a,b,q,x);V4=van(heads);cc0=rd(gg*gg*(B-A)*(ss-A)*(ss-B))
 for n in range(3):
  def sh(v):return rd(v*ley(L4,v)) if n==0 else -ley(L4,v) if n==1 else ley(L3,v)
  def ff(v):return rd((ss-B)*H*invc(ha)*sh(a)*(v-b)*(v-q)-(ss-A)*H*invc(hb)*sh(b)*(v-a)*(v-q)+(B-A)*sh(q)*(v-a)*(v-b))
  if which=='045':
   Ry=zY
   vals=(rd(delta**2*invc(ha)**2*sh(a)),rd(delta**2*invc(hb)**2*sh(b)),rd(cc0**2*sh(q)),rd(rr*ff(x)))
   for i,v in enumerate(heads):
    oth=[vv for j,vv in enumerate(heads) if i!=j]
    Ry-=(-1)**(3-i)*van(oth)*pp(y-vv for vv in oth)*vals[i]*ley(L4,v)
   ws.append(rd(V4*delta*J0*ff(y)*ley(L4,y)+Mc*rd(Ry)))
  if which=='A':
   Ee,Pe=ea,pa;e3=rd((yy-A)*(yy-B)*(yy-ss));me=rd(Ee*Az(H,4,yy)-e3*Pe)
   w.append(rd(me*ff(y)-Ee*delta*sh(y)))
   for v in (A,B,ss):assert Az(w[-1],5,v)==0
 _,_,T,h,j,M=build();rows=[lift(z) for z in M[0]],[lift(z) for z in M[1]],w
 if which=='045':rows=[lift(z) for z in M[0]],W4,ws
 f=rd(sum((rd(rows[0][i]*rows[1][(i+1)%3]-rows[0][(i+1)%3]*rows[1][i])*rows[2][(i+2)%3] for i in range(3)),zY))
 return T,h,gu,Q5,f

def companion(which):
 T,h,gu,Q5,f=sr0(which)
 assert which in ('A','045')
 if which=='A':
  e0=(3,1,1,0,0,0,0,0,0,0,0,1,1,1)
  e1=(7,6,6,1,1,1,1,1,1,4,2)
  e2=0;grades=[(19,2,15,3),(64,0,19,9),(164,0,53)]
 else:
  e0=(9,3,3,1,1,0,0,1,0,1,0,2,2,2,1)
  e1=(8,6,6,1,1,0,0,1,0,2,1)
  e2=6;grades=[(17,2,17,6),(64,0,34,18),(176,0,80)]
 def cut(f,ex):
  for w,i in zip(gu,ex):
   if i:f=div6(f,rd(w**i))
  return f
 f=cut(f,e0);z=cut(sy6(lift(h),f),e1);cc=qres(Q5,z)
 if e2:cc=divK(cc,red(shrink(gu[10])**e2))
 dg=[f.degrees()[2:],z.degrees()[2:],cc.degrees()[2:]]
 assert dg==grades
 print('original',which,'accepted quotient source grades g,z,s[,y]',dg,'exact physical gauge vectors',e0,e1,e2,flush=True)
 return cc

def project(T,F,A,M,P,place):
 p,t0,u0=place
 s=lambda v:specgs(v,p,t0,u0)
 tt=s(T);assert tt.degrees()==(45,11) and s(P).degrees()==(9,0)
 # Every coordinate of each input polynomial is reduced. In particular the
 # stated s grade of each fixed source resultant is attained after reduction.
 ff,aa,mm=map(s,(F,A,M))
 assert [v.degrees() for v in (ff,aa,mm)]==[(140,50),(164,53),(176,80)]
 g=nmod_poly([0,1],p);P9=un(s(P),p);assert P9.leading_coefficient()==1 and P9.gcd(P9.derivative())==1
 fs=[un(tt.resultant(v,1),p) for v in (ff,aa,mm)]
 print('exact fixed-grade gamma determinants',p,[(v.degree(),int(v.leading_coefficient())) for v in fs],flush=True)
 original,a,b=fs;f,rem=divmod(original,g**53*P9**16)
 assert not rem and f.degree()==3577 and original.degree()==3774
 if p==65521:
  assert original.leading_coefficient()==47071 and original.gcd(a).gcd(b)==g**20*P9**8
 for mix in range(1,64):
  q=(a+mix*b)%f
  if f.gcd(q)==1:break
 else:raise AssertionError('no simple separating combination')
 seq,dig=cert(f,q,p)
 print('source-paid main quotient and finite Bezout',p,'fixed A + m*(045)',mix,'degrees and LCs',f.degree(),int(f.leading_coefficient()),q.degree(),int(q.leading_coefficient()),'original 4-polynomial Bezout digest',dig,flush=True)
 if p==65521:
  code=(Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative/SDIRK8EntireArithmeticClosed.lean').read_text()
  for lab,row in zip('fquv',seq):
   vv=next(l.split(' := ')[1] for l in code.splitlines() if l.startswith('private def '+lab+' : Nat := 0x'))
   assert int(vv,16)==int.from_bytes(b''.join(k.to_bytes(6,'little') for k in row),'little')
  assert dig=='5be508d2d2302fa376a535bdc87c6cf3ba6996c40322f2486836bd5a6e7f6759'
 return seq

def run():
 T,F=primary();A=companion('A');M=companion('045');P=rank_source()[-2]
 for place in ((65521,181,34073),(1783,79,191)):
  project(T,F,A,M,P,place)
if __name__=='__main__':run()
