from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-pure-cubic-one-shared-all-placements'))
from source import *
from flint import nmod_mpoly_ctx
@lru_cache(None)
def buildall():
 (Ea,Et,Pa,Pt,Q5,J,rs0),(A,B,m,ha,hb,H,D,*_)=geometry('star')
 Ea,Et,Pa,Pt,Q5,J,rs0,A,B,ha,hb,H,D=map(src,[Ea,Et,Pa,Pt,Q5,J,rs0,A,B,ha,hb,H,D])
 # g now denotes t=x/gamma in this source. b0=t+1=1/gamma.
 h0=g+1
 homog=lambda f,n:red(sum((op(f,2,k)*h0**(n-k) for k in range(n+1)),O))
 Ea,Et,Pa,Pt,Q5,D=[homog(k,4) for k in (Ea,Et,Pa,Pt,Q5,D)]
 S=red(y**3-R(3,2)*h0*y**2+R(3,5)*h0*h0*y-R(1,20)*h0**3)
 L=red(y**4-2*h0*y**3+R(9,7)*h0*h0*y*y-R(2,7)*h0**3*y+R(1,70)*h0**4)
 ea=lambda f,t:ev(f,0,t)
 Sa,Sb,Ss=map(lambda z:ea(S,z),(A,B,s));La,Lb,Ls=map(lambda z:ea(L,z),(A,B,s))
 e2=red((s-A)*(s-B));D0=red((B-A)*e2);dd=red(D0*H);e3=red((y-A)*(y-B)*(y-s))
 F=red((s-B)*H*Sa*inv(ha)*(y-B)*(y-s)-(s-A)*H*Sb*inv(hb)*(y-A)*(y-s)+(B-A)*Ss*(y-A)*(y-B))
 assert ea(F,A)==red(dd*Sa*inv(ha)) and ea(F,B)==red(dd*Sb*inv(hb)) and ea(F,s)==red(D0*Ss)
 hy=ev(H,1,y)
 P2=exact(red(dd*S-F*hy),e3)
 M=red(Ea*P2+Pa*F)
 MT=red(Et*P2+Pt*F)
 r2=red(-Sa*La*inv(ha)**2*(s-B)*H*dd*(y-B)*(y-s)+Sb*Lb*inv(hb)**2*(s-A)*H*dd*(y-A)*(y-s)-Ss*Ls*D0*(B-A)*(y-A)*(y-B))
 assert ea(r2,A)==red(-dd**2*Sa*La*inv(ha)**2) and ea(r2,B)==red(-dd**2*Sb*Lb*inv(hb)**2) and ea(r2,s)==red(-D0**2*Ss*Ls)
 k0=exact(red(F*F*L+S*r2),e3)
 U=exact(red(ea(S,g)*k0-ea(k0,g)*S),y-g)
 print('universal degrees y,s,t',[(str(k),z.degrees()[:3]) for k,z in [('M',M),('U',U),('P2',P2),('Pa',Pa)]],flush=True)
 F2=op(F,0,2);St=ea(S,g)
 return A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St
def evalratio(f,top,bot):
 n=f.degrees()[0];return red(sum((op(f,0,k)*top**k*bot**(n-k) for k in range(n+1)),O))
def polyred(f,h):
 # monic primitive in lex over the coefficient field, with scalar leading.
 if not h or h.degrees()[:3]==(0,0,0):return f,0
 v0=h.to_dict();e=max(e[:3] for e in v0);lead=O
 for (k,l,j,a,b),q in v0.items():
  if (k,l,j)==e:lead+=q*v**a*w**b
 h=red(h*inv(lead));n=0
 while f:
  q,r=divmod(f,h);q,r=red(q),red(r)
  if r:break
  assert red(q*h)==f;f=q;n+=1
 return f,n
@lru_cache(None)
def branches(mode):
 A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St=buildall()
 if mode=='contact':
  top=-op(Pa,0,0);bot=op(Pa,0,1);B0=P2
 else:top=3*s-1;bot=I*2;B0=M
 f=evalratio(B0,top,bot);u=evalratio(U,top,bot)
 # true fifth never equals any other known ordinary node; S,T are coprime everywhere.
 guards=[('infinite',g+1),('s-A',s-A),('s-B',s-B),('t-A',g-A),('t-B',g-B),('t-s',g-s),('S(A)',ev(S,0,A)),('S(B)',ev(S,0,B)),('S(s)',ev(S,0,s)),('S(t)',St),('H4',H),('T2',F2),('D',D),('yden',bot),('y-A',top-bot*A),('y-B',top-bot*B),('y-s',top-bot*s),('y-t',top-bot*g),('S(y)',evalratio(S,top,bot))]
 out=[]
 for label,z in [('head',f),('weight',u)]:
  cuts=[]
  for nm,h in guards:
   z,k=polyred(z,red(h))
   if k:cuts.append((nm,k))
  print('reduced star',mode,label,z.degrees()[:3],'terms',len(z),'cuts',cuts,flush=True);out.append(z)
 return *out,top,bot
def mod(f,p,V):
 C=nmod_mpoly_ctx.get(('y','s','g'),p);a={}
 for (i,j,k,e,l),d in f.to_dict().items():
  a[i,j,k]=(a.get((i,j,k),0)+int(d.p)*pow(int(d.q),-1,p)*pow(V,e,p))%p
 return C.from_dict(a)
