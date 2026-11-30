"""One additional undifferentiated 3-by-3 minor, no chart-local factors suppressed."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent;trans=here.parent/'sdirk-eight-mixed-quintic-arithmetic-compact-clock-transport-weight-independent-eighth';sys.path.insert(0,str(trans))
from compact import support,support_from_reconstructed,p,v,u
from fourthbound import f,ratioforms,Q,QP,NP,physical,sha256,lru_cache,reduce,combinations
from flint import nmod_mpoly_ctx
from cosets import result
@lru_cache(None)
def raw():
 rows,gs=ratioforms();Q5=f.geometry('arithmetic')[0][4];C=nmod_mpoly_ctx.get(('g','s','y','z'),p);g,s,y,z=C.gens()
 assert sum(max(a.degrees()[3] for a in rows[j]) for j in (0,2,4))==3 and sum(max(a.degrees()[5] for a in rows[j]) for j in (0,2,4))==7
 def cv(m):
  D={}
  for (i,j,gg,rr,ss,yy),a in m.to_dict().items():
   e=(gg,ss,yy,rr);D[e]=(D.get(e,0)+int(a.p)*pow(int(a.q),-1,p)*pow(v,i,p)*pow(u,j,p))%p
  return C.from_dict(D)
 M=[[cv(a) for a in row] for row in rows];q=cv(Q5);cross=lambda a,b,c:sum((c[i]*(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]) for i in range(3)),C.constant(0))
 a,b=(2+2*v)%p,(3+4*v)%p;t=1-g;c=t-u*g;pad=g**4*(s-a)**2*(s-b)**2*(t-g*a)*(t-g*b)*(c-g*a)*(c-g*b)*(t-g*s)*(c-g*s);h,rr=divmod(cross(*M[:3]),pad);assert rr.is_zero() and h.degrees()==(20,17,0,3)
 # The final minor is W0,W2,W5 (indices 0,2,4 in this five-row array).
 m=cross(M[0],M[2],M[4]);assert m.degrees()==(42,34,7,3)
 b=h.resultant(m,3);assert b.degrees()==(168,108,21,0)
 a=q.resultant(b,2);assert q.degrees()[2]==2 and a.degrees()==(420,246,0,0)
 # U a unit. Reverse at the observed degree; any other source grade differs by a unit power of U.
 cc=nmod_mpoly_ctx.get(('U','s'),p);a=cc.from_dict({(420-i,j):v for (i,j,k,l),v in a.to_dict().items()});assert a.degrees()==(332,246)
 print('unconditional raw W0,W2,W5 fixed z=(3,3), y=(2,21) profile; reversed reduced U,s grades 332,246',flush=True);return a
def filter_planes(AA,BB,H,rem):
 cut=raw();z=result(cut,AA,p);assert z.degree()==47301;g=rem.gcd(z);old=H.gcd(z);assert old.degree()==2577 and g.degree()==2169
 ff=sorted(g.factor()[1],key=lambda a:(a[0].degree(),tuple(map(int,a[0].coeffs()))));b=reduce(lambda a,q:a*q[0]**q[1],ff,NP([1],p));assert b==g and len(ff)==65 and sum(q.degree() for q,e in ff)==1428
 print('one complete reduced companion grade:',z.degree(),'whole gcd',old.degree(),'transported gcd',g.degree(),'65 irreducibles, 1428 distinct reciprocal diagonal residues',flush=True);return [q for q,e in ff]
