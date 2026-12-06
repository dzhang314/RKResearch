"""Original four-label fixed rows and guarded five-label primitive determinants."""
from pathlib import Path
from collections import Counter
import runpy,itertools
d=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/check.py'))
s,p,q,Z=(d[k] for k in ('s','p','ratio','T'))
def four():
 r=lambda u:int(s['red'](u)[0]);ct=Counter()
 for tt in s['roots']:
  t=r(tt);G=list(map(r,s['gauss'](tt)))
  for e in G:
   ss=q(e,2)
   for ww in G:
    if ww==e:continue
    w=q(ww,ss);n=q(next(x for x in G if x not in (ww,e)),ss)
    for yy in map(r,s['fixed'][1:]):
     if yy==t:continue
     y=q(yy,ss);M=Z*(Z-1)*(Z-2)*(Z-w)
     I=lambda T:int(T.integral()(y))
     lo=I(M);hi=I(Z*M)
     if not lo:ct['zero denom and '+str(hi==0)]+=1;continue
     h=q(hi,lo)
     if h in (0,1,2,w,n):ct['collision '+str([0,1,2,w,n].index(h))]+=1;continue
     xs=[0,1,2,h,w];A=[]
     for z in xs:
      P=Z**0
      for a in xs:
       if a!=z:P=P*(Z-a)*q(1,z-a)
      A.append(I(P))
     if A[4]==0 or A[1]==0:
      ct[('zero weight',A[4]==0,A[1]==0)]+=1;continue
     v=q(-A[1]*(1-h)*q(1,4),A[4]*(w-2)*(w-h))
     kap=q(-(h+7),4);psih=q(h**3*(3*h*h-15*h+20),48)
     m1=q(w*w,2)+2*v;m2=q(w**3,3)+q(4*v,3);m3=q(w**4,4)+(2-w)*v
     chi=(q(5,4)*((3+h)*m3-(2+3*h)*m2+2*h*m1-q(w**5,5))+(w*w-q(2,3))*v)%p
     rr=(A[1]*(q(-1,3)-q(kap,4))+A[2]*q(1,3)+A[3]*psih+A[4]*(chi-kap*(w-2)*v))%p
     ct['nonzero '+str(rr!=0)]+=1
 assert ct=={'nonzero True':150}
 print('All 150 four-label first-fixed candidates have unit scalar reconstruction guards and nonzero actual fifth-grade residue.')

def cof(M):
 def det(A):
  return sum(sg*A[0][pi[0]]*A[1][pi[1]]*A[2][pi[2]]*A[3][pi[3]]for pi,sg in perms)%p
 return [(-1)**i*det([r[:i]+r[i+1:]for r in M])%p for i in range(5)]
perms=[(pi,(-1)**sum(pi[i]>pi[j] for i in range(4)for j in range(i+1,4))) for pi in itertools.permutations(range(4))]
def interp(vals):
 ys=list(vals);pts=list(range(len(ys)));out=0*Z;v=Z**0
 for i,x in enumerate(pts):
  out+=ys[0]*v
  ys=[q(ys[j+1]-ys[j],i+1) for j in range(len(ys)-1)];v*=Z-x
 return out
def cert(G,eidx,aidx,case):
 ee=G[eidx];ss=q(ee,2);bidx=3-eidx-aidx;a=q(G[aidx],ss);b=q(G[bidx],ss);wt=(5,8,5);eW,aW,bW=[wt[i] for i in (eidx,aidx,bidx)]
 P=Z*Z*(Z-2)*q(1,4);B=(Z-2)*P;K=-Z**2*(6*Z**2-23*Z+21)*q(1,12)
 J=Z**3*(3*Z**2-15*Z+20)*q(1,48);D0=-Z**2*q(1,4)-5*Z*q(1,4)+q(7,2)
 F=ss*Z*(132*(ss*Z)**5-330*(ss*Z)**4+300*(ss*Z)**3-120*(ss*Z)**2+20*(ss*Z)-1)
 def at(h):
  ga=(a-h)*int(B(a))%p;gb=q(-aW*ga,bW)
  kap=q(-(h+7),4)
  if case==1:
   kap=q((b-h)*(q(eW,3)+aW*int(K(a))+bW*int(J(b)))-q(int(D0(b))*aW*(a-h)*int(B(a)),b-2),aW*int(B(a))*(b-a))
  sg=(Z-h)*B;sp=K-kap*B
  pa=int(sp(a));pb=q(-q(eW,3)-aW*pa,bW)
  if case==2:
   pb=(int(J(b))+gb-q(5*(b-h)*int(B(b)),4))%p
   pa=q(-q(eW,3)-bW*pb,aW)
  xs=[1,2,a,b,h];gv=[int(sg(1)),0,ga,gb,0];pv=[int(sp(1)),q(1,3),pa,pb,int(sp(h))]
  L=cof([gv,[z*g%p for z,g in zip(xs,gv)],pv,[z*y%p for z,y in zip(xs,pv)]])
  ans=[sum(l*int(F(z))for l,z in zip(L,xs))%p]
  for base,vs in [(sg,gv),(sp,pv)]:
   A=(a-h)*(b-h)*base
   for j,k in [(2,3),(3,2)]:
    r,x=xs[j],xs[k];M=Z*(Z-1)*(Z-2)*(Z-x)
    A=A+q((vs[j]-int(base(r)))*(x-h),int(M(r)))*M*(Z-h)
   A=A.integral();ans.append(sum(l*int(A(z))for l,z in zip(L,xs))%p)
  return ans
 vals=[at(i)for i in range(14)]
 fs=[interp([v[i]for v in vals]) for i in range(3)]
 assert all(all(int(f(x))==v for f,v in zip(fs,at(x)))for x in (17,1000))
 g=fs[0].gcd(fs[1]).gcd(fs[2])
 factors=[]
 for r in (0,1,2,a,b):
  m=0
  while g.degree()>0 and not int(g(r)):g//=Z-r;m+=1
  factors.append(m)
 assert tuple(factors)==(1,1,1,1,0) and g.degree()==0
 assert tuple(f.degree() for f in fs)==((9,12,12) if case==2 else (8,11,11))
 return tuple(f.degree()for f in fs),tuple(factors),g
def main():
 r=lambda x:int(s['red'](x)[0]);count=Counter();extras=Counter()
 for tt in s['roots']:
  G=list(map(r,s['gauss'](tt)))
  for e,a in itertools.permutations(range(3),2):
   for c in range(3):
    ds,fs,g=cert(G,e,a,c);count[(c,ds,fs)]+=1;extras[(c,str(g))]+=1
 assert sum(count.values())==90
 print('All 90 ordered donor/Gaussian/chronology assignments have only the four structural collision factors in the common gcd.')
 print('After division the marker retains its full degree four (60 assignments) or five (30 assignments).')
if __name__=='__main__':four();main()
