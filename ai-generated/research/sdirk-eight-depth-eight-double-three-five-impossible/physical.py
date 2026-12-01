from flint import nmod_poly as N
def run(p,g,u,v):
 iv=lambda t:pow(int(t)%p,-1,p);s=N([0,1],p);one=N([1],p);H=lambda r: (r-1)**2*(r-2)*s**2-2*g*r*(2*r-1)*(r-2)*s+2*g*g*r*r*(r-1);n=lambda a:a.integral()-g*a;I=lambda a:int(a.integral()(1))
 def W(w):
  z=H(u)
  for ch in w:z=n(z) if ch=='N' else s*z if ch=='C' else z
  return I(H(v)(1-s)*z)
 D=W('NIN');b=W('NNC')*iv(D)%p;a=W('NCN')*iv(D)%p;cc=[g,g*(1+v)%p,g*(1+2*v)%p,(1-b)%p,(1-a)%p];assert len(set(cc))==5
 def qint(f,k):
  for i in range(k):f=n(f)
  return I(n(H(u))(1-s)*f)
 def solve(z,y):
  n=len(y);A=[[a%p for a in r]+[b%p] for r,b in zip(z,y)]
  for i in range(n):
   j=next(j for j in range(i,n) if A[j][i]);A[i],A[j]=A[j],A[i];e=iv(A[i][i]);A[i]=[h*e%p for h in A[i]]
   for j in range(n):
    if j!=i:c=A[j][i];A[j]=[(x-c*y)%p for x,y in zip(A[j],A[i])]
  return [r[-1]for r in A]
 rows=[solve([[t**k for t in cc[:j+1]] for k in range(j+1)],[qint(s**k,4-j)for k in range(j+1)])for j in range(5)];print('p phase',p,g,u,v,'long clocks',cc,'long endpoint products',[q[-1] for q in rows])
 M=[[]]
 for j in range(1,5):M.append([(rows[j-1][k]-sum(rows[j][i]*M[i][k]for i in range(k+1,j)))*iv(rows[j][j])%p for k in range(j)])
 ds=[(g*c+sum(x*y for x,y in zip(t,cc))-iv(2)*c*c)%p for c,t in zip(cc,M)];sqr=sum(w*d*d for w,d in zip(rows[4],ds))%p; assert sqr and all(rows[i][i] for i in range(5)) and all((g+sum(r)-c)%p==0 for r,c in zip(M,cc)); assert sum(w*d for w,d in zip(rows[4],ds))%p==0
 k=4*u-(1+2*u-u*u)*(2-u);beta=(1+2*u-u*u)%p;ss=2*u*(3*u-2)*iv(k)%p;d2=(iv(2)+2*u-2*u*u+ss*u)%p
 num=u*(u-2)*(4*u*u+u-2)*(2*u**5-10*u**4+5*u**3+24*u**2-6*u-6);den=u**8-8*u**7+21*u**6-6*u**5-41*u**4+4*u**3+26*u**2-2*u-4;pair=s*s-2*(u+1)*s+num*iv(den)
 D=u**5*s-4*u**5-6*u**4*s+15*u**4+8*u**3*s-6*u**3+8*u*u*s-19*u*u-3*u*s+4*u-2*s+4
 # Recover the two shifts' actual defects by a denominator-cleared pair of linear physical equations.
 dh=lambda t: iv(2)+t-t*t*iv(2)
 def dif(z):return N([z],p)
 c00=2*u*u-s*u;c01=8*u*u-u*ss-2*s*u;c10=s*u-beta*(beta-1)*iv(2);c11=2*s*u-beta*(d2-iv(2));det=c00*c11-c01*c10;B=-s*(1+2*s-s*s-beta)*iv(2);Y=(-c01+2*c00)*B*u
 dp=(dh(s)*det+Y).gcd(pair);squ=one
 for c in cc:squ*=s-(1-c)
 assert dp.is_one() and det.gcd(pair).is_one() and beta and d2 and I(squ)
 roots=sorted(int(a) for a,m in pair.roots() if m==1);assert len(roots)==2
 print('placed weight',p,'long actual defect square',sqr,'short first five defects all nonzero; remaining five-node integral',I(squ))
 return dict(p=p,u=u,g=g,v=v,clocks=cc,pivots=[q[-1] for q in rows],rows=rows,taps=M,defects=ds,longSquare=sqr,shortPair=list(map(int,pair)),thirdRoots=roots,firstThreeDefects=[iv(2),beta*iv(2)%p,d2],thirdDet=list(map(int,det)),thirdDefectNumerator=list(map(int,dh(s)*det+Y)),nodal=I(squ))
