"""Build one original maximum-coefficient left-small/right-high fit, including the actual transpose."""
from bank import *
from itertools import chain
from collections import defaultdict
from flint import fmpz_poly as ZP,fmpq_poly as QP
PLUS=[(0,0,1),(1,0,0),(0,1,0),(1,1,0),(2,0,0),(0,2,0)]
ZREDS=[[1,0,0],[0,1,0],[0,0,1],[-4,-3,6],[-24,-22,33]]
D=ZP([9088,33280,-890624,87808,10756480,-23126432,18823840,-6588344,823543]); PAY=int(D.leading_coefficient())**7
class Proof:
 def __init__(self):self.tab=[];self.ids={};self.v={};self.ind={};self.gates=[]
 def atom(self,x):
  i=id(x)
  if i in self.ind:return self.ind[i]
  rr=raw(x)
  if rr not in self.ids:self.ids[rr]=len(self.tab);self.tab.append(rr)
  j=self.ids[rr];self.v[i]=x;self.ind[i]=j;return j
 def pay(self,name,trs):
  xs=defaultdict(int)
  for c,a,b in trs:
   if c and not(a.is_zero()or b.is_zero()):xs[tuple(sorted((self.atom(a),self.atom(b))))]+=c
  xs={ab:c for ab,c in xs.items()if c}
  a=sum((c*x*y for c,x,y in trs),o);assert a.is_zero(),name
  if xs:self.gates.append((name,[(c,i,j)for(i,j),c in xs.items()]))
 def named(self,name,terms):
  a=sum((s*x*y for s,x,y in terms),o);self.pay(name,terms+[(-1,a,e)]);return a
 def closure(self,b,n,slot):
  tags,pool=b.pools[n];m,k,j,r,orient=tags[slot];assert orient
  fs=b.fits[n][slot];L=b.hi[m][r];v=b.lo[k][j];M=[[o]*13 for _ in range(13)];h=0
  for s in b.bs:
   if s.dim==1:M[h][h]=v[h];h+=1
   else:
    x,y=v[h:h+2];M[h][h]=x;M[h+1][h]=y
    M[h][h+1]=self.named(f'm01_{h}',[(-1,s.p,y)])
    M[h+1][h+1]=self.named(f'm11_{h}',[(1,e,x),(1,s.s,y)])
    h+=2
  Q=[self.named(f'adjoint_{h}',[(1,a,b)for a,b in zip(L[:-1],c)])for h,c in enumerate(zip(*M))]
  for h in range(14):
   a=[(1,c,d[h])for c,d in zip(fs,b.hi[n])]
   z=[(-n,x,y)for x,y in zip(Q,list(zip(*b.A))[h])] if h<13 else [(-1,L[-1],v[-1])]
   self.pay(f'actual_{h}',a+z)
  print('actual height index, source tag',n,slot,tags[slot], 'nonempty original scalar gates',len(self.gates),len(self.tab),'unique atom hex upper bytes',sum(map(nbytes,self.tab)))
  return self
 def arith(self):
  ss=tt=qq=mm=0;maxs=[];des=[]
  for (nm,xs) in self.gates:
   den=lcm(*(self.tab[a][0]*self.tab[b][0]for c,a,b in xs));tt+=(den.bit_length()+3)//4
   qs=[]
   for k in range(3):
    pol=ZP([]);norm=0;nz=0
    for c,ia,ib in xs:
     a,b=self.tab[ia],self.tab[ib];scale=c*(den//(a[0]*b[0]))*PAY
     for j,A in enumerate(a[1:]):
      if not A:continue
      for r,B in enumerate(b[1:]):
       t=ZREDS[j+r][k]*scale
       if t and B:
        pol+=t*ZP(list(A))*ZP(list(B));norm+=abs(t)*sum(map(abs,A))*sum(map(abs,B));nz+=1
    out,rem=divmod(QP(pol),QP(D));assert not rem and out.denom()==1;quot=out.numer();bound=norm+sum(abs(int(x))for x in D)*sum(abs(int(x))for x in quot)
    bit=max(2,int(bound).bit_length()+1);base=1<<bit;val=int(pol(base));div=int(D(base));assert div and not val%div
    # Derive the quotient from the unique signed radix digits of the single evaluated quotient.
    uu=val//div;auto=[]
    for _ in range(8):
     dig=(uu+base//2)%base-base//2;uu=(uu-dig)//base;auto.append(dig)
    assert uu==0 and ZP(auto)==quot
    qs.append((bit,nz));qq+=sum((abs(int(x)).bit_length()+3)//4 for x in quot);maxs.append(bit);ss+=nz
   des.append((nm,xs,den,qs))
  print('native candidate source: atoms',sum(map(nbytes,self.tab)),'shared denominators',tt,'term occurrences across three coefficient gates',ss,'quotient hex bytes avoided',qq,'max radix bits',max(maxs));return des
def main():
 b=Bank().build();n=5;bb=[(sum(mag(raw(x))for x in c),i)for i,c in enumerate(b.fits[n]) if i not in select[n]and b.pools[n][0][i][-1]is True]
 _,j=max(bb);v=Proof().closure(b,n,j);d=v.arith();return v,d
if __name__=='__main__':main()
