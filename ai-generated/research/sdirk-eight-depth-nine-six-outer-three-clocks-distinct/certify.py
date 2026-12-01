from contact import *
from sympy import primerange
ff=SourceFileLoader('trueContactLocalQuadratic',str(R/'sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/faces.py')).load_module()
def one(S,i,j):return tuple(map(sy,(enter(S,i,j),axis(i,j))))if i==j else(enter(S,i,j),axis(i,j))
def factor(f,h,i,j):
 a=f.resultant(h,1);dd=a.to_dict();t=pos(Z([dd.get((k,0),0)for k in range(a.degrees()[0]+1)]));facts=t.factor()[1];F0=max(facts,key=lambda x:x[0].degree())[0];g=Z([0,1]);phase=(i,j)
 h0=((g-2)**12*(2*g*g-6*g+3)**3 if i!=j else g-4 if i==1 else Z([1]));assert t==F0*h0 and F0.degree()=={(0,1):690,(0,2):690,(1,1):623,(1,2):1212,(2,2):624}[phase]
 return t,F0
def pats(F0):
 n=F0.degree();mask=(1<<(1+n))-1;out=[]
 for p in primerange(1009,4000):
  p=int(p);z=F(list(map(int,F0)),p)
  if z.degree()!=n or not z.gcd(z.derivative()).is_one():continue
  ds=sorted(f.degree()for f,m in z.factor()[1]);a=1
  for d in ds:a|=a<<d
  if mask&a!=mask:mask&=a;out.append([p,ds])
  if mask==(1<<n)+1:break
 assert mask==(1<<n)+1;return out
def vals(z,a,p):
 d=z.to_dict();return F([sum(int(c)*pow(a,int(i),p)for(i,j),c in d.items()if j==k)%p for k in range(z.degrees()[1]+1)],p)
def boundary(f,h,i,j):
 if i!=j:
  ff0=Q([3,-6,2]);arr=[]
  for z in(f,h):
   ds=z.to_dict();arr.append(ff.trim([Q([ds.get((k,l),0)for k in range(z.degrees()[0]+1)])%ff0 for l in range(z.degrees()[1]+1)]))
  assert list(map(len,arr))==[58,16];a=ff.gcdk(*arr,ff0);assert len(a)==1 and a[0].is_one()
  print('exact quadratic u-field: specialized degrees 57,15, original finite gcd one; the other rational factor u=2 is physically forbidden',flush=True)
 elif i==1:
  sets=[Z([sum(int(c)*4**int(k)for(k,l),c in z.to_dict().items()if l==j)for j in range(z.degrees()[1]+1)])for z in(f,h)];assert pos(sets[0].gcd(sets[1]))==Z([-4,1]);print('original sigma=4 yields pi=4 only, hence both ratios equal 2, forbidden',flush=True)
def gate(p,a,b,i,j):
 K=ft.oldf.FF(p,1)
 if i==j:
  H=ft.oldf.PairRing(K,K(a),K(b));u=H(K(0),K(1));v=H(a)-u
 else:H=ft.oldf.PairRing(K,K(0),K(-1));u=H(a);v=H(b)
 D0=2+i*u+j*v;assert D0.unit();g=1/D0;units=[u-v]
 for s in(u,v):
  bb=1+2*s-s*s;units.extend((s,s-1,s-2,bb,4*s-bb*(2-s),4*s**3-12*s*s+3*s+2))
 assert all(t.unit()for t in units)
 c,J=q.m.core(g,u,v);sg,qq,hh=q.cical(g,u,v);assert c[0].unit()and qq[0].unit()and qq[1].unit()and sg.is_zero()
 X=c[1]/(g*c[0]);B=qq[2]/qq[1];f=ft.coeff(g,u,B);w=sum((c*X**k for k,c in enumerate(f)),H(0));assert w.unit()
 if i!=j:assert w.b.is_zero()
 return [int(w.a),int(w.b),int(w.nr())]
def run():
 s=clock();out=[]
 for (i,j),pl in zip(roles,places):
  f,h=one(s,i,j);total,main=factor(f,h,i,j);print('role',i,j,'original bidegrees',f.degrees(),h.degrees(),'full projection degree',total.degree(),'irreducible main',main.degree(),'full polynomial digest',dg(total),flush=True);boundary(f,h,i,j);patterns=pats(main);print('main field certified by full factor-degree patterns at',[p for p,l in patterns],flush=True);rr=[]
  for p,a in pl:
   t=F(list(map(int,main)),p);assert t.degree()==main.degree()and not t(a)and t.derivative()(a);x,y=map(lambda z:vals(z,a,p),(f,h));assert [x.degree(),y.degree()]==[f.degrees()[1],h.degrees()[1]];q=x.gcd(y);assert q.degree()==1;b=-int(q[0])*pow(int(q[1]),-1,p)%p;v=gate(p,a,b,i,j);rr.append([p,a,b,v]);print('complete original irreducible-field place',p,a,b,'degrees',x.degree(),y.degree(),'true fourth unit',v[-1],flush=True)
  out.append(dict(i=i,j=j,n=main.degree(),pats=patterns,sha=dg(total),ms=dg(main),rows=rr))
 return out
if __name__=='__main__':
 t=json.dumps(run(),separators=(',',':'))+'\n';f=D/'controls.json'
 if '--emit'in sys.argv:f.write_text(t)
 else:assert f.read_text()==t
