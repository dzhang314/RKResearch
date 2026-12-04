from bootstrap import *
class D3:
 def __init__(s,v,ds=None):
  if isinstance(v,D3):s.v,s.d=v.v,v.d
  else:s.v=A(v);s.d=[Z,Z,Z]if ds is None else ds
 def __add__(x,q):q=D3(q);return D3(x.v+q.v,[v+w for v,w in zip(x.d,q.d)])
 __radd__=__add__
 def __neg__(x):return D3(-x.v,[-t for t in x.d])
 def __sub__(x,q):return x+(-D3(q))
 def __rsub__(x,q):return D3(q)-x
 def __mul__(x,q):q=D3(q);return D3(x.v*q.v,[v*q.v+w*x.v for v,w in zip(x.d,q.d)])
 __rmul__=__mul__
 def inv(x):v=1/nz(x.v);return D3(v,[-t*v*v for t in x.d])
 def __truediv__(x,q):return x*D3(q).inv()
 def __rtruediv__(x,q):return D3(q)*x.inv()
 def __pow__(x,n):return D3(x.v**n,[n*x.v**(n-1)*t for t in x.d])if n else D3(1)
def sc(x,p,ret=False):
 l,m,n=x;new=p.copy();new['l']=l;d=scalar(m,n,new,True);q=d['T'];r=d['pc'][-1];de=-sum((v/(j+5)for j,v in enumerate(q)),0)/r;om=d['HH'][0]/q[1];g=1-64*om+de*(176679360-8657288640*om);fs=d['out']+[g];return (d,de,om,fs)if ret else fs
def joint3():
 pre=shape0();xn=[A('.7333508639694832'),A('.2283276076476513'),A('.8604546213808958')]
 def fx(x):
  fs=sc([D3(z,[O if i==j else Z for j in range(3)])for i,z in enumerate(x)],pre);return M([[q.v]for q in fs]),M([q.d for q in fs])
 for _ in range(7):
  f,j=fx(xn);h=j.solve(f).entries();xn=[(v-w).mid()for v,w in zip(xn,h)]
 f,j=fx(xn);J=M([[z.mid()for z in row]for row in j.tolist()]).inv();rad=A('1e-185');box=[v+A(0,rad)for v in xn];_,jb=fx(box);K=M([[int(i==j)for j in range(3)]for i in range(3)])-J*jb;rag=max(sum(abs(t).upper()for t in row)for row in K.tolist());dis=max(abs(t).upper()for t in(J*f).entries());assert dis+rad*rag<rad;d,de,om,fs=sc(box,pre,True);check(fs,'1e-117');pre['l']=box[0];pre['de']=de;pre['om']=om;return pre,d,(dis,rag,jb.det())
