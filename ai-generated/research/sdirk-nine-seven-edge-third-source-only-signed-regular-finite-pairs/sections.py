"""Compare all specialized integral homogeneous forms with both complete paid section carriers."""
from certify import *
from flint import nmod_mat as M
def run():
 F,Q,pls=saturated();red=reducer(pls)
 g=curve.head(q0:=Bi(field.q),Bi(field.u),x,y,Bi,Bi.inverse);mu=g['m'];L=g['L'];P=curve.mul([-3*q0,Bi(1)],L(3));l=mu(7,[Bi(1)]);d=mu(3,[Bi(0)]+P)-4*q0*mu(3,P);v=red(l*d);assert all(int(t[0])for t in v);print('literal two-fourth feature determinant lambda(n1-4q n0), both residue units',[int(t[0])for t in v])
 RR=lambda S:[[[v[k]for v in r]for r in [[red(f)for f in e]for e in S]]for k in range(len(pls))];ff,qq=RR(F),RR(Q)
 d=R/'sdirk-nine-seven-edge-third-joint-second-clock-cover';sys.path.insert(0,str(d));c0=fetch('original_fixed_slices',d/'original.py');cs=c0.dataset(False);print('reconstructed nominal coefficient sections',flush=True)
 for k,(p,q,u)in enumerate(pls):
  fx,qx=[list(map(flat,A))for A in cs[k]];assert qx==qq[k]
  assert all(F0==F1 for j,(F0,F1)in enumerate(zip(fx,ff[k]))if j!=3)
  d=2
  row=lambda rr:[int(f[j])for i,f in enumerate(rr)for j in range(d+1)]
  A=M([row(r) for r in fx],p);C=M([row(r)for r in fx]+[row(ff[k][3])],p);assert C.rank()==A.rank()==6;Z,nn=C.transpose().nullspace();assert nn==1
  v=[int(Z[i,0])for i in range(7)];assert v[3] and v[6]
  b=[-n*pow(v[6],-1,p)%p for n in v[:6]]
  assert all(sum((x[i]*z for x,z in zip(fx,b)),0)==t for i,t in enumerate(ff[k][3]))
  print('all 72 saturated signed cubic affine entries and 126 quartic entries matched (tau coefficient pairs) at (p,q,u,x=2q)',p,q,u,'constant six-row map for replaced cubic',b,'nonzero determinant',b[3])
if __name__=='__main__':run()
