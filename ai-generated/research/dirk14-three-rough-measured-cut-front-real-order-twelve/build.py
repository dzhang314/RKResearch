from front import *
def build():
 d=front();g=d['g'];vs,rs,p,q,m,n,last=[d[k]for k in('vs','rs','p','Q','m','n','last')];wt=g['wt'];W=[wt[i]for i in(0,2,4,7,8)];wv=[wt[i]for i in(1,3,5,6)];X=P([Z,O]);p=P(p);b6=P(hull(rs));sg=[w*b6(z)for z,w in zip(vs,wv)];extra=[]
 for k in range(3):
  if (sg[k]>0)!=(sg[k+1]>0):extra.append((3*vs[k]+2*vs[k+1])/5)
 extra.extend([type(O)(x)for x in ['.011','.968','.023','.986'][:4-len(extra)]]);b10=P(hull(rs+extra));cc=P(inter(vs,[-q(z)**2/nz(w*p.derivative()(z)*b10(z))for w,z in zip(wv,vs)]));nz(cc[3]);fresh=[rt(cc,vs[k],vs[k+1],625)for k in range(3)];allrough=rs+extra+fresh;h13=P(hull(allrough));kap=1/cc[3];br=[kap*q(t)**2/nz(p(t)*h13.derivative()(t))for t in allrough];b=[W[0],Z,Z,*br[:3],W[2],br[3],W[1],*br[4:6],W[3],*br[6:],W[4]]
 c=d['c']+extra+fresh+[O];mark=d['mark']+[p(t)for t in extra+fresh]+[Z];hd=d['hd']+[Z]*8;gf=[v/nz(q(t))for t,v in zip(c,mark)];allz=c+vs;[nz(x-y)for i,x in enumerate(allz)for y in allz[:i]];assert all(Z<x<O for x in allz[1:19]+vs);yy=[1-x for x in c];S,T=[list(v)for v in zip(*[d['shell'](t,h,ff,d['U'],d['V'])for t,h,ff in zip(c,hd,mark)])]
 for j,poly0 in enumerate(d['corr']):
  for i in range(20):T[i][j]+=hd[i]*pp(poly0,c[i])
 rows=[rr+[Z]*(20-len(rr))for rr in d['rows']];A10=d['A10']
 for i in range(12,20):rows.append(A10.solve(M([[v]for v in T[i]])).entries()+[Z]*10)
 A=rows;ss=list(map(list,zip(*S)));L,Lt=adj(c,b,gf,7)
 def La(w):return [dot(w,col)for col in zip(*A)]
 res=[[t-u for t,u in zip(tgt,La(w))]for w,tgt in zip(L,Lt)];check([dot(v,w)for v in res for w in ss],'1e-70');r7=M([row[-7:]for row in L]);nz(r7.det());out=r7.solve(M(res)).tolist()
 for i,row in enumerate(out,13):
  for j,v in enumerate(row):
   if j<=i:A[i][j]+=v
   else:check([v],'1e-66')
 other=[B*e*y*y for B,e,y in zip(b,gf,yy)];space=ss+[[v**6 for v in c],[t*t*f for t,f in zip(c,mark)],gf];f13=M([v[:13]for v in space]);h8=M([w[-8:]for w in L+[other]]);nz(f13.det());nz(h8.det());base=La(other);check([dot(v,base)for v in ss],'1e-64');w=f13.solve(M([[Z]]*10+[[-dot(v,base)]for v in space[10:]])).entries();u=h8.solve(M([[Z]]*7+[[O]])).entries()
 for i,uv in enumerate(u,12):
  for j,wv0 in enumerate(w):A[i][j]+=uv*wv0
 for i,row in enumerate(A):
  assert all(v.is_zero()for v in row[i+1:]);check([dot(row,sv)-T[i][j]for j,sv in enumerate(ss)],'1e-57')
 for l,t0 in zip(L,Lt):check([v-u for v,u in zip(La(l),t0)],'1e-57')
 check([dot(v,La(other))for v in space],'1e-55');ell=(Lt[2][3]/b[3]-yy[3]**3/3)/gf[3];nz(ell);print('all twenty physical clocks in [0,1]; rough support',len(br),'seven completed adjoints, and extra projection; authentic reverse mark coefficient',ell.str(11))
 # Three primary front-only order-14 families: implement both scalar functionals and the direct six-point cardinal constraints. Normalize ν by L₀(1).
 M0=g['M0'];nu=[sum((q(t)*pp(M0,t)*t**j/(p(t)*b6.derivative()(t))for t in rs),Z)for j in range(4)];sc=g['L0'][0]/nz(nu[0]);check([a-sc*z for a,z in zip(g['L0'],nu)],'1e-65');m2=M([[nu[j],nu[j+1]]for j in(0,1)]);nz(m2.det());ab=m2.solve(M([[v]for v in g['L1'][:2]])).entries();check([g['L1'][2]-dot(ab,nu[2:4])],'1e-63');check([dot(b,[v**j for v in c])-O/(j+1)for j in range(14)],'1e-65');check([dot(b,[w*w*t**j for t,w in zip(c,gf)])for j in range(8)],'1e-62');print('order-14 cut scalars realized; proportionality coefficient and companion coefficients',sc.str(8),*[v.str(8)for v in ab]);a=A;return locals()
if __name__=='__main__':h=build();original(h,12)
