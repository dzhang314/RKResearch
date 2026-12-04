from priorcuts import *
from fractions import Fraction as R
def jac(n):
 mu=[1/R((k+2)*(k+3))for k in range(2*n+1)];pc=solve([mu[j:j+n]for j in range(n)],[-mu[n+j] for j in range(n)])+[R(1)];return [A(v.numerator)/v.denominator for v in pc]
j5,j7=jac(5),jac(7)
def one(b,ret=False):
 bv=b.v if isinstance(b,J)else b;o=type(b)(1);z=type(b)(0);poly=P(add(j7,j5,bv));root=[]
 for lo,hi in [('.057','.069'),('.189','.204'),('.361','.381')]:
  x=rt(poly,lo,hi,650);nz(poly.derivative()(x));root.append(J(x,[-P(j5)(x)*d/nz(poly.derivative()(x))for d in b.d])if isinstance(b,J)else x)
 nodes=[z]+root+[o/2]+[o-x for x in reversed(root)]+[o];Ht=mul([z,-o,o],add(j7,j5,b));HH=[sum((Ht[k]/(k-j)for k in range(j+1,len(Ht))),z)for j in range(len(Ht)-1)];der=[j*Ht[j]for j in range(1,len(Ht))];w=[pp(HH,vv)/pp(der,vv)for vv in nodes];me=root;vs=nodes[4:8];pm=hull(vs);M=hull([z]+me);W=[q*(1-x)*pp(pm,x)for q,x in zip(w[1:4],me)]
 def fun(j,pol):return sum((ws*(1-x)**j*pp(pri(mul(M,pol)),x)for ws,x in zip(W,me)),z)
 L0=[fun(0,[z]*j+[o])for j in range(4)];L1=[fun(1,[z]*j+[o])for j in range(3)];D=determinant([L0[:3],L0[1:],L1]);return locals()if ret else[D]
def grow():
 bmin=A('.0495244890');bmax=A('.0495244894');wide=(bmin+bmax)/2+A(0,(bmax-bmin)/2);e0=one(bmin)[0];e1=one(bmax)[0];nz(e0);nz(e1);assert (e0>0)!=(e1>0);full=one(wide,True);assert all(x>0 for x in full['w']);box,det,rr,off=contraction(one,['.04952448918175165'],1,radius='1e-110');g=one(box[0],True);assert all(x>0 for x in g['w']);rr0=[]
 for i,t in enumerate(g['vs']):
  card=hull(g['vs'][:i]+g['vs'][i+1:]);der=pp(card,t);scale=g['fun'](0,[x/der for x in card]);nz(scale);rr0.append(-pp(g['M'],t)/(der*scale))
 print('single common scalar branch, confirming signs',e0.str(8),e1.str(8),'positive rule at',box[0].str(14),'derivative',det.str(10));print('measured',*[v.str(12)for v in g['me']],'virtual',*[v.str(12)for v in g['vs']],'smallest mass',min(g['w']).str(12));print('four nonzero prescribed early-hull multipliers',*[v.str(10)for v in rr0]);a=g['L0'];minor=a[0]*a[2]-a[1]**2;nz(minor);check([sum((w*x**j for x,w in zip(g['nodes'],g['w'])),Z)-O/(j+1)for j in range(14)],'1e-75');print('independent scalar companion rows, two-by-two minor',minor.str(12));return locals()
if __name__=='__main__':grow()
