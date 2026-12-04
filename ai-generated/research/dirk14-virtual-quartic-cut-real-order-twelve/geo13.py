from base import *
rootbins=[('.051','.062'),('.169','.182'),('.323','.335'),('.480','.492'),('.646','.659'),('.81','.823'),('.936','.948')]
j5,j6,j7=[jac(n)for n in (5,6,7)]
def back(f,o):
    F=pri(f);return add([pp(F,o)],F,-1)
def scal(a,b,h,ret=False):
    ty=type(a);z=ty(0);o=ty(1);p7=add(add(j7,j6,a),j5,b)
    poly=P([t.v if isinstance(t,J) else t for t in p7]);rr=[]
    for ll,uu in rootbins:
        v=rt(poly,ll,uu,690);der=nz(poly.derivative()(v))
        rr.append(J(v,[-(P(j6)(v)*D+P(j5)(v)*E)/der for D,E in zip(a.d,b.d)]) if isinstance(a,J) else v)
    nodes=[z,*rr,o];HH=mul([z,-o,o],p7)
    aux=[sum((HH[k]/(k-j)for k in range(j+1,10)),z) for j in range(9)]
    dh=[j*HH[j]for j in range(1,10)];wt=[pp(aux,t)/pp(dh,t)for t in nodes]
    me=[rr[i]for i in(0,3,5)];vs=[rr[i]for i in(1,2,4,6)]
    p=hull(vs);m=me[2];M0=hull([z]+me);D=back(mul([o,-o],p),o)
    pc=inter(vs,[pp(D,t)/(h-t) for t in vs]);pi=add(pc,p,-pp(pc,o)/pp(p,o));jpi=back(pi,o)
    wv=[pp(pi,t) for t in vs];jv=[pp(jpi,t) for t in vs]
    # Test the affine V without dividing by any of the four interpolated pi-values.
    G=[determinant([[wv[i],t*wv[i],jv[i]] for i,t in [(0,vs[0]),(3,vs[3]),(j,vs[j])]])for j in (1,2)]
    jp=pri([z]+p);G1=pp(jp,m);G.append(G1)
    W=[wt[i+1]*(1-rr[i])*pp(p,rr[i])for i in (0,3,5)]
    def fun(j,S):return sum((wi*(1-mi)**j*pp(pri(mul(M0,S)),mi)for wi,mi in zip(W,me)),z)
    return locals() if ret else G
def verified():
    box,jd,rho,off=contraction(scal,['.03945881638','.0256841363','.94907301872'],3,radius='1e-152')
    g=scal(*box,True);assert min(g['wt'])>0
    print('parameters, affine root and Jacobian',*[v.str(12) for v in box],jd.str(10),'positive scalar minimum',min(g['wt']).str(11))
    z=g['vs'];w=g['wv'];j=g['jv'];lm=solve([[O,z[i]] for i in (0,3)],[j[i]/nz(w[i])for i in(0,3)])
    [nz(v) for v in w];check([pp(lm,t)*q-qq for t,q,qq in zip(z,w,j)],'1e-83')
    return box,jd,g
if __name__=='__main__':verified()
