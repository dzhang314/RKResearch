"""Undivided literal fifth equations, including dark fourth and pure-s specializations."""
from sympy import QQ, factor, symbols, Poly, gcd, resultant, subresultants, Matrix
from sympy.polys.fields import field
def gauss(M,B):
 A=[list(r)+[b] for r,b in zip(M,B)]; n=len(A)
 for k in range(n):
  i=next(i for i in range(k,n) if A[i][k]); A[k],A[i]=A[i],A[k]
  v=A[k][k]; A[k]=[x/v for x in A[k]]
  for j in range(k+1,n):
   if A[j][k]: A[j]=[x-A[j][k]*y for x,y in zip(A[j],A[k])]
 out=[None]*n
 for k in range(n-1,-1,-1): out[k]=A[k][-1]-sum((A[k][j]*out[j] for j in range(k+1,n)),A[k][k]-A[k][k])
 return out

def setup(K,s,u,b,solve=gauss):
 z,o=K(0),K(1)
 ys=[z,s,o,s,u,o]
 dp=s-K(3)/2; ds=-s*s/2-3*(1-s)*b/s
 d=[z,-s*s/2,dp,ds,z,z]
 P=(dp+o/2)/s; S=(s*s/2+ds-b)/s
 G=[[],[s],[1-P,P],[s-S-b,S,b]]
 dot=lambda R,V:sum((a*b for a,b in zip(R,V)),z)
 Cg=[x**3 for x in ys]; Ch=[x*y for x,y in zip(ys,d)]
 def gh(R,y):return dot(R,Cg)-y**4/4,dot(R,Ch)
 def base(h):return [[o]*h,ys[:h],[y*y for y in ys[:h]],d[:h]]
 G.append(solve(base(4),[u,u*u/2,u**3/3,z]))
 gu,hu=gh(G[-1],u)
 p0=solve(base(4),[o,o/2,o/3,z])+[z]
 p1=solve(base(4),[-o,-u,-u*u,z])+[o]
 gp0,hp0=gh(p0,o); dg,dh=dot(p1,Cg),dot(p1,Ch)
 def set_p(k):
  G1=G+[[x+k*y for x,y in zip(p0,p1)]]
  gg,hh=map(list,zip(*(gh(R,y) for R,y in zip(G1,ys))))
  return G1,gg,hh
 I=lambda y:y**5/5-(1+s+u)*y**4/4+(s+u+s*u)*y**3/3-s*u*y*y/2
 L=lambda a,b:((s-u)*a+(1-s)*b)/(1-u)
 tests=base(6)+[Cg,Ch]
 def set_s(gs,hs):
  row=solve(tests,[s,s*s/2,s**3/3,z,s**4/4+gs,hs]); assert all(not (x-y) for x,y in zip(gh(row,s),(gs,hs)))
  return row
 return dict(G=G,ys=ys,d=d,gu=gu,hu=hu,gp0=gp0,hp0=hp0,dg=dg,dh=dh,I=I,L=L,set_p=set_p,set_s=set_s,dot=dot,tests=tests)

def compute(K,s,u,b,g,which):
 D=setup(K,s,u,b)
 gu,hu,gp0,hp0,dg,dh=[D[k]for k in ('gu','hu','gp0','hp0','dg','dh')]
 if which=='g':
  eta=hu/gu;div=dh-eta*dg; rhs=eta*gp0-hp0
  k=rhs/div
  gs,hs=g,eta*g
 else:
  assert not gu
  div=dg;rhs=-gp0;k=rhs/div
  gs,hs=K(0),g
 G,vg,vh=D['set_p'](k); S=D['set_s'](gs,hs)
 ep,eu=(vg[-1],vg[-2])if which=='g' else(vh[-1],vh[-2])
 I,L,D0=D['I'],D['L'],D['dot']
 VP=[I(K(1)), D0(G[-1],vg),D0(G[-1],vh)]
 VS=[I(s),D0(S,vg),D0(S,vh)]
 VU=[I(u),D0(G[-2],vg),D0(G[-2],vh)]
 assert eu
 F=[VS[j]*ep-g*L(VP[j],VU[j]*ep/eu)for j in range(3)]
 D.update(ep=ep,eu=eu,div=div,rhs=rhs,k=k,VP=VP,VS=VS,VU=VU)
 return F,D

def poly(num,var):return Poly(num.as_expr().as_numer_denom()[0],var)
def minors(F,E):
 A=[poly(x,E)for x in F]; assert [p.degree()for p in A]==[1,1,1]
 G=[]
 for i,j in [(0,1),(0,2),(1,2)]:
  P=A[i].nth(1)*A[j].nth(0)-A[j].nth(1)*A[i].nth(0);G.append(P)
 return G

def exact_quotient(P,Q,S,U):
    return Poly(P,S,U).exquo(Poly(Q,S,U)).as_expr()

def g_case():
    K,s,u,b,g=field('s,u,b,g',QQ)
    S,U,B,E=symbols('s u b g')
    expr=lambda x:x.as_expr()
    F,D=compute(K,s,u,b,g,'g')
    a=4*S*U-6*S-3*U**2+4*U
    c=6*S*U-4*S-4*U+3
    mat=Matrix([[expr(x) for x in r] for r in D['tests']])
    dp=(2*S-3)/2
    assert factor(mat[:4,:4].det()+3*B*(S-1)**2)==0
    assert factor(mat.det()-3*B*U*(S-1)**3*(S-U)*dp*(U-1))==0
    assert factor(expr(D['gu'])-U**2*a/12)==0
    assert factor(expr(D['hu'])-dp*U**2*(U/3-S/2))==0
    assert factor(a.subs(U,3*S/2)+3*S**2/4)==0
    assert factor(expr(D['div'])+U**2*(S-U)*dp*(2*S-U)/a)==0
    assert factor(expr(D['rhs']).subs(U,2*S)-dp*(2*S-1)/4)==0
    assert factor(expr(D['ep'])-a*c/(12*U*(2*S-U)))==0
    print('original donors: live 4x4 and 6x6 minors; u fourth and p pivot exceptional guards')
    # Dark p: pure primitive fixes the two symmetric sums exactly.
    q=10*S**2-12*S+3
    assert factor(expr(D['VP'][0])+(10*S*U-5*S-5*U+3)/60)==0
    # Check elimination equations at the only proposed old p dark clock fibre.
    for v in (c, expr(D['VP'][0])):
        assert not Poly(v.subs(U,QQ(6,5)-S),S).rem(Poly(q,S))
    num,den=expr(D['VP'][1]).as_numer_denom()
    num0=Poly(num.subs(U,QQ(6,5)-S),S).rem(Poly(q,S))
    assert num0.as_expr()==-QQ(21,25)*S+QQ(36,125)
    assert gcd(num0,Poly(q,S)).degree()==0
    assert gcd(Poly(den.subs(U,QQ(6,5)-S),S),Poly(q,S)).degree()==0
    print('dark p: original pure and g primitives exclude both quadratic specializations')
    assert all(not expr(x).has(B) for x in F)
    common=a*c*(S-U)*S**3*U*(S-1)
    MM=[-144*common,72*common*(2*S-3),-72*common*S*U*(S-1)*(S-U)*(2*S-3)*(2*S-U)]
    P=[exact_quotient(x,y,S,U) for x,y in zip(minors(F,E),MM)]
    assert [Poly(x,U).degree()for x in P]==[4,3,2]
    atom=8*S**3-37*S**2+55*S-25
    assert factor(resultant(P[0],P[1],U)+864*S**12*(S-1)**9*(2*S-1)**4*(4*S-3)*atom)==0
    def fib(k):return Poly(gcd(*(x.subs(S,k) for x in P[:2])),U).monic().as_expr()
    assert factor(fib(QQ(1,2))-(U-1)**2)==0
    assert fib(QQ(3,4))==U
    print('live p: first two saturated augmented minors force 1/2, 3/4 or the stated cubic')
    r=-(16*S**2-45*S+25)/5
    sub=Poly(subresultants(P[0],P[1],U)[-2],U)
    assert sub.degree()==1
    assert gcd(sub.nth(1),atom)==1
    mode=lambda x:Poly(x,S).rem(Poly(atom,S))
    assert not mode(sub.as_expr().subs(U,r))
    assert all(not mode(y.subs(U,r)) for y in P[:2])
    val=mode(P[2].subs(U,r))
    assert val and gcd(val.as_expr(),atom)==1
    assert not mode(expr(D['I'](s)).subs(U,r))
    pure_line=D['L'](D['I'](K(1))/D['ep'],D['I'](u)/D['eu'])
    num,den=expr(pure_line).as_numer_denom()
    assert not mode(num.subs(U,r)) and gcd(den.subs(U,r),atom)==1
    print('cubic pure s is exactly 0/0; undivided g/h augmented minor is a unit')
    print('s=1/2 and 3/4 force u=1 and 0 respectively')

def h_case():
    K,u,b,g=field('u,b,g',QQ); U,B,E=symbols('u b g')
    s=u*(3*u-4)/(4*u-6)
    F,D=compute(K,s,u,b,g,'h')
    H0=3*U**2-10*U+9
    H1=3*U**2-8*U+6
    H2=9*U**2-17*U+9
    ds=[Poly(h,U).discriminant() for h in (H0,H1,H2)]
    assert ds==[-8,-8,-35]
    assert factor(D['ep'].as_expr()+H0*H2/(24*(2*U-3)**2))==0
    assert factor(D['eu'].as_expr()+U**4*H0/(24*(2*U-3)**2))==0
    assert factor(D['div'].as_expr()-U**2*(U-2)*(U-1)/(2*(2*U-3)))==0
    assert all(not x.as_expr().has(B) for x in F)
    M=minors(F,E)
    R=gcd(gcd(M[0],M[1]),M[2])
    assert factor(R-576*U**4*(U-2)*(2*U-3)**4*(3*U-4)**3*H0*H1*H2)==0
    print('pure h: three exact augmented minors have only collisions or strict real quadratics')

if __name__=='__main__':
    g_case()
    h_case()
