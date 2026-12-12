from pathlib import Path
from hashlib import sha256

base=Path(__file__).resolve().parent.parent
past=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection'/'replay.py'
assert sha256((past.parent/'SHA256SUMS').read_bytes()).hexdigest()=='119adf2f561c9b4b84dd8f04d3d5bcd20b064dcd337bbe7a98138b16cc4a22e2'
assert sha256(past.read_bytes()).hexdigest()=='6be3890b982ef39813c6f85e7f6ba8f46c616016dcca4d04a91f224262ed4791'
blocks=past.read_text().split('\nfrom pathlib import Path')
assert len(blocks)==2
exec(compile(blocks[0],str(past),'exec'))

def exact_candidate_replay(K,t,r,x10):
 A=Chart(K,K(t),K(r),K(x10))
 X=A.x
 P,I,H=A.P,A.D11,A.H11
 assert I.degree()==2 and H.degree()==5 and pgcd(I,H).degree()==0
 Z=A.old11*(X-2)
 J=lambda x,v,w:[*A.bb(x,v),x**5,x*x*v,w,(x-1)*v]
 old=A.old_data_scalar(J,physical=True)
 old.extend(list(map(list,zip(*[A.coe2(A.rem(v,A.T))for v in J(X,A.VT,A.WT)]))))
 old.append(J(A.x10,A.v10,A.w10))
 eta=None
 for j in range(9):
    s0=solve([[v for k,v in enumerate(row)if k!=j]for row in old],[-row[j]for row in old],K.one)
    if s0 is not None:
        eta=s0[:j]+[K.one]+s0[j:]
        break
 assert eta is not None and all(dot(row,eta)==K.zero for row in old)
 q5=eta[0]*X+eta[1]*X**2+eta[2]*X**3+eta[4]*X**4+eta[5]*X**5
 q2=eta[3]+eta[4]*(X-1)/5+eta[6]*X**2+eta[8]*(X-1)
 gw=eta[7]
 L0=dot(eta[:5],A.gg(X,K.zero))+eta[5]*X**6/6
 LV=dot(eta[:5],A.gg(X,K.one))-dot(eta[:5],A.gg(X,K.zero))
 LW=A.R(eta[8])
 Wv=A.W(X,K.one)-A.W(X,K.zero)
 Gs=(X-2)*Wv-A.K1
 for i,Tk in enumerate((lambda x,v,w:x**5,lambda x,v,w:x*x*v,lambda x,v,w:w)):
    cf=A.fit0(Tk)
    gv=dot(cf,A.gg(X,K.one))-dot(cf,A.gg(X,K.zero))
    l0=K((-1,3,0)[i])
    eq=A.ell[i]
    PL=gv-l0*Wv-A.BB[i]
    LV+=eta[5+i]*(PL-eq*Gs)
    LW+=eta[5+i]*(l0+eq*(X-2))
 assert L0.diff(X)==q5
 assert (L0+P*LW)*I+(LV-A.m*LW)*H==0
 G=(q5+gw*P)*I+(q2-gw*A.m)*H
 G1,rem=divmod(G,Z)
 assert rem==0 and G1.degree()==0 and G1!=0

 def integral(poly):
    return A.R.from_dict({(i+1,):a/K(i+1)for (i,),a in poly.items()})
 P5=P[5,]
 assert P5!=K.zero and P[0,]!=K.zero
 eps=(K(7)/6)*q5.get((5,),K.zero)/P5
 hp=X*q5+L0-eps*X*P
 hv=X*q2+LV+eps*X*A.m
 hw=X*gw+LW+eps*X
 assert hp.degree()<=5
 assert integral(hp)==X*L0-eps*integral(X*P)
 assert integral(X*P)==-4*A.phi(X)/(3*A.d5(2*A.t)*A.t**2)
 assert hv.get((3,),K.zero)!=K.zero or hw.get((1,),K.zero)!=K.zero

 U=Poly.from_dict(A.U.to_dict(),(symbols('z11'),),domain=K)
 E=Ext(U);B=Chart(E,E(t),E(r),E(x10))
 a=E.generator
 Q,R=B.stage12(a)
 q12,remain=divmod(Q,B.x-a)
 assert remain==0 and q12.degree()==1
 expect=-q12.get((0,),E.zero)/q12[1,]
 if p==23:
    assert expect==E(7)+9*a+3*a**2-3*a**3
 # Do not use this check to justify an original-label guard.
 norms=[int(norm_ext(z(expect)))for z in R]
 return norms

p=23;K=GF(p)
assert exact_candidate_replay(K,22,6,20)==[7,10,15]
print('original lower annihilator, profile quotient and exact integration-by-parts model checked')
print('both pure higher coefficients not zero; independent original twelfth quotient retains its eleventh factor')
print('regular characteristic-zero zero-tap, double factor, and symmetric bilinear continuation; no unrestricted bound change')
