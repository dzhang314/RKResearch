from algebra import *
from flint import fmpq_poly
u=w
def Qj(k):return Q(1,k)
@lru_cache(None)
def building(complete=True):
 L=lambda z:can(1+z*(-20+z*(90+z*(-140+70*z))));A=2+2*v;B=3+4*v;m=(1+6*v)/2;a=(A-1)/2;b=(B-1-m)/2;Qm=div(can((B-x)*L(g*A)*b+(x-A)*L(g*B)*a),can(a*b*(B-A)));qh=lambda z:can(g*co(Qm,0,0)+co(Qm,0,1)*z);H4=div(-(s**3/3-s*s-(A+B)*(s*s/2-s)+A*B*(s-1)),-4*one/3+2*(A+B)-2*A*B);D4=div(L(g*s)-can(sub(Qm,0,s)*H4),can((s-A)*(s-B)))
 xx=1-g;c=xx-g*u;d=xx-2*g*u;k=1+2*u-u*u;H=-2+u+4*u*u-u**3;J=2+3*u-12*u*u+4*u**3;U=div(H*L(d)*qh(c)*qh(xx)+2*J*L(c)*qh(d)*qh(xx)-k*J*L(xx)*qh(d)*qh(c),u*u);uc=mono_content([U]);assert uc.total_degree()==0;U=div(U,uc)
 rn=div(k*(x-c)*L(xx)*qh(c)+(xx-x)*L(c)*qh(xx),u);rd=can(k*g*qh(xx)*qh(c));a0=2*u*u*(u-1);a1=-2*u*(u-2)*(2*u-1);a2=(u-2)*(u-1)**2;zz=1-x;cw=(3*H-a2*(1+k))*(zz-g)-k*g*(Q(3,2)*a1+2*a2);bv=3*a0*(zz-g)*g*g+a1*(Q(3,2)*zz**2*g-3*zz*g*g)+a2*(zz**3-3*zz*zz*g)
 ms=div(cw*g*g*L(x)*rd-k*bv*qh(x)*rn,(x-xx)*(x-c));M=div(ms-sub(ms,0,d),x-d);M=div(M,k);mask=[co(M,0,i) for i in range(3)]
 Lx=L(x);W=sum((a0*Q(1,j-i)*x**i for j,a0 in enumerate((1,-20,90,-140,70)) for i in range(j)),zero);G7=can((x-g*A)*(x-g*B)*(x-xx)*(x-c)*(x-d)*(x-g*s)*(x-g*y));Z=can(G7*W)%Lx;rhs=can(rn*qh(x)**2)%Lx;cols=[]
 for i in range(4):cols.append([co(Z,0,j) for j in range(4)]);Z=can(x*Z)%Lx
 rr=[co(rhs,0,i) for i in range(4)];cs=[det(cols[:i]+[rr]+cols[i+1:]) for i in range(4)];fc=can(L(g*A)*L(g*B)*L(xx)*L(c));cs=[div(z,fc) for z in cs];B0,B1,B2=mask;Z0,Z1,Z2,Z3=cs;R2=can(can(Z2*B0-Z0*B2)**2-can(Z2*B1-Z1*B2)*can(Z1*B0-Z0*B1)) if complete else zero
 print('original complete final arithmetic U,Cramer,end',U.degrees(),Z3.degrees(),R2.degrees(),'U vertical content',uc.degrees(),flush=True)
 P=C.from_dict({(0,j,k,0,i,t):Q(n,d) for i,j,k,t,n,d in json.loads((Path(__file__).resolve().parent.parent/'sdirk-eight-clean-front-universal-fifth-clock/polynomials.json').read_text())['Arith']})
 p1=qres(P,Z3,4);p2=qres(P,R2,4) if complete else zero;print('original final arithmetic fifth projections',p1.degrees(),p2.degrees(),flush=True)
 A0=qres(D4,p1,2);B0=qres(D4,p2,2) if complete else zero;print('original final arithmetic fourth projections',A0.degrees(),B0.degrees(),flush=True)
 return U,A0,B0,qh,xx,c,d,J,H,k,fc,L,A,B,rn,rd
def pair(f):
 dd=f.to_dict();return tuple(fmpq_poly([dd.get((0,j,0,0,0,i),0) for j in range(f.degrees()[1]+1)]) for i in (0,1))
def ress(f,h,nm):
 # Sylvester multihomogeneity puts the total formal v degree <= m+n (the coefficients are linear).
 ud=f.degrees()[3]+h.degrees()[3];cu0,cu1=co(f,5,0),co(f,5,1);ch0,ch1=co(h,5,0),co(h,5,1);acc0=acc1=fmpq_poly([]);rows=[];bc0,bc1=Q(1),Q(0)
 for j in range(ud+1):
  ff=cu0+j*cu1;hh=ch0+j*ch1;assert (ff.degrees()[3],hh.degrees()[3])==(f.degrees()[3],h.degrees()[3]);r=ff.resultant(hh,3);rr=pair(r)[0]
  for i,old in enumerate(rows):rr,rows[i]=rr-old,rr
  rows.append(rr);acc0+=rr*bc0;acc1+=rr*bc1;bc0,bc1=(bc1/2-j*bc0)/(j+1),(bc0-j*bc1)/(j+1)
  print('original coefficient interpolation',nm,j+1,ud+1,'degree',r.degrees()[1],flush=True)
 return acc0,acc1
