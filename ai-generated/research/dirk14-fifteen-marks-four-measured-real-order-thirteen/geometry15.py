from terminal import *
s=sc
cl=[divmod(B6*X**j-qm*t,pm)[0]for j,t in enumerate(ins)]
def weight(t):return kap*qm(t)**3/nz(pm(t)*prod((t-y for y in roughcl if 0 not in t-y),start=O))
def gen(mid=(4,1,3,0,2)):
 def R(t):return t,weight(t),pm(t)/qm(t)
 def U(t):return t,om(t),Z
 # With stage ordering first 5 given as in the prior prefix, 9-11 fixed,
 # the middle ordering permutes four fresh marked sites and the extra measured one.
 cc=[U(Z),(u*s,Z,oldmark[1]*s**4),R(first[0]),R(first[1]),R(sc),U(sc),R(first[3]),R(first[4]),R(r9),R(r10),R(r11)]
 frows=[R(t)for t in fresh]+[U(mu)]
 cc += [frows[i]for i in mid] + [R(r17),R(r18),R(r19),U(O)]
 c,b,f=map(list,zip(*cc));h=[Z,s**3*h2]+[Z]*18;E=[];W=[]
 for p0,q0,y,jp in zip(ins,cl,outs,intp):
  h0=-(p0(c[1])+f[1]*q0(c[1]))/h[1];ev=[p0(x)+q0(x)*z+h0*hh for x,z,hh in zip(c,f,h)]
  wv=[Z]*9+[jp(x)-cv(x)*jp(s) if 0 in z else B6(x)*y(x)/qm(x)**2 for x,z in zip(c[9:],f[9:])]
  E.append(ev);W.append(wv)
 return c,b,f,h,BB,E,W,mid
