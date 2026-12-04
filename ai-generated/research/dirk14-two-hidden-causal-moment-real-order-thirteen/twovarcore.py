from anchors import *
def qdata(y,F4=None,only=False,t4=None):
 o=1+y*0;z=o*0;r=o/3;s=2*o/3;x=o/2;t4=13*o/125 if t4 is None else t4;hh=[r**3/6,s**3/6];dh=[r,s];fh=[k*k0/2 for k,k0 in zip(dh,hh)];ch=[r*hh[0],s*hh[1]]
 I1=lambda p,t:pp(pri(p),t)
 def weights(nodes,t):
  return [I1(hull(nodes[:j]+nodes[j+1:]),t)/pp(hull(nodes[:j]+nodes[j+1:]),v)for j,v in enumerate(nodes)]
 cn=[z,r,s,o];wn=weights(cn,o);cn2=cn+[x];w2=weights(cn2,x);f1=dot(wn[1:3],hh);fx=dot(w2[1:3],hh);k=(dot(wn,[a**3 for a in cn])-o/4)/f1
 vals=[[],[],[]]
 for cc,tt,f,ww,fs in [(cn,o,f1,wn,[z,*fh,f1]),(cn2,x,fx,w2,[z,*fh,f1,fx])]:
  for u,v0 in zip(vals,[dot(ww[1:3],ch)/f,(dot(ww,[q**4 for q in cc])-tt**5/5)/f,dot(ww,fs)/f]):u.append(v0)
 GH,B,L=[inter([o,x],v0)for v0 in vals]
 def inputs(nodes,marks,t,F,j,U=None,W=None):
  ns=[z]+nodes+[t];fm=[z]+marks+[F];cstar=[z,r,s]+nodes+[t];am=[F*(s-pp(GH,t))/((s-r)*hh[0]),F*(pp(GH,t)-r)/((s-r)*hh[1])]
  def A(v,vh):
   p=inter(ns,v);u=I1(p,t)+dot(am,[t0-pp(p,h0)for t0,h0 in zip(vh,dh)])
   if len(p)>3:u=u+k*F*p[3]
   if len(p)>4:u=u+pp(B,t)*F*p[4]
   if len(p)>5:u=u+(pp(U,t)*F-U[3]*W)*p[5]
   return u
  basis=[]
  if j:
   for i in range(len(ns)):
    basis.append(A([o if i==jj else z for jj in range(len(ns))],[z,z]))
   row=[basis[0]]+am+basis[1:]
  else:row=None
  E=A([p**4 for p in ns],[p**4 for p in dh])-t**5/5-pp(B,t)*F;M=A(fm,fh)-pp(L,t)*F
  Q=A([p**5 for p in ns],[p**5 for p in dh])-t**6/6
  V=A([a*b for a,b in zip(ns,fm)],[a*b for a,b in zip(dh,fh)])
  return E,M,Q,V,row
 ts=[o,x];fs=[f1,fx]
 ea=inputs(ts,fs,y,z,False)[0];eb=inputs(ts,fs,y,o,False)[0];fy=-ea/(eb-ea);qr=inputs(ts,fs,y,fy,True);ts+=[y];fs+=[fy]
 def probe(F):return inputs(ts,fs,t4,F,False)[1]
 a0=probe(z);a1=probe(o);am=probe(-o);ca=(a1+am)/2-a0;cb=(a1-am)/2
 if only:return a0,cb,ca
 qr4=inputs(ts,fs,t4,F4,True);ts+=[t4];fs+=[F4];rs=[wn,w2,qr[4],qr4[4]];U=[];V=[]
 for i in range(4):
  cn=[z,r,s]+ts[:i+1];fv=[z,*fh]+fs[:i+1];U.append((dot(rs[i],[x**5 for x in cn])-ts[i]**6/6)/fs[i]);V.append(dot(rs[i],[t*f for t,f in zip(cn,fv)])/fs[i])
 U,V=inter(ts,U),inter(ts,V);N=hull(ts);H=hull([z]+ts);mf=inter([z]+ts,[z]+fs);mt=inter([z]+ts,[z]+[t*f for t,f in zip(ts,fs)])
 return locals()
