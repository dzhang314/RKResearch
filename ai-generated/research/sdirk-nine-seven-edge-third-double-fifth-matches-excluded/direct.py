"""Independent Vandermonde/strict N prefix, fitted linear clock system and complete splitting-field test."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import importlib.util,json
from flint import fq_default_ctx as FC,fq_default_poly_ctx as PC
pre=Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-third-free-fourth-match-cover'
sp=importlib.util.spec_from_file_location('prior_literal',pre/'direct.py');m0=importlib.util.module_from_spec(sp);sp.loader.exec_module(m0)
def prefix(m,z,r,s):
 o=m.old(z);u,v,t,z,c=o;R4=[m.zero]+m.card(4,o);R5=[m.zero]+m.card(5,o[:3])+[m.zero,m.zero];Fc=m.mm[7][0]/R4[-1];hs=o+[r,s];H=[m.zero]+hs;A=[[x**j for x in hs]+[m.zero,m.zero]for j in range(6)]+[[m.zero]*4+[Fc*c**j,m.zero,m.zero,r**j,s**j]for j in range(3)]
 if len(set(map(str,hs)))!=7:raise ValueError('trial intersected earlier clock')
 w=m0.elim(A,m.mm[3][:6]+[m.mu(3,[m.zero]*j+m.L[3])for j in range(3)]);w3=w[:7];W3=[m.zero]+w3
 if w3[5]==0 or w3[6]==0:raise ValueError('trial lost a true carrier')
 N=[[m.zero]*8 for k in range(8)];N[1][0],N[2][0]=u,v;Y=lambda h:(h*h-2*h-1)/2
 for a in(3,4,5):
  h=H[a];ct=Fc/Y(t)if a==5 else m.zero
  N[a][:3]=m0.elim([[m.one]*3,[m.zero,u,v],[m.zero,u*u,v*v]],[h-ct,Y(h)-ct*t,(ct*Y(t)+h*Y(h))/2-ct*t*t]);N[a][3]=ct
 for k in range(6):
  h=H[k];d=R4[k]-sum(W3[a]*N[a][k]for a in range(6));e=((m.I+3*h)*R4[k]-R5[k])/4-sum(H[a]*W3[a]*N[a][k]for a in range(6))
  N[6][k]=(s*d-e)/((s-r)*w3[5]);N[7][k]=(e-r*d)/((s-r)*w3[6])
 assert list(map(sum,N))==H
 ff=[m.one]*8
 for j in range(4):
  ff=[m0.dot(row,ff)for row in N]
  if j==2:f3=ff[1:]
 f4=ff[1:];assert w3[5]*f3[5]==w[7] and w3[6]*f3[6]==w[8]
 cols=[[h**j for h in hs]for j in range(4)]+[f3,[h*v for h,v in zip(hs,f3)],f4];mod=[[m.zero]*j+[m.one]for j in range(4)]+[m.L[3],[m.zero]+m.L[3],m.L[4]];coef=m0.elim(list(zip(*cols)),[-h**4 for h in hs]);profile=[m.zero]*4+[m.one]
 for a,f in zip(coef,mod):
  for k,v in enumerate(f):profile[k]+=a*v
 D,Y=[m.mu(2,[m.zero]*j+profile)for j in(1,2)];assert m.mu(2,profile)==0
 return hs,w3,f3,cols,mod,D,Y
def reads(m,head,tau):
 hs,w,f3,cols,mods,D,Y=head;S=[tau,-Y,D];W=m0.elim(cols,[m.mu(2,m0.mul(S,f))for f in mods]);rows=[]
 for o,v,F,w2 in zip(hs,w,f3,W):
  l=m.I-o;lp=m0.ev(m.L[2],l);sw=m0.ev(S,o);g=F-m0.ev(m.L[3],o);a=(2*l-(l-4)*lp)*w2+3*lp*sw*v;rows.append([a,l*a,4*l*w2*g,((l-4)*w2-3*sw*v)*g])
 return W,rows
def run():
 data=json.loads(Path(__file__).resolve().with_name('double-fifth.json').read_text())
 for ps,d in sorted(data.items(),key=lambda v:int(v[0])):
  p=int(ps);q=d['q'];count=0;dig=sha256()
  for chart in d['charts']:
   i,j=chart['ci'];tot=0
   for part in chart['parts']:
    md=part['f'];n=len(md)-1;F=FC(p,2*n,fq_type='FQ_NMOD');poly=PC(F);m=m0.Model(F,p,q);emb=poly([F(k)for k in md]).roots();assert len(emb)==n
    for z,e in emb:
     o=m.old(z);tau=m0.ev(part['tau'],z);sig=m0.ev(part['s'],z);prod=m0.ev(part['t'],z);rs=poly([prod,-sig,m.one]).roots();assert len(rs)==2;r,s=[x for x,_ in rs]
     # Determine the unknown monic fourth E independently by linear interpolation
     # of its actual seven-feature W reads on generic literal fourth-clock pairs.
     ctrl=[]
     for a,b in combinations(range(1,13),2):
      if j==5 and i<5:
       trial=prefix(m,z,r,s);fixed=trial[6]/trial[5]-o[i];x,y=fixed,F(b)
      else:x,y=F(a),F(b)
      if x==y or x in o or y in o:continue
      try:hd=prefix(m,z,x,y);wt,rr=reads(m,hd,tau)
      except (AssertionError,ValueError,ZeroDivisionError):continue
      if j<5:
       row=[m.one,x+y,x*y]
       if len(ctrl)<3 and m0.elim([v[0]for v in ctrl]+[row])!=len(ctrl)+1:continue
       v=[wt[k]*(o[k]-x)*(o[k]-y)for k in (i,j)]
      elif i<5:
       row=[m.one,y]
       if len(ctrl)<2 and m0.elim([v[0]for v in ctrl]+[row])!=len(ctrl)+1:continue
       v=[wt[i]*(o[i]-x)*(o[i]-y)]
      else:break
      ctrl.append((row,v))
      if len(ctrl)==(4 if j<5 else 3):break
     if j<5:
      assert len(ctrl)==4
      cc=[m0.elim([v[0]for v in ctrl[:3]],[v[1][k]for v in ctrl[:3]])for k in range(2)]
      assert all(m0.dot(ctrl[-1][0],row)==v for row,v in zip(cc,ctrl[-1][1]));s0,t0=m0.elim([row[1:]for row in cc],[-row[0]for row in cc]);assert (s0,t0)==(sig,prod)
     elif i<5:
      assert len(ctrl)==3
      co=m0.elim([v[0]for v in ctrl[:2]],[v[1][0]for v in ctrl[:2]]);assert m0.dot(ctrl[-1][0],co)==ctrl[-1][1][0];v=-co[0]/co[1];assert v+fixed==sig and v*fixed==prod
     hd=prefix(m,z,r,s);W,rows=reads(m,hd,tau);hd2=prefix(m,z,s,r);W2,rows2=reads(m,hd2,tau)
     if j<5:assert W[i]==W[j]==0 and hd[6]==hd[5]*(o[i]+o[j])
     elif i<5:assert W[i]==0 and (r==fixed and W[5]==0 or s==fixed and W[6]==0)
     else:assert W[5]==W[6]==0 and sig==hd[6]/hd[5] and prod==tau/hd[5]
     ix=part['ix'];lhs=m0.det([rows[k]for k in ix])*m0.det([rows2[k]for k in ix]);assert lhs!=0 and lhs==m0.ev(part['unit'],z);tot+=1;count+=1
    dig.update(str(part['unit']).encode())
   print('literal fifth double-match',p,chart['ci'],'all base embeddings in a quadratic splitting field, both fourth orders',tot)
  print('complete literal rank-veto degree',p,count,'norm elements',dig.hexdigest())
if __name__=='__main__':run()
