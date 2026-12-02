from literal_inputs import *
def origin():
 v,s,p,Z,ps,groups=start();p01,p02,p03,p12,p13,p23=ps
 for i,j in ((6,0),(3,3),(5,1),(4,2)):
  g=groups[j]
  if len(g)==2:
   h,e=(Z(t)for t in g);L=p01*h*h-p02*h+p12;M=p01*e-p03*h+p13;live=[p01]
  else:
   a,c,e,_=(Z(t)for t in g);Y=p13+e*p01
   L=Y**2-a*Y*p03+c*p03**2;M=p01*Y**2-p02*Y*p03+p12*p03**2;live=[p01,p03]
  deg=check(v,s,p,i,L,[M],live)
  print('original complete duplicate section',i,'degree',deg,'equals prefix group',j,'via norm and crossed entries; nonzero slopes, denominator, discriminant, and point-reconstruction units at both places')
def finite(printed=True):
 a=[]
 for p,q in ((65537,3669),(786433,744278)):
  for i,d,g in paired(p,q,(6,3,5,4),True):
   norms=[]
   for de,fr in g:
    assert len(fr)==2 and all(z[1]==1 for z in fr);good=[z for z in fr if z[2]=='rank5'and z[3]==6]
    dup=[z for z in fr if z[2:9]==('E4',7,'W',2,'10/target',9,10)]
    assert len(good)==len(dup)==1 and dup[0][9]=='minor_norm';norms.extend([good[0][7],dup[0][10]])
   if printed:print('degree',d,'factor',i,'place',p,q,'all residue orbit degrees',[x for x,z in g],'regular fifth and duplicate augmented minor norm pairs',list(zip(norms[::2],norms[1::2])))
   a.append((p,norms))
 return a
if __name__=='__main__':origin();finite()
