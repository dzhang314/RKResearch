from antecedents import *
def origin():
 v,s,p,_,ls,_=start()
 for i in (7,8):
  d=check(v,s,p,i,ls[0]);print('original degree',d,'factor divides complete Norm(z01) numerator; original slope and discriminant units at both full places')
def finite(printed=True):
 arr=[]
 for p,q in ((65537,3669),(786433,744278)):
  for i,d,f in paired(p,q,(7,8)):
   rs=[]
   for n,fr in f:
    assert len(fr)==2;bad=[z for z in fr if z[2]=='z01=0'];good=[z for z in fr if z[2]=='rank5'and z[3]==6 and z[7]]
    assert len(bad)==len(good)==1 and all(z[1]==1 for z in fr);rs.append(good[0][7])
   if printed:print('complete forbidden and finite fourth sections',p,q,'degree',d,'residue orbit degrees',[n for n,fr in f],'finite rank-six unit norms',rs)
   arr.append((p,rs))
 return arr
if __name__=='__main__':origin();finite()
