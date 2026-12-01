"""Portable low-degree residue-field equality with no carry between coefficients."""
from flint import fmpz_poly as Z,nmod_poly as F
def emit(D,N,title,rows,write):
 base=1<<46;pack=lambda q:'0x'+format(sum(int(y)*base**i for i,y in enumerate(q)),'x')
 s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+N+'\n\n';names=[]
 for i,(p,h,a,b,c)in enumerate(rows):
  h,a,b,c=[F(q,p)for q in (h,a,b,c)];q,rr=divmod(a*b-c,h);assert rr.is_zero();z=lambda t:Z(list(map(int,t)));u=z(a)*z(b)+z(-c)+z(-q)*z(h);assert all(int(y)%p==0 and 0<=int(y)<base for y in u)
  nm='unit'+str(i);names.append(nm);s+='def '+nm+' : Bool :=\n  (('+pack(a)+' * '+pack(b)+' + '+pack(-c)+' + '+pack(-q)+' * '+pack(h)+' : Nat) == '+str(p)+' * '+pack(u//p)+')\n\n'
 s+='theorem '+title+' : ('+' &&\n    '.join(names)+') = true := by decide\n\nend RKCert.Portable.'+N+'\n\n#print axioms RKCert.Portable.'+N+'.'+title+'\n';p=D.parents[1]/'lean/RKCert/ReviewedNative'/(N+'.lean')
 if write:p.write_text(s)
 else:assert p.read_text()==s
 print('complete residue-field products:',len(rows))
