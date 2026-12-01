"""Exact v-section, signed, carry-free integer products of the original factorization (not modular hashes)."""
from pathlib import Path
from flint import fmpz_poly as Z
import json,sys
D=Path(__file__).resolve().parent;data=json.loads((D/'controls.json').read_text());Y=Z([0,1])
def cs(a):
 d={(i,j):t for i,j,t in a};return [Z([d.get((i,j),0)for i in range(max(i for i,j in d)+1)])for j in range(max(j for i,j in d)+1)]
A=cs(data['D9']);C=cs(data['D42']);R=cs(data['norm']);S=[sum((a*b for i,a in enumerate(A)for j,b in enumerate(A)if i+j==k),Z([]))for k in range(7)]
def split(z,sign):return Z([max(0,sign*int(w))for w in z])
def l1(a):return sum(abs(int(x))for z in a for x in z)
# Absolute l1 bounds every single coefficient even before combining cancellations.
bits=max(l1(A)**2+l1(S),896*l1(S)*l1(C)+l1(R)).bit_length()+1;B=2**bits
def pack(z):return '0x'+format(sum(int(s)<<(bits*i)for i,s in enumerate(z)),'x')
name='SDIRK8DepthEightOnlyLongD42';s='module\n\npublic import Init\n\n@[expose] public section\nnamespace RKCert.Portable.'+name+'\n\n'
for n,z in [('a',A),('s',S),('c',C),('r',R)]:
 for i,w in enumerate(z):
  for key,e in [('p',1),('n',-1)]:s+='def '+n+str(i)+key+' : Nat := '+pack(split(w,e))+'\n'
s+='\n';cond=[];shift=896*B**8
for ls,lt,lr,x,y,z,scale,scalepow in [('a','a','s',A,A,S,1,1),('s','c','r',S,C,R,shift,896*Y**8)]:
 for j,zz in enumerate(z):
  pairs=[(i,j-i)for i in range(len(x))if 0<=j-i<len(y)];assert zz==scalepow*sum((x[i]*y[t]for i,t in pairs),Z([]))
  sides=[]
  for k,signs in [('n',[('p','p'),('n','n')]),('p',[('p','n'),('n','p')])]:
   mt=' + '.join(ls+str(i)+a+' * '+lt+str(t)+b for i,t in pairs for a,b in signs);sides.append(('0x'+format(scale,'x')+' * ('+mt+')'if scale!=1 else '('+mt+')')+' + '+lr+str(j)+k)
  key='section'+str(len(cond));cond.append(key);s+='def '+key+' : Bool := '+sides[0]+' == '+sides[1]+'\n'
s+='\ntheorem fullOriginalFactorizationArithmetic : ('+' &&\n    '.join(cond)+') = true := by decide\n\nend RKCert.Portable.'+name+'\n\n#print axioms RKCert.Portable.'+name+'.fullOriginalFactorizationArithmetic\n'
f=D.parents[1]/'lean/RKCert/ReviewedNative'/(name+'.lean')
if '--emit'in sys.argv:f.write_text(s)
else:assert f.read_text()==s
print('exact integer signed convolution for all 7 square sections and 25 original resultant sections; safe bit radix',bits)
