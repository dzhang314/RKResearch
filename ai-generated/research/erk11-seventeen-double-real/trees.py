"""Unordered multisets of genuine rooted children, increasing vertex count."""
def catalog(n):
 T=[()];S=[1]
 def parts(k,j=0):
  if k==0:yield ();return
  for i in range(j,len(S)):
   if S[i]>k:break
   for r in parts(k-S[i],i):yield (i,)+r
 for s in range(2,n+1):
  a=list(parts(s-1));T+=a;S+=[s]*len(a)
 return T,S
