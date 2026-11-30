"""Separate true signed-cardinal shape/mass pencil on the four real cubic heads."""
from shape import *
def Wfun(P):
 n=P.degrees()[4];U=t+1;ls=[co(P,4,j) for j in range(n+1)];return rd(sum((ls[j]*X**i*U**(j-1-i)/(j-i) for j in range(1,n+1) for i in range(j)),zero))
def det(rows):
 if len(rows)==1:return rows[0][0]
 assert len(rows)==len(rows[0])
 return rd(sum(((-1)**j*rows[0][j]*det([row[:j]+row[j+1:] for row in rows[1:]]) for j in range(len(rows))),zero))
@lru_cache(None)
def build():
 (fs,gs,(S,T,qd,P6,D4))=form();gs=dict(gs);U=t+1;d2=gs['d2'];d=gs['d'];H=(6-18*X+9*X*X-X**3)/8;e=X*X-4*X+2;L=X**4-2*U*X**3+Q(9,7)*U**2*X**2-Q(2,7)*U**3*X+U**4/70;l=2*(X-3)*L%e;D=div(L-l*H,e);d1=co(D,4,1);Qh=d2*X*X+d1*X+d2*p;U6=e*Qh*(X-t)*(X-t+u);cols=[Wfun(rd(U6*X**i)) for i in (2,1,0)];Hcols=[rd(H*z) for z in cols]+[-co(T,2,0),-co(T,2,1)]
 Krows=[[] for i in range(4)];qv=[]
 for z in Hcols:
  lr=z%e;b,a,sc=rem2(z,d1,d2);qv.append(([b,a],sc));Krows[0].append(co(lr,4,0));Krows[1].append(co(lr,4,1))
 # coherent scale d2^9 on Qh rows as highest degree H W_(P6 X²)=10
 for ab,sc in qv:
  mul=div(d2**9,sc);Krows[2].append(rd(ab[0]*mul));Krows[3].append(rd(ab[1]*mul))
 guards=[(nm,gs[nm]) for nm in ('U','d2','d','H','Q_t','Q_c','E_t','E_c')]
 for i,row in enumerate(Krows):
  pds=[]
  for nm,g in guards:
   nu=0
   while True:
    qs=[divmod(a,g) for a in row]
    if any(rr for _,rr in qs):break
    assert all(rd(q*g)==z for z,(q,rr) in zip(row,qs));row=[x for x,_ in qs];nu+=1
   if nu:pds.append((nm,nu))
  print('literal mass row pads',i,pds,flush=True);Krows[i]=row
 print('true four-integrated-head coefficient grades (t,p)',[[(z.degrees()[1],z.degrees()[3]) for z in rr] for rr in Krows],flush=True)
 Ms=[rd((-1)**i*det([row[:i]+row[i+1:] for row in Krows])) for i in range(5)];print('raw signed-shape pencils',[(z.degrees(),len(z.to_dict())) for z in Ms],flush=True)
 common=Ms[0]
 for z in Ms[1:]:common=common.gcd(z)
 print('original rational-polynomial shared prefield gcd',common.degrees(),len(common.to_dict()),[(f.degrees(),e) for f,e in common.factor()[1]],flush=True)
 for nm,g in guards:
  jj=0
  while all(divmod(z,g)[1]==0 for z in Ms):
   Ms=[divmod(z,g)[0] for z in Ms];jj+=1
  if jj:print('legal original projective cofactors deflation',nm,jj,flush=True)
 print('after physical guards',[(z.degrees(),len(z.to_dict())) for z in Ms],flush=True);return Ms,Krows,guards,cols,(S,T,P6)
