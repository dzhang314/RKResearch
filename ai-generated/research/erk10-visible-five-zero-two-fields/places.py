import itertools,json
from pathlib import Path

factors=json.loads(Path(__file__).with_name("projection-factors.json").read_text())
Cco=[
[-5,90,-658,2466,-4956,5040,-2016],
[30,-582,4634,-18774,40320,-43344,18144],
[-54,1098,-9198,39060,-87528,97776,-42336],
[30,-630,5460,-23940,55272,-63504,28224],
]
def ev(a,x,P):return sum(q*pow(x,k,P) for k,q in enumerate(a))%P
def inv(x,P):return pow(int(x)%P,-1,P)
def mul(a,b,P):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
      for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%P
    return c
def poly(xs,P):
    out=[1]
    for x in xs: out=mul(out,[-x,1],P)
    return out
def mass(f,P):return sum(a*inv(i+1,P) for i,a in enumerate(f))%P
def dot(a,b,P):return sum(x*y for x,y in zip(a,b))%P
def det(A,P):
    A=[list(map(lambda x:x%P,r)) for r in A]; d=1
    for i in range(len(A)):
      j=next((j for j in range(i,len(A)) if A[j][i]),None)
      if j is None:return 0
      if j!=i:d=-d;A[i],A[j]=A[j],A[i]
      a=A[i][i]; d=d*a%P; iv=inv(a,P)
      for j in range(i+1,len(A)):
        t=A[j][i]*iv%P
        if t: A[j]=[(x-t*y)%P for x,y in zip(A[j],A[i])]
    return d%P

def solve(A,b,P):
    A=[[x%P for x in r]+[y%P] for r,y in zip(A,b)]
    n=len(A[0])-1; j=0; piv=[]
    for i in range(n):
      k=next((k for k in range(j,len(A)) if A[k][i]),None)
      if k is None:continue
      A[j],A[k]=A[k],A[j]
      iv=inv(A[j][i],P); A[j]=[(x*iv)%P for x in A[j]]
      for k in range(len(A)):
        if k==j:continue
        t=A[k][i]
        if t: A[k]=[(x-t*y)%P for x,y in zip(A[k],A[j])]
      piv.append(i); j+=1
    if len(piv)<n:return "rank",None
    if any(r[-1] and not any(r[:-1]) for r in A):return "no",None
    return "yes",[A[i][-1] for i in range(n)]

# Columns and models of the first six genuinely paid tests; later
# six-basis pair columns are read only after the sixth actual state.
def read(s):
    y,l,r,k=s
    return [y*l,y*y*l,y**3*l,r,y**4*l,y*r]
def row_for_y_L_K(Y,L,K,cal,P):
    A,D=cal
    coefficient=[1,2*inv(3,P),-(Y-2)*inv(2,P),Y-1,-ev(A[:3],Y,P),-ev(D[:3],Y,P)]
    rhs=[inv(2,P)*Y**2*L,inv(3,P)*Y**3*L,inv(4,P)*Y**4*L,0,inv(5,P)*Y**5*L+A[3]*K,D[3]*K]
    return coefficient,rhs

def proposed_next(nodes,Y,L,K,cal,P):
    A=list(map(list,zip(*(read(s) for s in nodes))))
    a,b=row_for_y_L_K(Y,L,K,cal,P)
    if L==0:
      stat,u=solve(A,[(x-y)%P for x,y in zip(b,a)],P)
      return stat,u,(Y,L,1,K)
    stat,u=solve([r+[x]for r,x in zip(A,a)],b,P)
    return stat,u[:-1] if u else None,(Y,L,u[-1] if u else 0,K)

def polyvals(xs,ys,P):
    return solve([[pow(x,j,P)for j in range(len(xs))]for x in xs],ys,P)[1]

def polydiv(a,b,P):
    a=[x%P for x in a]; b=[x%P for x in b]
    while len(a)>1 and a[-1]==0:a.pop()
    q=[0]*max(1,(len(a)-len(b)+1))
    iv=inv(b[-1],P)
    for j in range(len(a)-len(b),-1,-1):
      q[j]=d=a[j+len(b)-1]*iv%P
      for i,x in enumerate(b):a[j+i]=(a[j+i]-d*x)%P
    while len(a)>1 and a[-1]==0:a.pop()
    while len(q)>1 and q[-1]==0:q.pop()
    return q,a
def gcd(a,b,P):
    while any(b):
      _,r=polydiv(a,b,P); a,b=b,r
    if not any(a):return [0]
    a=[x*inv(a[-1],P)%P for x in a]
    return a

def check7(nodes,taps,remaining,mask_already,cal,P):
    A,D=cal
    def B_s(st):
       Y,L,R,K=st
       return [Y**5*L,Y**2*R,K]
    N=[read(st)+B_s(st) for st in nodes]
    base=[[R*Y**j for j in range(4)]+[K,Y*K] for Y,L,R,K in nodes]
    new=[]
    for w in range(3):
      vals=[dot(taps[i],[row[6+w] for row in N],P)-
            (inv(6,P)*Y**6*L if w==0 else 0) for i,(Y,L,R,K) in enumerate(nodes)]
      stat,fit=solve(base,vals,P)
      if stat!="yes":return False,("rankV5",)
      new.append(fit)
    def ext(Y,L,K):
      a,b=row_for_y_L_K(Y,L,K,cal,P)
      for w,fit in enumerate(new):
         a.append(-ev(fit[:4],Y,P))
         b.append((inv(6,P)*Y**6*L if w==0 else 0)+ev(fit[4:],Y,P)*K)
      return a,b
    rows=list(map(list,zip(*N)))
    out=[]
    for Y,K in remaining.items():
        a,b=ext(Y,1,K)
        aug=[r+[x,z]for r,x,z in zip(rows,a,b)]
        w=next((det([aug[i]for i in I],P)for I in itertools.combinations(range(9),8)
                if det([aug[i]for i in I],P)),0)
        if not w:return False,("ordinary7",Y)
        out.append(w)
    vals=[]
    for I in itertools.combinations(range(9),7):
        minors=[]
        for Y in range(4):
            a,b=ext(Y,0,0)
            minors.append(det([rows[i]+[a[i]]for i in I],P))
        cf=polyvals(range(4),minors,P)
        nx,rr=polydiv(cf,poly(mask_already,P),P)
        if any(rr):return False,("lostFactor7",mask_already,cf)
        vals.append(nx)
    degree=3-len(mask_already)
    if not any(len(v)==degree+1 and v[-1] for v in vals):return False,("drop7",degree,vals)
    g=[0]
    for v in vals:
        g=gcd(g,v,P)
    if g!=[1]:return False,("mask7",g)
    return True,("OK",out)

def verify_after_five(nodes,taps,remaining,mask_already,cal,P):
    tests=[]
    for Y,K in remaining.items():
        stat,u,nxt=proposed_next(nodes,Y,1,K,cal,P)
        if stat!="yes":return False,("ordinary6coeffrank",Y)
        if nxt[2]==0: pass # actual dormant ordinary still permitted
        ok,z=check7(nodes+[nxt],taps+[u],{x:k for x,k in remaining.items() if x!=Y},
                    mask_already,cal,P)
        if not ok:return False,("ordinary6",Y,z)
        tests.append(("ordinary6",Y,z))
    rows=list(map(list,zip(*(read(s)for s in nodes))))
    def det6(Y):
        a,_=row_for_y_L_K(Y,0,0,cal,P)
        return det([r+[x]for r,x in zip(rows,a)],P)
    v=polyvals(range(3),[det6(Y)for Y in range(3)],P)
    aa,rr=polydiv(v,poly(mask_already,P),P)
    if any(rr):return False,("lost6factor",v)
    if len(aa)!=3-len(mask_already) or aa[-1]==0:return False,("drop6",v)
    extra=[x for x in range(P)if not ev(aa,x,P)]
    if any(y in mask_already for y in extra):return False,("badCoinc6",aa)
    for Y in extra:
        stat,u,nxt=proposed_next(nodes,Y,0,0,cal,P)
        if stat!="yes":return False,("mask6coeff",Y,stat)
        ok,z=check7(nodes+[nxt],taps+[u],remaining,mask_already+[Y],cal,P)
        if not ok:return False,("mask6",Y,z)
        tests.append(("mask6",Y,z))
    if len(aa)==2 and len(extra)!=1:return False,("shift6",aa)
    return True,tests

def verify_at(P,p,deg):
    if not p or not (2*p-1)%P:return False,'guard'
    C=[ev(a,p,P)for a in Cco]
    if not C[-1]:return False,"den"
    rr=[x for x in range(P)if not ev(C,x,P)]
    if len(rr)!=3:return False,"split"
    z_nodes=[0,1,p,2*p%P]+rr
    if len(set(z_nodes))!=7:return False,"repeat"
    nonterminal=z_nodes[1:]
    bary={}
    for x in nonterminal:
       Z=mass(poly([y for y in z_nodes if y!=x],P),P)
       if not Z:return False,"mass"
       bary[x]=x*inv(Z,P)%P
    K={x*inv(p,P)%P:v*inv(bary[2*p%P],P)%P for x,v in bary.items()}
    final_origin=inv(p,P)
    R=[x*inv(p,P)%P for x in rr]
    options_done=[]
    for c in R:
      ns=[(1,1,inv(2,P),K[1]),(2,1,-2,1),(2,0,1,0),(c,1,c*c*(2-c)*inv(2,P)%P,K[c])]
      tp=[[],[4],[-4*inv(3,P),inv(6,P)],[c*c*(c-1)*inv(3,P),c*c*(c-1)*inv(12,P),(1-c)*ns[-1][2]]]
      cal0=[[r*y**j for j in range(3)]+[k]for y,l,r,k in ns]
      if det(cal0,P)==0:return False,("fit4",c)
      A=solve(cal0,[dot(tp[i],[read(s)[4]for s in ns],P)-y**5*l*inv(5,P)for i,(y,l,r,k)in enumerate(ns)],P)[1]
      D=solve(cal0,[dot(tp[i],[read(s)[5]for s in ns],P)for i in range(4)],P)[1]
      cal=(A,D)
      options=[]
      # Mask sixth signal has necessary c branch. Once a fifth mask is
      # used, an actual next slot cannot be physical origin while several
      # active ghost slots remain elsewhere.
      if deg=='21m' and (16*K[c]-c**3*(3*c*c-15*c+20))%P==0:
        options.append((c,0,0))
      for e in R:
        if e==c or deg=='21m':continue
        a,b=row_for_y_L_K(e,1,K[e],cal,P)
        aug=[[z for z in row]+[u,v]for row,u,v in zip(zip(*(read(s)for s in ns)),a,b)]
        if det(aug,P)==0:
          options.append((e,1,K[e]))
      for e,l,k in options:
        st,t,nx=proposed_next(ns,e,l,k,cal,P)
        if st!="yes":return False,("fit5",c,e,l,st)
        remaining={y:K[y]for y in R if y!=c and (l==0 or y!=e)}
        ok,res=verify_after_five(ns+[nx],tp+[t],remaining,[2]+([c]if l==0 else []),cal,P)
        if not ok:return False,("after5",c,e,l,res)
        options_done.append((c,e,l,nx[2],res))
    return True,(rr,options_done)


if __name__=="__main__":
    cases=[('21m',43,12,[13,25,37],[(21,21,0,1,[('ordinary6',19,('OK',[24])),('ordinary6',20,('OK',[4]))])]),
           ('21o',59,8,[10,17,21],[(16,39,1,34,[('ordinary6',10,('OK',[])),('mask6',18,('OK',[27]))]),
                                  (39,16,1,37,[('ordinary6',10,('OK',[])),('mask6',18,('OK',[32]))])])]
    for d,P,p,rr,res in cases:
        a=factors[d]
        assert a[-1]%P and ev(a,p,P)==0 and ev([j*a[j]for j in range(1,len(a))],p,P)
        ok,z=verify_at(P,p,d)
        assert ok and z==(rr,res),z
        print('exact field place',d,P,p,rr,res)
