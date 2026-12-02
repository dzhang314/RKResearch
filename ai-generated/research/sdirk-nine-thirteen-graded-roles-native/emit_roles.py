"""Emit actual scalar/coordinate operand labels, sharing factors and physical payment certificates.
The primitive arithmetic values remain in the separate integer-polynomial comparison.
Checking the auditor does not invoke Lean.
"""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from collections import defaultdict,Counter
import json,gzip,sys
sys.set_int_max_str_digits(0)
HERE=Path(__file__).resolve().parent
SRC=HERE.parents[1]/'lean/RKCert/ReviewedNative'
PFX='SDIRK9Graded'
G=40320
L=[0,1,1,2,3]+[0]*6;H=[0]*5+[9,6,4,2,1]+[0]*4
def shape(k,j,default=0):return k[j] if 0<=j<len(k) else default
def jnum(i,j,a,b):return sum(L[t]*shape(L,i+j-t)for t in range(i))+a*L[j]+b
def dnum(n,k,a,t,left):return 1+sum(2*L[x]*H[n+x]for x in range(k))+2*(a*H[n+k]+t)+int(left)
def lean(v):
    if isinstance(v,list):return '#['+','.join(lean(x)for x in v)+']'
    return str(v)
def block(name,typ,val):return 'def '+name+' : '+typ+' := '+lean(val)+'\n'
def head(*imports):
    return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n'for i in imports)+'\n@[expose] public section\n\nnamespace RKResearch.Certified.SDIRK9Graded\nopen IndexedBilinearReceipts\n\n'
END='\nend RKResearch.Certified.SDIRK9Graded\n'
def triple(v):return '⟨'+','.join(map(str,v))+'⟩'
def expand(d,base=[]):
    return [d.get(k,base)for k in range(max(d,default=-1)+1)]
def cube(D,base=[]):
    return expand({int(n):v for n,v in D.items()},base)
def deep(d):
    dd={}
    for (i,j),v in d.items():dd.setdefault(i,{})[j]=v
    return expand({i:expand(v,[])for i,v in dd.items()},[])
def run(full,c):
    raw=json.loads(gzip.decompress(Path(full).read_bytes()));r=raw['roles'];cmp=json.loads(gzip.decompress(Path(c).read_bytes()))
    assert cmp['fullSHA256']==sha256(gzip.decompress(Path(full).read_bytes())).hexdigest()
    z=r['zero'];u=r['one'];D={};ns={}
    A=r['A'];w=r['w']; P={i:(a,b)for i,a,b in r['pairs']};J=r['low_coordinates'];Q=r['primitive'];K=r['high_coordinates'];low=r['low'];high=r['high']
    M={}
    for typ,n,a,tr in r['muls']:
        d={(i,j):v for i,j,v in tr};M[typ=='act',n,a]=d
    raw_acts={(n,a):v for n,a,v in r['acts']};raw_adj={(n,a):v for n,a,v in r['adj']}
    s=head(PFX+'RoleProgram')
    s+='def nread (xs : Array Nat) (d i : Nat) : Nat := (xs[i]?).getD d\n'
    s+='def mread (xs : Array (Array Nat)) (d i j : Nat) : Nat := nread ((xs[i]?).getD #[]) d j\n'
    s+='def tread (xs : Array (Array (Array Nat))) (d i j k : Nat) : Nat := mread ((xs[i]?).getD #[]) d j k\n\n'
    arr='Array Nat';mat='Array (Array Nat)';ten='Array (Array (Array Nat))'
    tables={'stageData':(mat,A),'outputData':(arr,w),'prodData':(arr,expand({h:v[0]for h,v in P.items()},z)),'sumData':(arr,expand({h:v[1]for h,v in P.items()},z))}
    for tag,roles in [('lowData',low),('highData',high),('lfitData',J),('hfitData',K),('midData',Q)]:tables[tag]=(ten,cube(roles))
    tables['actData']=(ten,deep(raw_acts));tables['adjData']=(ten,deep(raw_adj))
    for v,stem in [(False,'lo'),(True,'act')]:
        for kind,(rr,cc) in [('Mixed',(0,1)),('Added',(1,1))]:
            d={(n,a):expand({h:entries[h+rr,h+cc]for h in P},z)for (flag,n,a),entries in M.items()if flag==v}
            tables[stem+kind]=(ten,deep(d))
    for name,val in tables.items():s+=block(name,*val)
    s+='\ndef actualSymbols : Symbols where\n'
    fields=dict(nullIdx=z,unitIdx=u,gamma=r['gamma'])
    for name,expr in [('A','mread stageData'),('w','nread outputData'),('prod','nread prodData'),('sum','nread sumData'),('low','tread lowData'),('high','tread highData'),('lowCoord','tread lfitData'),('highCoord','tread hfitData'),('boundaryVec','tread midData'),('acted','tread actData'),('adj','tread adjData')]:
        fields[name]=expr+' '+str(z)
    for name,tag in [('mixed','Mixed'),('added','Added')]:
        fields[name]=f'fun v => tread (if v then act{tag} else lo{tag}) {z}'
    for name,rhs in fields.items():s+=f'  {name} := {rhs}\n'
    D[PFX+'ActualSymbols']=s+END
    shares=cmp['share']
    s=head('IndexedRationalReceipt')+block('shareTable','Array Ratio',[triple(t)for t in shares])+f'\ndef actualShares (i : Nat) : Ratio := (shareTable[i]?).getD ⟨172,1,1⟩\n'
    D[PFX+'ActualShares']=s+END
    rawcases=dict(raw['raw']); cases={r[0]:r[1:]for r in cmp['cases']}
    def parse(nm):
        ps=nm.split('_')
        if ps[0]=='forward':
            n,a,h=map(int,ps[1:]);return (0,n,a*13+h)
        if ps[0]in('amul','mul'):
            aFlag=int(ps[0]=='amul');n,a=map(int,ps[1:3]);h=int(ps[4]);return ((3 if ps[3]=='sum' else 1)+aFlag,n,14*a+h)
        if ps[:2]==['small','output']:
            n,a=map(int,ps[2:]);return (5,n,a)
        if ps[:2]in (['small','join'],['boundary','vec']) or ps[0]=='boundary':
            g=6 if ps[0]=='small' else 7 if ps[1]=='vec' else 8
            n,i,a,b,h=map(int,ps[1 if g==8 else 2:]);o=jnum(i,n-i,a,b)
            return(g,n,(H[n]if g==8 else 14)*o+h)
        if ps[:2]==['dual','source']:
            n,zero,h=map(int,ps[2:]);assert zero==0
            return 9,n,h
        if ps[0]=='adj':
            n,j,h=map(int,ps[1:]);return 10,n,j*13+h
        if ps[:2]==['dual','join']:
            n,j,h=map(int,ps[2:]);return 11,n,j*14+h
        raise ValueError(nm)
    def normalized(xs):
        v=Counter()
        for c,i,j in xs:
            a,x,y=shares[i];b,t,d=shares[j]
            if a==172 or b==172:continue
            assert G%y==G%d==0
            v[tuple(sorted((a,b)))]+=c*x*t*(G//y)*(G//d)
        return {k:x for k,x in v.items() if x}
    for name,(N,c,ix)in cases.items():
        key=parse(name);assert key not in ns
        target=cmp['rows'][ix]if ix>=0 else [];value=(G**2//N)*c
        assert normalized(rawcases[name])=={(i,j):value*a for a,i,j in target},name
        ns[key]=(ix if ix>=0 else 553,value)
    assert len(ns)==2399
    def mul(v,n,a,i,h):return M[v,n,a].get((i,h),z)
    def check(key,xs):
        assert key not in seen;seen.add(key)
        ix,sc=ns[key];y=cmp['rows'][ix]if ix<553 else []
        assert normalized(xs)=={(i,j):sc*c for c,i,j in y},key
    dot=lambda n,c,x,y:[(c,x(h),y(h))for h in range(n)]
    def f(v):return v.__getitem__
    cv=lambda X,h:(lambda k:X[k][h])
    seen=set()
    for n in range(1,5):
        for a,X in enumerate(low[str(n)]):
            T=raw_acts[n,a];v=f(X)
            for h in range(13):check((0,n,13*a+h),dot(13,n,f(A[h]),v)+[(-1,T[h],u)])
            for flag,Y in [(False,X),(True,T)]:
                for h,(pp,ss)in P.items():
                    check((1+flag,n,14*a+h),[(-1,pp,Y[h+1]),(-1,mul(flag,n,a,h,h+1),u)])
                    check((3+flag,n,14*a+h),[(1,Y[h],u),(1,ss,Y[h+1]),(-1,mul(flag,n,a,h+1,h+1),u)])
            check((5,n,a),dot(13,n,f(w),v)+[(-1,X[13],u)])
    for i in range(1,5):
     for j in range(1,5):
      n=i+j
      for a,X in enumerate(low[str(i)]):
       for b,_ in enumerate(low[str(j)]):
        t=jnum(i,j,a,b)
        for h in range(14):
            xy=dot(14,1,lambda k:mul(True,j,b,h,k),f(X))
            if n<=4:check((6,n,14*t+h),xy+dot(L[n],-1,f(J[str(n)][t]),cv(low[str(n)],h)))
            else:check((7,n,14*t+h),xy+[(-1,Q[str(n)][t][h],u)])
        if n>4:
            for o,B in enumerate(high[str(n)]):check((8,n,H[n]*t+o),dot(14,1,f(Q[str(n)][t]),f(B)))
    for n in range(5,10):
      for h in range(14):
        check((9,n,h),([(n,w[h],u)]if h<13 else [(-1,u,u)])+dot(H[n],-1,f(K[str(n)][0]),cv(high[str(n)],h)))
      for k in range(1,10-n):
       for a in range(L[k]):
        for t,B in enumerate(high[str(n+k)]):
         for left in [False,True]:
          j=dnum(n,k,a,t,left)
          for h in range(14):
            xy=dot(14,1,f(B),lambda i:mul(not left,k,a,i,h))
            if left and h<13:
                T=raw_adj[n,j]
                check((10,n,13*j+h),xy+[(-1,T[h],u)])
                xy=dot(13,n,f(T),cv(A,h))
            check((11,n,14*j+h),xy+dot(H[n],-1,f(K[str(n)][j]),cv(high[str(n)],h)))
    assert seen==set(ns)
    table={}
    for (i,n,h),v in ns.items():table.setdefault((i,n),{})[h]=triple(v)
    tbl=deep({k:expand(v,'⟨553,0⟩')for k,v in table.items()})
    s=head('IndexedRationalReceipt',PFX+'RoleProgram')+block('payments','Array (Array (Array Payment))',tbl)
    s+='\ndef payment (g : Role) : Payment :=\n  let (i,n,h) := g.key\n  ((((payments[i]?).getD #[])[n]?).getD #[])[h]?.getD ⟨553,0⟩\n'
    D[PFX+'ActualPayment']=s+END
    return D
if __name__=='__main__':
    mode,full,comp=sys.argv[1:];assert mode in ('--emit','--check')
    for name,s in run(full,comp).items():
        z=s.encode();p=SRC/(name+'.lean')
        if mode=='--emit':p.write_bytes(z)
        else:assert p.read_bytes()==z
        print(name,len(z),sha256(z).hexdigest())
    print('2399 distinct genuine coordinate roles recovered from dense matrices; universal scaling denominator 40320 per factor')
