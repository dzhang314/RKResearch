"""Emit all 553 exact field receipts, bounded independent pages, and the all-receipt theorem."""
from pathlib import Path
from hashlib import sha256
from math import ceil
import sys,json,gzip
if hasattr(sys,"set_int_max_str_digits"):sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
src=here.parents[1]/'lean/RKCert/ReviewedNative'
pre='SDIRK9Graded'
def head(im):
    return 'module\n\n'+''.join('public import RKCert.ReviewedNative.'+i+'\n' for i in im)+'\n@[expose] public section\n\nnamespace RKResearch.Certified.SDIRK9Graded\nopen CubicTowerProductGate IndexedBilinearReceipts\n\n'
end='\nend RKResearch.Certified.SDIRK9Graded\n'
def array(xs):return '['+','.join(map(str,xs))+']'
def triple(xs):return '⟨'+','.join(map(str,xs))+'⟩'
def atom(row):return triple([hex(row[0]),*(array(hex(x) for x in p) for p in row[1:])])
def select(lo,hi,fn):
    if lo+1==hi:return fn(lo)
    mid=(lo+hi)//2
    return f'(if i<{mid} then '+select(lo,mid,fn)+' else '+select(mid,hi,fn)+')'
def book(tag,sz,fn,typ,fallback):
    groups=(sz+15)//16;t=''
    for g in range(groups):
        t+=f'def {tag}Group{g} (i : Nat) : {typ} := '+select(16*g,min(sz,16*g+16),fn)+'\n'
    def tree(lo,hi):
        if lo+1==hi:return f'{tag}Group{lo} i'
        m=(lo+hi)//2
        return f'(if i<{16*m} then '+tree(lo,m)+' else '+tree(m,hi)+')'
    t+=f'\ndef {tag} (i : Nat) : {typ} := if i<{sz} then '+tree(0,groups)+f' else {fallback}\n'
    return t
def generate(full,comp):
    out={}
    fp=gzip.decompress(Path(full).read_bytes());cp=gzip.decompress(Path(comp).read_bytes());raw=json.loads(fp);c=json.loads(cp)
    assert c['fullSHA256']==sha256(fp).hexdigest() and len(c['rows'])==553
    ids=c['originalAtom'];atoms=raw['atoms'];stem='SDIRK9DualFitPilot'
    def an(i):return f'{stem}.a{ids[i]}' if ids[i]<188 else f'b{i}'
    groups=[[]];sz=0
    for i,orig in enumerate(ids):
        if orig<188:continue
        line=f'def b{i} : Atom := '+atom(atoms[orig])+'\n'
        if sz+len(line)>650000:groups.append([]);sz=0
        groups[-1].append(line);sz+=len(line)
    for g,ls in enumerate(groups):out[pre+f'Atoms{g:02}']=head(['IndexedBilinearReceipts'])+''.join(ls)+end
    im=[stem+f'Atoms{i:02}' for i in range(8)]+[pre+f'Atoms{i:02}' for i in range(len(groups))]+['IndexedBilinearReceipts']
    prim=pre+'PrimitiveWindows'
    out[prim]=head(im)+book('basis',len(ids),an,'Atom','⟨1,[],[],[]⟩')+"""
structure Receipt where
  n : Nat
  bits0 : Nat
  bits1 : Nat
  bits2 : Nat
  terms : List Monomial

def Receipt.window (g : Receipt) : SDIRK9DualFitPilot.Window :=
  ⟨g.n,g.bits0,g.bits1,g.bits2,g.terms.map (realize basis)⟩

def Receipt.good (g : Receipt) : Bool := g.window.ok

theorem Receipt.vanishes {K : Type*} [Field K] [CharZero K] (g : Receipt) (q z : K)
    (hq : IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=0) (hz : z^3-6*z^2+3*z+4=0)
    (h : g.good=true) : IndexedBilinearReceipts.read (fun i => (basis i).value q z) g.terms=0 :=
  (read_realize basis q z g.terms).symm.trans (g.window.vanishes q z hq hz h)
"""+end
    terms=pre+'CanonicalTerms';rows=c['rows'];windows=c['windows']
    decl=''.join(f'def s{i} : List Monomial := '+array(triple(m) for m in xs)+'\n'for i,xs in enumerate(rows))
    def walk(lo,hi,fn,factor=1):
        if lo+1==hi:return fn(lo)
        mid=(lo+hi)//2
        return f'(if i<{mid*factor} then '+walk(lo,mid,fn,factor)+' else '+walk(mid,hi,fn,factor)+')'
    groups=(len(rows)+23)//24
    body=''.join(f'def scalarGroup{g} ({"_i" if g*24+1==len(rows) else "i"} : Nat) : List Monomial := '+walk(g*24,min(g*24+24,len(rows)),lambda k:'s'+str(k))+'\n' for g in range(groups))
    tail='def canonical (i : Nat) : List Monomial := if i<553 then '+walk(0,groups,lambda g:'scalarGroup'+str(g)+' i',24)+' else []\n'
    candidates=[head(['IndexedBilinearReceipts'])+decl+gap1+body+gap2+tail+end for gap1 in ('','\n') for gap2 in ('','\n')]
    matches=[x for x in candidates if sha256(x.encode()).hexdigest()=='3c47cc705ddf31d785ef87e000738ce0509e03bc75ccdc91ed36911bf9043f0c']
    assert len(matches)==1
    out[terms]=matches[0]
    pages=[list(range(44))];cp=[];cost=0
    for i,(N,bits,num) in enumerate(windows[44:],44):
        score=ceil(num*(1+max(bits)/20000))
        if cp and (cost+score>650 or len(cp)>=14):pages.append(cp);cp=[];cost=0
        cp.append(i);cost+=score
    if cp:pages.append(cp)
    def page(i):return pre+f'Arithmetic{i:02}'
    opts='set_option maxRecDepth 30000\nset_option maxHeartbeats 0\n\n'
    for k,seq in enumerate(pages):
        s=head([prim,terms])+opts
        for i in seq:
            N,bits,_=windows[i];s+=f'def w{i} : Receipt := '+triple([hex(N),*bits,'s'+str(i)])+'\n'
        s+='\n'
        for i in seq:
            N,bits,_=windows[i]
            ws=array(triple([v,an(j),an(l)])for v,j,l in rows[i])
            gate=triple([hex(N),*bits,ws])
            s+=f'theorem hit{i} : w{i}.good=true := by\n  change ({gate} : SDIRK9DualFitPilot.Window).ok=true\n  decide +kernel\n\n'
        nm=f'slice{k:02}';s+=f'def {nm} : List Receipt := '+array('w'+str(i)for i in seq)+'\n'
        s+=f'theorem paid{k:02} : {nm}.all Receipt.good=true := by\n  simp only [{nm},List.all_cons,List.all_nil,Bool.true_and,'+','.join('hit'+str(i)for i in seq)+']\n'
        out[page(k)]=s+end
    np=len(pages);s=head([page(i)for i in range(np)])+opts
    s+='def receipts : List Receipt := '+' ++ '.join(f'slice{i:02}' for i in range(np))+'\n'
    s+='theorem all_good : receipts.all Receipt.good=true := by\n  simp only [receipts,List.all_append,Bool.true_and,'+','.join(f'paid{i:02}'for i in range(np))+']\n\n'
    s+="""
theorem canonical_indexed : ∀ i : Fin 553,
    (receipts[i.val]?.map Receipt.terms).getD []=canonical i.val := by decide +kernel

theorem every_canonical_vanish {K : Type*} [Field K] [CharZero K] (q z : K)
    (hq : IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=0) (hz : z^3-6*z^2+3*z+4=0)
    (i : Nat) : IndexedBilinearReceipts.read (fun k => (basis k).value q z) (canonical i)=0 := by
  by_cases hi : i<553
  · rw [← canonical_indexed ⟨i,hi⟩]
    cases h : receipts[i]? with
    | none => rfl
    | some g => exact g.vanishes q z hq hz (List.all_eq_true.mp all_good g (List.mem_of_getElem? h))
  · simp [canonical,hi,IndexedBilinearReceipts.read]
"""
    out[pre+'AllArithmetic']=s+end
    return out, pages
if __name__=='__main__':
    act,full,comp=sys.argv[1:];assert act in ('--emit','--check')
    out,pages=generate(full,comp)
    for n,s in out.items():
        f=src/(n+'.lean');b=s.encode()
        if act=='--emit':f.write_bytes(b)
        else:assert f.read_bytes()==b,n
        print(sha256(b).hexdigest(),n,len(b))
    print('bounded pages',len(pages),'field equations',sum(map(len,pages)))
