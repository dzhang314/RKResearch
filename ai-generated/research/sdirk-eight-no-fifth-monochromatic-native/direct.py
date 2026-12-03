"""Independently check the archived local rules and the actual scheduled cut
for each chamber input. Reconstruct the homogeneous moments from rooted
factorials, not the integer covariance matrices used to emit Lean sources.
"""
import argparse,ast,json,re
from itertools import product
from pathlib import Path
from math import prod
from collections import Counter
from runpy import run_path
from flint import fmpq_poly as Q

def verify(s,repo):
    parent=repo/'ai-generated/research'
    prev=parent/'sdirk-eight-ten-stage-depth-seven-finite-real-diagonals'
    previous=parent/'sdirk-eight-depth-seven-two-distinct-interior-doubletons'
    raw=run_path(str(prev/'direct.py'))['raw']
    d9=Q(json.loads((prev/'candidates.json').read_text())['factors']['d9'])
    assert d9.degree()==9
    l=Q(raw('AAAAAAA'))
    def moment(marks):
        out=Q([])
        for bits in product((0,1),repeat=len(marks)):
            w=list('AAAAAAA');c=Q([1])
            for (slot,n,d),bit in zip(marks,bits):
                assert w[slot]=='A'
                w[slot]='I' if bit else 'C';c*=(-n if bit else d)
            out+=c*Q(raw(''.join(w)))
        return out
    def read(n):return (s/(n+'.lean')).read_text()
    t=read('SDIRK8NinthLocalEntries')
    entries={}
    for entry,leaf,kind,rs,left,right in re.findall(r'def (e\d+p\d+) : Entry := ⟨(?:padded )?s(\d+)\.(\w+),([0-9,]+),(\[[\d,]+\]),(\[[\d,]+\])⟩',t):
        ll,rr=ast.literal_eval(left),ast.literal_eval(right); axes=list(map(int,rs.split(',')));sites=list(map(int,leaf))
        assert axes==ll+rr+([0] if len(ll+rr)==2 else [])
        assert list(map(lambda z:sites[ord(z)-97],kind))==ll+rr
        assert ''.join(map(str,ll))+'p'+''.join(map(str,rr))==entry[1:]
        entries[entry]=(ll,rr,axes)
    tab={n:(Q(ast.literal_eval(a)),int(b))for n,a,b in re.findall(r'def (v\w+) : ClockValue := ⟨(\[[\d,\-]*\]),([1-9]\d*)⟩',t)}
    assert len(entries)==29 and len(tab)==32 and tab['vZero']==(Q([]),1)
    rule={};kinds=Counter();unitset=set();maxdeg=[0,0];tests=0
    axis=r'⟨(true|false),(v\w+)⟩'; poly=r'(\[[\d,\-]*\])'
    form=r'def r(\d+) : Rule := ⟨(e\d+p\d+)\.t,'+','.join([axis]*3+[poly,poly,r'([0-9]+)'])+'⟩'
    for page in range(15):
        found=re.findall(form,read(f'SDIRK8NinthClockRules{page:02d}'))
        assert len(found)==8
        for row in found:
            i,entry=row[:2];ll,rr,axes=entries[entry];a=[(x=='true',tab[v]) for x,v in zip(row[2:8:2],row[3:8:2])]
            pivot,inv=map(lambda p:Q(ast.literal_eval(p)),row[8:10]);unit=int(row[10])
            assert unit and (pivot*inv-unit)%d9==0
            maxdeg=[max(x,y.degree())for x,y in zip(maxdeg,[pivot,inv])];unitset.add(tuple(inv));kinds[sum(x for x,_ in a)]+=1
            rule[int(i)]=entry
            # Insert real homogeneous vertices (X:Z) of each free axis.
            for bits in product((0,1),repeat=sum(fr for fr,_ in a)):
                it=iter(bits);pairs=[];mass=1;rhs=pivot
                for fr,(p,q) in a:
                    if fr:
                        bit=next(it);n,d=(Q([1]),0) if bit else (Q([]),1);mass*=q;rhs*=q if bit else -p
                    else:n,d=p,q
                    pairs.append((n,d))
                A=[(n,*v)for n,v in zip(ll,pairs)];B=[(n-1,*v)for n,v in zip(rr,pairs[len(ll):])]
                assert not (set(t[0]for t in A)&set(t[0]for t in B))
                actual=l*moment(A+B)-moment(A)*moment(B)
                assert (mass*actual-rhs)%d9==0,(i,bits);tests+=1
    assert sorted(rule)==list(range(120)) and kinds=={0:44,1:67,2:9} and tests==214
    print('independent physical entries',len(entries),'clock representatives',len(tab)-1,'local rules',len(rule),
          'bilinear splits',kinds[2],'forced linear',kinds[1],'nonzero endings',kinds[0])
    print('original rooted-factorial homogeneous checks',tests,'pivot-unit checks',len(rule),'maximum degrees',*maxdeg,
          'distinct polynomial inverses',len(unitset))
    needs={};seen=set()
    for j in range(22):
        txt=read(f'SDIRK8NinthChamber{j:02d}')
        hmem=set(re.findall(r'\(h(e\d+p\d+) : genuine g clock \1\)',txt))
        refs=[int(x)for x in re.findall(r'have step := r(\d+)\.sound checkedr\1',txt)]
        uses={rule[i] for i in refs};assert uses==hmem
        needs[j]=uses;seen.update(refs)
    assert seen==set(rule)
    usedLayouts=set();guards=0
    for missing in range(1,7):
        chunks=re.split(r'\ntheorem layout\d\d : Rejected K ',read('SDIRK8NinthPhysicalLayouts'+str(missing)))[1:]
        assert len(chunks)==5
        for t in chunks:
            match=re.match(r'(\d) (\d) := by\n.*?apply chamber(\d+)',t,re.S)
            m,e,j=map(int,match.groups());assert m==missing and e!=m and (m,e)not in usedLayouts
            usedLayouts.add((m,e));signed=re.findall(r'exact bridge(e\d+p\d+) g clock \(paid \1 (\d) \(by decide\)\)',t)
            assert len(signed)==len(needs[j]) and {nm for nm,k in signed}==needs[j]
            for en,k in signed:
                k=int(k);ll,rr,_=entries[en]
                assert k not in (m,e) and m not in ll+rr and 0<max(ll)<k<min(rr)<7
            guards+=len(signed)
    print('covered ordered original layouts',len(usedLayouts),'distinct branch trees',len(needs),'literal eligible physical source cuts',guards)
    direct=run_path(str(previous/'direct.py'));cases=json.loads((previous/'rank-traces.json').read_text())
    count=[direct['checkcase'](k,e)for k,e in cases.items() if len(k.split(':')[1])==5]
    assert len(count)==36 and sum(x[1]for x in count)==0
    print('separate affine-coordinate proof-tree replay',len(count),'five-mark variants',sum(x[0]for x in count),'actual calls; no remaining clock tuple')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[3]);p.add_argument('--sources',type=Path,default=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative')
    a=p.parse_args();verify(a.sources,a.repo)
