#!/usr/bin/env python3
"""Untrusted F13 cache generator for the stock Lean exhaustive graft certificate."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from generated_lean import write_generated

from pathlib import Path
import argparse,json
parser=argparse.ArgumentParser()
parser.add_argument('--literal',type=Path,required=True);parser.add_argument('--out',type=Path,required=True)
args=parser.parse_args();out=args.out;out.mkdir(parents=True,exist_ok=True)
D=json.loads(args.literal.read_text());A,b=D['A'],D['b'];assert D['modulus']==13
V=[tuple([1]*15)];W=[tuple(sum(row)%13 for row in A)];G=[1];jmap={};cuts=[0,1]
for n in range(2,11):
 tab={}
 for i in range(cuts[-1]):
  for j in range(cuts[n-G[i]-1],cuts[n-G[i]]):
   z=tuple(x*y%13 for x,y in zip(V[i],W[j]))
   if z not in tab:
    tab[z]=len(V);V.append(z);G.append(n)
    if n<10:W.append(tuple(n*sum(t*v for t,v in zip(row,z))%13 for row in A))
   jmap[i,j]=tab[z]
 cuts.append(len(V))
assert all(n*sum(t*v for t,v in zip(b,row))%13==1 for n,row in zip(G,V))
def ar(a):return '#['+','.join(map(str,a))+']'
def arr(z):return '#['+',\n'.join(ar(i)for i in z)+']'
def buck(name,z):
 return f'def {name} : Nat → Array (Array Nat)\n'+'\n'.join(f'  | {j//16} => '+arr(z[j:j+16])for j in range(0,len(z),16))+'\n  | _ => #[]'
data='\n'.join([f'abbrev Count := {len(V)}',f'abbrev ActCount := {len(W)}','def aRows : Array (Array Nat) := '+arr(A),
 'def bRow : Array Nat := '+ar(b),'def grades : Array Nat := '+ar(G),'def cuts : Array Nat := '+ar(cuts),'def joins : Array (Array Nat) := '+arr([[jmap[i,j] for j in range(cuts[10-G[i]])]for i in range(len(W))]),buck('vBucket',V),buck('wBucket',W)])
def mod(name,deps,content):
 p=out/(name+'.lean');write_generated(p, '\n'.join('import '+s for s in deps)+'\nnamespace ERK13Cover\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n'+content+'\nend ERK13Cover\n')
mod('ERK13CoverData',['Init'],data)
# Each kernel-evaluated assertion handles at most a fixed number of scalar decisions.
names=[];all_=[]
def joinparts(certs,prefix,fn,emit):
 count=0
 while len(certs)>1:
  nxt=[]
  for i in range(0,len(certs),2):
   if i+1==len(certs):nxt.append(certs[i]);continue
   (a,m,k),(a1,n,h)=certs[i:i+2];assert a+m==a1
   z=f'{prefix}Glue{count}';count+=1
   ref=(f'@glue ({fn}) {a} {m} {n}' if prefix.endswith('All') else 'glue')
   emit.append(f'theorem {z} : block ({fn}) {a} {m+n} = true := {ref} {k} {h}')
   nxt.append((a,m+n,z))
  certs=nxt
 return certs[0]
def chunked(name,tag,pieces,lump,rows=False):
 modules=[];left=[]
 for j in range(0,len(pieces),lump):
  piv=pieces[j:j+lump];stem='ERK13Cover'+tag+str(j);lines=[]
  for i,n in piv:
   k=f'{tag}R{i}'
   if rows:
    tlen=cuts[10-G[i]];subs=[]
    for q in range(0,tlen,12):
     r=min(12,tlen-q);zn=f'{k}A{q}'
     lines.append(f'theorem {zn} : block (joinPoint {i}) {q} {r} = true := by decide +kernel');subs.append((q,r,zn))
    _,_,imp=joinparts(subs,k,'joinPoint '+str(i),lines)
    lines.append(f'theorem {k} : joinOK {i}=true := {imp}')
    stem1=k+'One'
    lines.append(f'theorem {stem1} : block joinOK {i} 1=true := addOne {k}')
    left.append((i,1,stem1))
   else:
    lines.append(f'theorem {k} : block {name} {i} {n}=true := by decide +kernel')
    left.append((i,n,k))
  mod(stem,['ERK13CoverCore'],'\n'.join(lines));modules.append(stem)
 names.extend(modules)
 lines=[];_,_,root=joinparts(left,tag+'All',name,lines)
 result=tag+'Done';bound='Count' if tag in ('Pay','Grade')else 'ActCount'
 lines.append(f'theorem {result} : block {name} 0 {bound}=true := {root}')
 end='ERK13Cover'+tag+'Done';mod(end,modules,'\n'.join(lines));names.append(end);all_.append(end)
for fn,tag,lim,k,nm in [('gradeOK','Grade',len(V),16,8),('actOK','Act',len(W),4,8),('payOK','Pay',len(V),12,8),('joinOK','Join',len(W),1,7)]:
 chunked(fn,tag,[(i,min(k,lim-i))for i in range(0,lim,k)],nm,tag=='Join')
mod('ERK13CoverExact',all_,'''theorem receipts : Receipts := ⟨GradeDone,JoinDone,ActDone,PayDone⟩
theorem exact_all : (∀ t : Term, size t≤10 → weighted t=1) ∧
    size (bush 10)=11 ∧ weighted (bush 10)≠1 := by
  exact ⟨order_through_ten receipts,eleven_bush_size,by rw [eleven_bush_value]; decide⟩
#print axioms exact_all''')
write_generated((out/'modules.txt'), '\n'.join(['ERK13CoverData','ERK13CoverCore']+names+['ERK13CoverExact'])+'\n')
print('classes by grade',[b-a for a,b in zip(cuts,cuts[1:])],'total',len(V),'actions',len(W),'joins',len(jmap),'modules',len(names)+3)

