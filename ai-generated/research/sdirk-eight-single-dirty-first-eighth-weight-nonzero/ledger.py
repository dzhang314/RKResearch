"""Dependency links and the final finite partition; not a stand-in for any signed parent."""
from pathlib import Path
import re,itertools
D=Path(__file__).resolve().parent
def run():
 links=re.findall(r'\]\(([^)]+)\)',(D/'README.md').read_text())
 for link in links:
  f=link.split('#',1)[0];assert (D/f).is_file(),link
 E,M,R={2,3,4,5},{6,7},{9,10};S=E|M|R;pairs=set(itertools.combinations(sorted(S),2));six=set(itertools.combinations(sorted(E|R),2));k=lambda x,y:tuple(sorted((x,y)))
 case=[{(6,7)},{k(x,y) for x in M for y in R},*[{k(x,y) for x in M} for y in (5,4,2,3)]]
 assert len(pairs)==28 and len(six)==15 and [len(z) for z in case]==[1,4,2,2,2,2] and set.union(*case)==pairs-six and sum(map(len,case))==len(pairs-six)
 print('all linked source targets exist:',len(links));print('28 ordinary pairs; 15 among six named distinct sites; disjoint final 13 = 1+4+2+2+2+2')
if __name__=='__main__':run()
