"""Check linked source files and re-enumerate original physical supports, rather than middle masks."""
from pathlib import Path
from itertools import combinations
import re
D=Path(__file__).resolve().parent
refs=re.findall(r'\]\(([^)]+)\)',(D/'README.md').read_text())
for ref in refs:assert (D/ref.split('#',1)[0]).is_file(),ref
rows=[t for t in combinations(range(1,11),5) if not (set(t)&{1,2,3}) and {9,10}<=set(t) and not {4,5}<=set(t)]
assert rows==[(4,6,7,9,10),(4,6,8,9,10),(4,7,8,9,10),(5,6,7,9,10),(5,6,8,9,10),(5,7,8,9,10),(6,7,8,9,10)]
print('all linked dependency files exist:',len(refs))
for row in rows:
 print('physical five-active mask',sum(1<<(i-4) for i in row if 4<=i<=8),row)
