from twotable import table
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):h=table()
print('stage\tc\tb\tA (non-upper entries, left to right)')
for i,(x,w,r) in enumerate(zip(h['c'],h['b'],h['a']),1):print(i,x.str(21),w.str(21),*[z.str(21)for z in r[:i]],sep='\t')
