from actualone import actual
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()): d=actual()
print('stage\tc\tb\tA (through diagonal)')
for i,(c,b,row) in enumerate(zip(d['c'],d['b'],d['a'])):
    print(i+1,c.str(21),b.str(21),*[v.str(21) for v in row[:i+1]],sep='\t')
