from contextlib import redirect_stdout
from io import StringIO
from fivebridge13 import actualbridge
with redirect_stdout(StringIO()): d=actualbridge(False)
print('stage\tc\tb\tA (through diagonal)')
for j,(c,b,row)in enumerate(zip(d['c'],d['b'],d['a'])):
    print(j+1,c.str(21),b.str(21),*[v.str(21)for v in row[:j+1]],sep='\t')
