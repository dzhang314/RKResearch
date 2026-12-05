from contextlib import redirect_stdout
import sys
from io import StringIO
from at10method import actualbridge
with redirect_stdout(StringIO()): d=actualbridge(False,sys.argv[1]if len(sys.argv)>1 else "B")
print('stage\tc\tb\tA (through diagonal)')
for j,(c,b,row)in enumerate(zip(d['c'],d['b'],d['a'])):
    print(j+1,c.str(21),b.str(21),*[v.str(21)for v in row[:j+1]],sep='\t')
