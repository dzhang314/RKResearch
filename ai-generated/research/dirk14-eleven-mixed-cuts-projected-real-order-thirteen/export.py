from contextlib import redirect_stdout
from io import StringIO
from method import finish
with redirect_stdout(StringIO()):h=finish(False)
print('stage\tc\tb\tA (through diagonal)')
for j,(t,b,r)in enumerate(zip(h['c'],h['b'],h['a'])):print(j+1,t.str(21),b.str(21),*[v.str(21)for v in r[:j+1]],sep='\t')
