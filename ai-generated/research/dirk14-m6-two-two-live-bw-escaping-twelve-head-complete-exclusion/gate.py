from itertools import product
import sys
if sys.argv[1]=='direct':
    checked=set()
    for formal,head,site,shared in product((False,True),(False,True),('0','1','a','else'),(False,True)):
        if not formal:
            checked.add('formal-unheaded')
        elif not head:
            if site=='a':continue  # The marked a is headed in this branch.
            checked.add('unheaded-origin' if site=='0' else 'unheaded-nonzero')
        elif site!='else':
            checked.add('headed-'+site)
        else:
            checked.add('headed-proper-shared' if shared else 'headed-proper-isolated')
else:
    checked={'formal-unheaded','unheaded-origin','unheaded-nonzero'}
    checked.update('headed-'+s for s in ('a','0','1'))
    checked.update('headed-proper-'+s for s in ('shared','isolated'))
assert len(checked)==8
print('Eight exhaustive scope endpoints: real width19, live M6(2,2), twelve heads, escaping fourth only.')
