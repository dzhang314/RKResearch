#!/usr/bin/env python3
"""Print the complete rooted catalogue through size seven in numeric child form."""
from early5 import all_trees,size,fact
T=[t for k in range(1,8) for t in all_trees(k)]; ix={t:i for i,t in enumerate(T)}
print('def catalogue : List (Nat × Nat × List Nat) := [')
for i,t in enumerate(T):print('  ('+str(size(t))+','+str(fact(t))+','+str([ix[u] for u in t])+('),' if i+1<len(T) else ')]'))
