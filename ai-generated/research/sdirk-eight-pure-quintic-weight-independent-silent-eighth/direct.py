"""Third-place original nodal fit and direct fifth predecessor comparison on every finite height, for both literal signs."""
from q5_fifth import check
if __name__=="__main__":
 for fr in ("star","arithmetic"):
  for v in (79,-79):check(fr,1783,v,191)
