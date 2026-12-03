"""Use the pinned shared native donor arithmetic in its second original phase."""
import argparse,sys
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--sources',type=Path)
a=p.parse_args();base=a.repo/'ai-generated/research/sdirk-eight-depth-seven-undetected-d7-original-products-native'
sys.path.insert(0,str(base))
from direct import replay
replay(a.repo,a.sources or a.repo/'ai-generated/lean/RKCert/ReviewedNative',28)
