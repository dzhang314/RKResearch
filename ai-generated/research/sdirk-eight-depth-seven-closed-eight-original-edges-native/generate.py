"""Use the pinned shared native donor arithmetic in its second original phase."""
import argparse,sys
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--repo',type=Path,required=True)
p.add_argument('--emit',type=Path,required=True)
p.add_argument('--compare',type=Path)
a=p.parse_args();base=a.repo/'ai-generated/research/sdirk-eight-depth-seven-undetected-d7-original-products-native'
sys.path.insert(0,str(base))
from generate import main
sys.argv[1:]=['--repo',str(a.repo),'--emit',str(a.emit),'--degree','28']
if a.compare:sys.argv.extend(['--compare',str(a.compare)])
main()
