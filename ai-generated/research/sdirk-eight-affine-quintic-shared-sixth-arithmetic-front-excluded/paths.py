from pathlib import Path
import sys
home=Path(__file__).resolve().parent
st=home.parent/'sdirk-eight-affine-quintic-shared-sixth-star-front-excluded'
sys.path.insert(0,str(st))
from ingress import src
