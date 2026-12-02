from pathlib import Path
from functools import lru_cache
import sys,json
M=Path(__file__).resolve().parents[1];T=M/'sdirk-nine-seven-edge-third-regular-fifth-transpose';A=M/'sdirk-nine-seven-edge-third-regular-fourth-pencil';sys.path.insert(0,str(T));sys.path.insert(0,str(A))
from codec import load
from quadratic import qclass
from matrix import matrices
from schur import vect
@lru_cache(None)
def poles():return load()[0]['poles']
@lru_cache(None)
def parameter():return json.loads((M/'sdirk-nine-seven-edge-third-regular-one-parameter/parameter.json').read_text())
