from literal import source,D
from literal_fields import run
from jets import verify
import json
def main():
 J=json.loads((D/'controls.json').read_text());E,S,M,W=source(J['inner'])
 verify(M,W[0])
 for row in J['fields']:run(E,S,M,W,row)
if __name__=='__main__':main()
