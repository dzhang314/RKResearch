from pathlib import Path
from importlib.machinery import SourceFileLoader
R=Path(__file__).resolve().parent;K=SourceFileLoader('orig',str(R.parent/'sdirk-eight-depth-seven-no-singleton-first/certify.py')).load_module()
if __name__=='__main__':
 c,N,p,d,read=K.run()
 for i,PP in enumerate(p):
  z=PP[-1];assert K.F(K.inv(z)*z)==1
  print('signed endpoint product',i,'nonzero in K; degree',z.degree(),'ascending checksum',K.fld(z))
 assert not read.is_zero()
 print('conditionally paid signed square equals the previous original degree-41 nonzero value; Bd=0 not excluded')
