from cells import *
from receipts import finish
from parents import physical
import os
if __name__=='__main__':
 rows=physical();planes=lambda p,v,u,g:[fv(a,p,v,u,g) for a in rows];cells(planes,zrows);smallcells(planes);finish(os.environ.get('RK8_EMIT')=='1')
