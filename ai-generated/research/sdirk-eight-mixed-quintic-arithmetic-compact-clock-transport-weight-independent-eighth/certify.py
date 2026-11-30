from compact import canonical
from compact_receipts import finish
import os
if __name__=='__main__':canonical();finish(False,os.environ.get('RK8_EMIT')=='1')
