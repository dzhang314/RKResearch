from iso import canonical
from iso_receipt import finish
import os
if __name__=='__main__':canonical();finish(False,os.environ.get('RK8_EMIT')=='1')
