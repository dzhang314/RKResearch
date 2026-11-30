from gates import physical,run
from receipt import finish
import os
if __name__=='__main__':run(physical());finish(False,os.environ.get('RK8_EMIT')=='1')
