from run import *
import os
if __name__=='__main__':
 AA,BB,H,rem,_=support(physical());ff=filter_planes(AA,BB,H,rem);residual(AA,BB,ff,False);finish(False,os.environ.get('RK8_EMIT')=='1')
