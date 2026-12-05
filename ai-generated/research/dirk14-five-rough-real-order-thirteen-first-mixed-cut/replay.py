import sys
from at10physical import actualbridge,cuts14
from fivegeneric import real_square
from previous10 import base
if __name__=='__main__':
    for case in ("A","B"):
        result=actualbridge(True,case)
        sys.modules.pop("eightidentity",None)
        real_square(result['hp']['h12'],base/'dirk14-eight-row-five-rough-moving-real-inlet')
        cuts14(result)
