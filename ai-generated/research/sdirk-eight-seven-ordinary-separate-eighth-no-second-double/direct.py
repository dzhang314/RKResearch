from clock import *
import importlib.util
sp=importlib.util.spec_from_file_location('marked_independent_control',Path(__file__).resolve().parent.parent/'sdirk-eight-seven-ordinary-separate-eighth-no-fourth-double/direct.py');D=importlib.util.module_from_spec(sp);sp.loader.exec_module(D)
if __name__=='__main__':D.run(INDEX,DEGSPEG)
