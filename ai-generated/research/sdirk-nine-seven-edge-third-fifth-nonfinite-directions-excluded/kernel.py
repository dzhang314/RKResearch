from antecedents import material
from pathlib import Path
import importlib.util
f=Path(__file__).with_name('certify.py');sp=importlib.util.spec_from_file_location('s9nonfinite',f);c=importlib.util.module_from_spec(sp);sp.loader.exec_module(c)
if __name__=='__main__':material('SDIRK9ThirdFifthNonfinite','finiteMate',c.finite(False))
