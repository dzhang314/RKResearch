from pathlib import Path
import json,numpy as np
from scipy.stats import spearmanr
r=json.loads(Path(__file__).with_name("results.json").read_text())["results"]
regular={"Euler","Heun","Midpoint","RK4","RK4 3/8","ERK5 u=0.3"}
for s in ("decay","rotation","nonlinear"):
 for dtype in ("float32","float64"):
  for group,records in (("all",r),("regular",[v for v in r if v["method"] in regular])):
   x=[v["diskScore"] for v in records];y=[v["systems"][s][dtype]["peak"] for v in records]
   print(s,dtype,group,f"{spearmanr(x,y).statistic:.3f}")
