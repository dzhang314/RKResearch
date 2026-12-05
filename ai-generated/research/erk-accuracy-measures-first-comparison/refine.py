import holdout as h
from holdout import *
base=Path(__file__).resolve().parent
metrics={m:dict(order=order(m),**scores(tab,order(m)),**enhanced(tab,order(m))) for m,tab in methods.items()}
(base/'refined-scores.json').write_text(json.dumps(metrics,indent=2))
