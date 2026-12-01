from pathlib import Path
from runpy import run_path
home=Path(__file__).resolve().parent
for f in ("first_five","late_rough","canonical","literal"):
    run_path(str(home/(f+".py")))
