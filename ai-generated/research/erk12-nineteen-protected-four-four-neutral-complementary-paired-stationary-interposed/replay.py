"""The fixed adjacent engine with the separately derived intervening P payment."""

from pathlib import Path
from runpy import run_path


def interposed(t, v, T, divide):
    rho0 = divide(-t*v*v*T(t), 32*T(v))
    factor = divide(v, 5*v-4*t)
    target_c_slope = -divide(v*(v-t)*T(t), (5*v-4*t)*T(v))
    return rho0, factor, target_c_slope


if __name__ == "__main__":
    engine = (
        Path(__file__).resolve().parents[1] /
        "erk12-nineteen-protected-four-four-neutral-complementary-paired-stationary-adjacent" /
        "replay.py"
    )
    replay = run_path(str(engine))["replay"]
    for prime, expected in ((1373, (410, 145)), (2029, (1326, 1732))):
        replay(prime, expected, interposed, "interposed")
