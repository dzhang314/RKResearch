"""Run the existing exact scalar receipts for the paid nonfixed transfer."""

from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
RECEIPTS = (
    "aligned-five-seven-five-head-four-adjoint-uncoupled-nonfixed-rank-seventeen",
    "literal-noncomplementary-quiet-normalization",
    "literal-noncomplementary-twelfth-complete",
    "literal-noncomplementary-eleventh-complete",
    "quiet-complementary-rough-outflow",
    "quiet-complementary-packed-donors",
    "quiet-complementary-earliest-rough-tap",
    "quiet-complementary-one-late-rough",
    "quiet-complementary-last-raw-first-tap",
    "quiet-complementary-advance-closure",
    "quiet-complementary-two-late-rough",
    "quiet-complementary-two-mid-rough",
    "nonquiet-complementary-compensated-advance",
    "nonquiet-complementary-adjacent-tenth",
    "nonquiet-complementary-eleven-twelve",
    "nonquiet-complementary-eleven-thirteen",
    "nonquiet-complementary-eleven-fourteen",
    "nonquiet-complementary-twelfth-complete",
    "nonquiet-complementary-complete",
)


def main():
    # The optional root lets an isolated patch worktree replay against the
    # corresponding published sibling leaves without changing either tree.
    research = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else HERE.parent
    assert len(sys.argv) <= 2
    for name in RECEIPTS:
        path = research / f"erk12-nineteen-{name}" / "replay.py"
        print(f"=== {name}", flush=True)
        subprocess.run([sys.executable, "-B", str(path)], check=True)
    print(f"All {len(RECEIPTS)} original exact scalar banks passed.")


if __name__ == "__main__":
    main()
