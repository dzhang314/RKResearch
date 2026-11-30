# Lower-memory stock Lean replay of the first-law star-gap receipts

Run:

```sh
python3 -B split_stock.py /path/to/lean "$(mktemp -d)"
```

The script splits the 22 certificate declarations from the [canonical first-law packet](../sdirk-eight-coprime-mixed-quartic-star-gap-weight-independent-eighth/README.md) into smaller compilation units to lower peak memory. It checks that all 110 coefficient declarations and 22 theorem declarations reassemble byte-for-byte, compiles with one thread, and checks the same public theorem names from a separate importing module. It does not change the canonical Lean certificate or its arithmetic data.
