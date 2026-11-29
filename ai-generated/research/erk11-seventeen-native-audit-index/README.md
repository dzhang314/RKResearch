# Exact ERK11 native dependency and replay index

For the actual strict real stage count 17 and ordinary order exactly 11,
the published physical theorem is `ERKPhysical.strict : RKResearch.ERK ERKPhysical.A`
in the physical-bound packet's `Tableau.lean`. The new exact ordinary
result is `ERKPhysical.BetaTables.exactOrdinary17_11` in `ActualExact17.lean`.
The small standalone `AuditExact17.lean` checks their conjunction.

`packets.txt` lists all 29 new research source directories in topological
order against baseline repository commit `18bdd7ef`. `modules.tsv` lists
all 141 required new modules in exact source build order. No additional
working research directory is needed. The only unused frozen Lean leaf
within those packets is the optional preliminary `RootSquareAdapter.lean`
in square-recovery. It is not in the final import closure. Keeping that
packet in its frozen form retains the optional file without compiling it
for this theorem.

`published-archive-entrances.tsv` names the 19 direct module entrances into
the already published source-only generated archives. They need not be
republished or copied as generated loose source. The original published
and reviewed dependencies are unchanged: RKResearch modules, the kernel
root audit, real root, literal physical bound, native endpoint links,
reviewed ordinary endpoint bridge and portable weighted staircase.

## Exact audit command

Use **Lean 4.36.0** and existing Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; this restriction applies to the
real native assembly. The new stock cleared pair algebra additionally
passed 4.34.1, 4.35.0 and 4.37.0-rc1, but the full real construction has not
been tested on these other versions.

Set `LEAN` to the pinned compiler executable, and initially put the
matching Mathlib/package and reviewed RKResearch build paths on
`LEAN_PATH`. From a scratch copy of the repository, the four already
published foundational source builders have the following arguments.
The first regenerates sources in that scratch copy. Use absolute
repository, audit, and build paths.

```bash
research="$REPO/ai-generated/research"
python3 -B "$research/erk11-seventeen-kernel-root-audit/build.py" \
  "$WORK/short" --lean "$LEAN" --jobs 1
python3 -B "$research/erk11-seventeen-native-real-root/build.py" \
  "$WORK/real" "$WORK/short" --lean "$LEAN"
python3 -B "$research/erk11-seventeen-native-physical-bound/build.py" \
  "$WORK/physical" "$WORK/short" "$WORK/real" --lean "$LEAN" --jobs 1
python3 -B "$research/erk11-seventeen-native-endpoint-links/build.py" \
  "$WORK/links" "$WORK/physical" "$WORK/real" "$WORK/short" --lean "$LEAN" --jobs 1
export LEAN_PATH="$WORK/links:$WORK/physical:$WORK/real:$WORK/short:$LEAN_PATH"
bash "$AUDIT_INDEX/replay-tail.sh" "$REPO" "$WORK/fresh-tail"
```

The sorted tail replay checks each frozen source manifest, builds four
small existing wrapper modules and all 141 new modules serially in a
fresh output directory, and finishes by checking the strict exact-order
conjunction. Before publication, set `RK17_TAIL_ROOT` to an alternate
source tree containing these 29 packets with their same repository-relative
paths. After publication it is not needed. Default real memory cap is
4500 MiB per invocation, configurable through `RK17_LEAN_MEMORY`.
The packet is source-only; no cache, diagnostic, or compiled proof is
included. The cold replay instructions are a dependency recipe; the
independent original audit verified the final strictness and order
conjunction, not a claim that an entirely cold replay ran twice.
