# Source prerequisites and release order

Checked against RKResearch main `3975ccbf`. The baseline already
contains `ai-generated/lean/RKCert/Research/SDIRKSevenEightStageSigns.lean`,
`SDIRKSevenEightStageTerminal.lean` in the same directory, the reviewed
rooted-order and reflected word modules, and `strict-sdirk7-finite-free-lift-native`.
Expose the existing finite-free module and pinned Mathlib directly.

The following topological order includes the **whole** mixed packages
also used by the separate later all-live phase dispatcher. Some of
those mixed modules are unnecessary for the A/A-only endpoint, but
listing them preserves the replay of each complete predecessor package.
Use the listed research directories under `ai-generated/research`,
manifest-listed files only. Do not copy machine-local build artifacts.

1. `strict-sdirk7-native-border-pencil`
2. `strict-sdirk7-native-arithmetic-projection`
3. `strict-sdirk7-native-rear-read`
4. `strict-sdirk7-native-rear-phases`
5. `strict-sdirk7-native-front-phases`
6. `strict-sdirk7-native-crossing-contacts`
7. `strict-sdirk7-native-hermite-deflation`
8. `strict-sdirk7-native-mixed-projection`
9. `strict-sdirk7-native-aa-ingress`
10. `strict-sdirk7-native-mixed-distinct`
11. `strict-sdirk7-native-mixed-literal`
12. `strict-sdirk7-native-mixed-minor`
13. `strict-sdirk7-native-mixed-anchor-join`
14. `strict-sdirk7-native-mixed-concrete`
15. `strict-sdirk7-eight-real-mixed-quartic-origin-exit`
16. `strict-sdirk7-native-mixed-quartics`
17. `strict-sdirk7-native-mixed-repeats`
18. `strict-sdirk7-native-aa-four-sums`
19. `strict-sdirk7-native-aa-primary`
20. `strict-sdirk7-native-aa-secondary-d`
21. `strict-sdirk7-native-aa-secondary-h`
22. `strict-sdirk7-native-aa-q-leader`
23. `strict-sdirk7-native-aa-cleared-joint-norm`
24. `strict-sdirk7-native-aa-joint-projection`
25. `strict-sdirk7-native-aa-hensel-s3`
26. `strict-sdirk7-native-aa-hensel-strip`
27. `strict-sdirk7-native-aa-mod101-normalization`
28. `strict-sdirk7-native-aa-zw-tower`
29. `strict-sdirk7-native-aa-cubic-residue-program`
30. `strict-sdirk7-native-aa-complete-fibers`
31. `strict-sdirk7-native-aa-second-seed-guards`
32. `strict-sdirk7-native-aa-exceptional-corners`
33. `strict-sdirk7-third-seed-rank-contact`
34. `strict-sdirk7-native-aa-third-seed-lift`
35. `strict-sdirk7-one-exceptional-quartic-units` (independent exact Python; no Lean import)
36. This packet, `strict-sdirk7-native-aa-one-exceptional-lift`

The A/A-only compiled endpoint has 208 reachable unpublished Lean
modules in 29 of these directories, with no missing or unmanifested
source. The compiled complete all-live dispatcher additionally needs
the mixed repeat/exceptional companions and its own two modules.
The numbers refer to source imports, not receipt counts or proof scope.
