# Two-version replay of the one-gap certificate

The [one-gap certificate at 06ce2420](https://github.com/dzhang314/RKResearch/tree/06ce2420c1216bbe0d223c7c3db4444975218b5e/ai-generated/research/erk-shared-residual-stage-lower/native/one-gap) passed on **Lean 4.34.1**, using exactly the 72 published source hashes and no compatibility overrides. This is in addition to the original fresh Lean 4.36.0 verification.

Use the [same source ledger](../RING-BUILD.tsv) with the archived [4.34.1 package lock](../../../../../release-compatibility-b083e10/locks/v4.34.1). The replay rebuilt 13 modules and reused 59 hash-matched 4.34.1 modules. Both typed audits and all five individual kernel replays passed; their outputs match the original 4.36.0 logs byte-for-byte. The [receipt](receipt-4.34.1.json) records the compiler, package pins, and result hashes. It does not cover later source changes, the whole repository, Lean 4.35, or 4.37 RC.

## With the shared proof refactors

The current one-gap build also passes on both pinned versions with the shared origin separator and triangular-matrix lemma. Start from the immutable 72-module ledger and replace the three source hashes in [SHARED-REFRACTOR-OVERRIDES.tsv](SHARED-REFRACTOR-OVERRIDES.tsv); all other source entries and the build order are unchanged. The other two refactored DIRK files are outside this certificate. [Both full replay results](receipt-shared-refactors.json) report the same typed audit and five serial kernel logs as the original certificate.
