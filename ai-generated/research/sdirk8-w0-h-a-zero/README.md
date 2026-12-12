# Shared SDIRK8 cross-product limb zero

The signed coefficient and independently packed evaluations agree on limb zero of the first coordinate of U × R, with 32 retained and 27 high terms. The original mass and clock projections and the earlier limb-one ancestry are immutable inputs. This invocation does not recompute limb one.

Stock Lean 4.36.0 checks the exact carry split with one closed kernel decision and proves the resulting remainder identity under time nilpotence. Both data and proof were built twice with byte-identical outputs. The other limbs and either remaining residual are not checked here.
