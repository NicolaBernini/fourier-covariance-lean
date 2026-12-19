# Fourier covariance in Lean

A finite-sample formalization inspired by Sanfelici and Toscano,
[The Fourier–Malliavin Volatility (FMVol) MATLAB library](https://arxiv.org/abs/2402.00172)
(2024), Eq. (10), Eq. (13), and §4.2
([publisher DOI](https://doi.org/10.1016/j.matcom.2024.07.003)).
The PSD property is known; this project formalizes the finite-sample algebra
and tests a nearby variant.

## The guarantee

Each asset supplies its own finite grid of observations and real increments.
With a common Fourier cutoff and shared nonnegative normalized Fejér weights,
the real integrated covariance matrix is positive semidefinite. At each
frequency, the real part of the outer product is the sum of the Gram matrices
of the real and imaginary features. Every real portfolio therefore has
nonnegative estimated variance. The code absorbs the two factors of `1/T`
from Eq. (10) into the `T²` normalization in Eq. (13).

## What can break it

Take a time horizon T > 0 and three assets with one nonzero increment of size
1 each, at left timestamps 0, 0, and T/4. Zero increments may pad each grid.
The normalized Fejér kernel equals 1 at lag zero, 1/2 at ±T/4 for cutoff 1,
and 0 at ±T/4 for cutoff 3. Use cutoff 3 only for the second–third pair and
cutoff 1 everywhere else. The resulting symmetric matrix is

```text
1   1  1/2
1   1   0
1/2 0   1
```

All three two-asset principal blocks are PSD, but weights `(-2, 2, 1)`
give an exact quadratic form of `-1`. The rational quarter-turn calculation
is checked by Lean. The variant is not the documented
[`FM_cov_matrix`](https://rosa.unipr.it/fsda/FM_cov_matrix.html), which takes a
single cutoff. This counterexample does not rule out every method that adapts
its frequencies to different assets.

## Why a shared weight can be forced

`noGo_common_weight` proves that if every frequency's weight matrix is
PSD and every entry sums to one across frequencies, every weight matrix
is a nonnegative multiple of the all-ones matrix. This is a finite
algebraic statement, not an asymptotic unbiasedness result. It does not
rule out heterogeneous cutoffs that relax entrywise normalization or
enforce PSD by a different mechanism.

The separate `normalizedMinCovariance` fixture uses identical series
with four quarter-turn increments of size 1/4. The diagonal cutoffs
are 1 and 3, and the off-diagonal cutoff is their minimum, 1.
The normalized estimate is `[[1/2, 1/2], [1/2, 1/4]]`; the spread
`(1, -1)` has variance `-1/4`. Unlike the three-asset example above,
this checks a specific rule that ties the off-diagonal cutoff to the
diagonal cutoffs.


## Quantitative rigidity

For PSD frequency weights with unit diagonal masses, let `rho` be the
sum of the weights for one pair. The summed quadratic spread equals
`2(1 - rho)` (`quadratic_gap_eq`), so `rho <= 1`.

If the first asset has no diagonal weight outside a band, the second
asset's diagonal mass `epsilon` outside that band satisfies
`epsilon <= 1 - rho^2 <= 2(1 - rho)` (`tail_mass_le_gap` and
`tail_mass_le_twice_gap`). This is a restriction on normalized,
frequency-wise PSD weights, not a statistical consistency result.
The exact two-slot fixtures in `Checks.lean` attain the squared bound
with `rho = +/-3/4` and `epsilon = 7/16`.

## Build and scope

```sh
lake exe cache get Mathlib.Algebra.Order.Star.Real Mathlib.Algebra.Order.Star.Rat \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.LinearAlgebra.Matrix.PosDef \
  Mathlib.LinearAlgebra.Matrix.Notation Mathlib.Tactic.FinCases \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
lake env lean Checks.lean
```

This checks exact arithmetic. It does not certify the MATLAB implementation,
floating-point rounding, stochastic consistency, finite-sample statistical
accuracy, or the instantaneous covariance estimator.

## A positive construction: nested cutoffs

For each frequency k, use the unnormalized triangular weight at the smaller
of the two asset cutoffs. The nonnegative differences between successive
cutoffs let us write this as a sum of Gram matrices, each restricted to the
assets with cutoff at least that level. Scale the features of asset a by
1/sqrt(N_a + 1). The resulting matrix is positive semidefinite for arbitrary
complex Fourier coefficients (`nestedCovariance_posSemidef`).

`nestedCovariance_apply` identifies each entry as the existing FMVol estimate
at min(N_a, N_b) times sqrt((min(N_a, N_b) + 1)/(max(N_a, N_b) + 1)).
In particular, `nestedCovariance_diag` preserves each marginal variance
exactly at its own cutoff. For cutoffs 1 and 3 the off-diagonal multiplier is
1/sqrt(2), relative to the common-cutoff-1 estimate for that pair. This relaxes
pairwise unit normalization; it is not a statistical accuracy guarantee or
a uniform multiplier relative to an arbitrary pairwise-cutoff estimator.

## Core + tail benchmark

`CoreTail.lean` mixes the common-cutoff covariance at N₀ with the nested
matrix at weight λ. It proves PSD for λ in [0,1], the exact entry and diagonal
formulas (when M bounds each asset cutoff), and both endpoint identities.
The diagonal weight mass remains 1, but the diagonal **value** is a mixture
of the two variances, not the original individual variance in general.
Pair weight mass lies in [1−λ, 1]; this is not a bound on covariance error.
The checks include an exact unequal-cutoff example. No stochastic consistency
or microstructure-noise result is asserted.
