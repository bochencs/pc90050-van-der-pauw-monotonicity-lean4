# PC-90050 · Annular van der Pauw response

`Solution.lean` proves `submittedProof : VanDerPauw.Monotonicity` against the
frozen `Challenge` module. The unmodified proof verifier returned
`valid: true`, `conjecture_resolved: true`, `status: monotonicity_proved`.

**Scope.** The exact conclusion is `response a₂ u₁ u₂ u₃ ≤ response a₁ u₁ u₂ u₃`
under the strict ordering assumptions in `Challenge`. The Lean formalization
establishes this non-strict monotonicity theorem by finite-product convexity,
matching the exposition in `Proof.md` and `proof.tex`.

## Proof guide

- `remove_factor`, `score_change`, `score_anti`: compare finite products one
  coefficient at a time using a chord inequality, then take limits.
- `reduction`: derive the frozen statement from a precisely defined addition formula.
- `band_max`, `rigidity`: remove the cosine zero by an entire divided difference,
  apply the maximum modulus principle on an annulus, then use analytic uniqueness.
- `factors`, `phase_kernel`, `fixed_scale`, `addition`: identify the normalized
  products and eliminate dependence on the second angle by antisymmetry.
- `Proof.md` and `proof.tex` describe the same argument. Build the three-page
  companion with `pdflatex proof.tex`.

## Verification

Use Lean `leanprover/lean4:v4.34.0-rc1`, Mathlib revision
`de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11`, and the original task files.
The SHA-256 of `proof/Challenge.lean` is
`42a4c252be2c71490032d27fabfb6b704a97a526268a1bf19efa7c64df397fbc`.
The SHA-256 of `verifier/check_proof.py` is
`a2d9dd7626f373b1a19f2fd0797e24da576569b1d31fa5e2123f07bb6eeec32e`.

From the package directory, set `TASK` to the original task root and
`VDP_MATHLIB_ROOT` to the pinned Mathlib checkout, both as absolute paths.
Put the specified Lean toolchain on `PATH`. With the required imports cached,
the checker needs no network access. To populate them first, run:

```sh
export VDP_MATHLIB_ROOT
python3 "$TASK/proof/prepare_imports.py" "$VDP_MATHLIB_ROOT" \
  Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic \
  Mathlib.Topology.Algebra.InfiniteSum.Real \
  $(awk '/^import Mathlib\./ {print $2}' Solution.lean)
```

Run the verifier and inspect its JSON result, not just its process exit code:

```sh
python3 "$TASK/verifier/check_proof.py" .
```

`verifier_output.txt` contains the raw JSON. The verifier checked the type,
reported only `propext`, `Classical.choice`, `Quot.sound`, and replayed
`Challenge`, `Solution`, and `Audit`. `leanchecker_output.txt` records the
`leanchecker -v Solution` replay output.

## Independent checks

Run `python3 crosscheck.py` with mpmath 1.3.0. Five configurations at 115
decimal digits check individual coefficient replacements, the response at two
radii, and agreement of the truncated formulas to relative error below
`1e-65`. The numerical checks are not used by Lean.

Check package integrity with `shasum -a 256 -c SHA256SUMS`.
