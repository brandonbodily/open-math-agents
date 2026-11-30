import Mathlib

/-!
# Vector bundle with a Lie algebra structure

Source: https://mathoverflow.net/questions/489541 (asked by Roch, 2025-03-16)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, verbatim:

> Let $V$ be a "Lie vector bundle", which I define as follows:
> A Lie vector bundle is a vector bundle $V$ with a Lie bracket $[\cdot,\cdot]$ on sections of
> $V$, turning it into a Lie algebra and that satisfies $[fv, w]=f[v,w]$ for every local
> scalar-valued function $f$ and local sections $v,w$.
> My question is: are there any non-trivial examples?
> Of course one can ask the same question in different categories over different fields.

## How the notions are read

* **Scalar functions.** The ring of scalar-valued functions is an arbitrary nontrivial
  commutative ring `R` (e.g. `C^∞(X)`, a coordinate ring `𝒪(X)` of an affine variety, a field);
  this is the "different categories over different fields" generality the question allows.
* **Vector bundle / sections.** By Serre–Swan, a (finite-rank) vector bundle is encoded by its
  module of global sections, a finitely generated projective `R`-module `M`
  (`Module.Projective R M ∧ Module.Finite R M`).
* **Lie bracket on sections, turning it into a Lie algebra, with `[f v, w] = f [v, w]`.**
  A `LieRing M` structure (bilinear over `ℤ`, alternating, Jacobi) together with a
  `LieAlgebra R M` structure whose underlying `R`-module is the module of sections; the rule
  `[f • v, w] = f • [v, w]` is stated explicitly.
* **Non-trivial.** The bracket is not identically zero (the Lie algebra of sections is
  non-abelian): there are sections `v, w` with `[v, w] ≠ 0`. (The zero bracket on any bundle is
  the trivial example.)

The statement asserts that non-trivial examples exist over every nontrivial commutative ring of
scalars.
-/

namespace OMA.S_mo_489541

theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R],
    ∃ (M : Type) (_ : LieRing M) (_ : LieAlgebra R M),
      Module.Projective R M ∧ Module.Finite R M ∧
      (∀ (f : R) (v w : M), ⁅f • v, w⁆ = f • ⁅v, w⁆) ∧
      ∃ v w : M, ⁅v, w⁆ ≠ 0 := by
  sorry

end OMA.S_mo_489541
