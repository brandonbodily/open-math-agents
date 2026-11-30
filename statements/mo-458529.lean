import Mathlib

/-!
# The `n`-th reproducing kernel of orthogonal polynomial

Source: https://mathoverflow.net/questions/458529 (Karim, 16 November 2023).
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question: for monic orthogonal polynomials `P_n` for a discrete inner product
`⟨f, g⟩ = Σ_{k=0}^{N} f(k) g(k) ρ(k)`, with reproducing kernel
`K_n(x,y) = Σ_{k ≤ n} P_k(x) P_k(y) / ‖P_k‖²` and the Christoffel–Darboux formula
`(∗)  K_n(x,y) = (P_{n+1}(x) P_n(y) - P_{n+1}(y) P_n(x)) / ((x - y) ‖P_n‖²)` for `x ≠ y`,
"show that for all `0 ≤ n ≤ N` and `x ≠ y` there are `A^{(j)}_n(x,y)`, `B^{(j)}_n(x,y)` with
`(∗∗)  K^{(0,j)}_{n-1}(x,y) = A^{(j)}_n(x,y) P_n(x) + B^{(j)}_n(x,y) P_{n-1}(x)`",
where `K^{(0,j)} = Δ_y^j K` and `Δ f(y) = f(y+1) - f(y)`. The asker then gives a derivation
and asks "Is what I wrote correct?".

The bare existence claim `(∗∗)` has no content (take `B = 0`), so this file states the
substantive content of the asker's derivation, with the explicit coefficients:

1. (key identity) For every function `P : ℝ → ℝ`, every `j`, and `x y : ℝ` with
   `x - y - i ≠ 0` for all `i ≤ j` (so that every value `1/(x - (y+i))` used is defined),
   `Δ_y^j (P(y)/(x-y)) = j! / [x-y]_{j+1} · Σ_{k=0}^{j} Δ^k P(y) / k! · [x-y]_k`,
   where `[z]_m = z (z-1) ⋯ (z-m+1)` (`fallingProd z m`).
2. (the asker's `(∗∗)`) If `K(t) = (P_n(x) P_{n-1}(t) - P_n(t) P_{n-1}(x)) / ((x-t) ‖P_{n-1}‖²)`
   for every `t ≠ x` (the Christoffel–Darboux formula `(∗)` for `K_{n-1}(x, ·)`, taken as a
   hypothesis; `Pn = P_n`, `Pm = P_{n-1}`, `c = ‖P_{n-1}‖²`), then
   `Δ^j K(y) = A · P_n(x) + B · P_{n-1}(x)` with `A = (1/c) · RHS(P_{n-1})` and
   `B = -(1/c) · RHS(P_n)`, where `RHS` is the right side of 1.

The identity is stated for arbitrary functions `P` (in particular for the orthogonal
polynomials); orthogonality is only used through `(∗)`. `Δ` is Mathlib's `fwdDiff 1` and
`Δ^j` its `j`-th iterate.

Remark: the Leibniz rule displayed in the question, with `g(x - k)`, is a typo (for
`f = g = id`, `n = 1`, `x = 0` it gives `1 ≠ -1`); the correct rule has `g(x + k)`, which is
what the asker's computation actually uses.
-/

namespace OMA.S_mo_458529

/-- Falling factorial `[z]_m = z (z - 1) ⋯ (z - m + 1)`. -/
def fallingProd (z : ℝ) (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (z - i)

/-- The asker's closed form `j! / [x-y]_{j+1} · Σ_{k=0}^{j} Δ^k P(y) / k! · [x-y]_k`. -/
noncomputable def rhs (P : ℝ → ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  (j.factorial : ℝ) / fallingProd (x - y) (j + 1) *
    ∑ k ∈ Finset.range (j + 1),
      (fwdDiff (1 : ℝ))^[k] P y / (k.factorial : ℝ) * fallingProd (x - y) k

theorem main :
    (∀ (P : ℝ → ℝ) (j : ℕ) (x y : ℝ), (∀ i : ℕ, i ≤ j → x - y - i ≠ 0) →
      (fwdDiff (1 : ℝ))^[j] (fun t => P t / (x - t)) y = rhs P j x y) ∧
    (∀ (Pn Pm K : ℝ → ℝ) (c : ℝ) (j : ℕ) (x y : ℝ), (∀ i : ℕ, i ≤ j → x - y - i ≠ 0) →
      (∀ t : ℝ, t ≠ x → K t = (Pn x * Pm t - Pn t * Pm x) / ((x - t) * c)) →
      ∃ A B : ℝ, (fwdDiff (1 : ℝ))^[j] K y = A * Pn x + B * Pm x ∧
        A = 1 / c * rhs Pm j x y ∧ B = -(1 / c) * rhs Pn j x y) := by
  sorry

end OMA.S_mo_458529
