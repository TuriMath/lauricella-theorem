import Mathlib

/-!
# Lauricella's theorem — statement B (Gauss, blind to A)

Source (Wikipedia, "Lauricella's theorem"; G. Lauricella, Rend. Lincei 1912):
> A necessary and sufficient condition that a normal orthogonal set {uk} be closed is that the
> formal series for each function of a known closed normal orthogonal set {vk} in terms of {uk}
> converge in the mean to that function.

Elementary phrasing: inner products written out, closedness as "orthogonal to all ⇒ zero",
convergence in the mean as an explicit ε–N bound on the norm of the remainder.

Mapping, one line per part of the quote:
* "functions" ............................ elements of a real Hilbert space `H`
                                           (`InnerProductSpace ℝ H`, `CompleteSpace H`); L²(a,b) is one.
* "normal orthogonal set {uk}" ........... `u : ℕ → H` with `⟪u i, u j⟫ = if i = j then 1 else 0`
* "known ... normal orthogonal set {vk}" . `v : ℕ → H` with the same condition
* "{vk} closed" (hypothesis) ............. `∀ x, (∀ k, ⟪x, v k⟫ = 0) → x = 0`
* "{uk} be closed" ....................... `∀ x, (∀ k, ⟪x, u k⟫ = 0) → x = 0`
* "formal series for vj in terms of {uk}"  partial sums `∑ k ∈ range n, ⟪v j, u k⟫ • u k`
* "converge in the mean to vj" ........... `∀ ε > 0, ∃ N, ∀ n ≥ N, ‖v j - (partial sum n)‖ < ε`
* "for each function of {vk}" ............ `∀ j`
* "necessary and sufficient" ............. `↔`
-/

namespace TuriMath.Lauricella.B

open scoped InnerProductSpace RealInnerProductSpace

universe u

/-- `w : ℕ → H` is a normal orthogonal set: `⟪w i, w j⟫ = δ_ij`. -/
def IsNormalOrthogonal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : ℕ → H) : Prop :=
  ∀ i j, ⟪w i, w j⟫ = if i = j then 1 else 0

/-- `w` is closed: the only element orthogonal to every `w k` is `0`. -/
def IsClosedSystem {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : ℕ → H) : Prop :=
  ∀ x : H, (∀ k, ⟪x, w k⟫ = 0) → x = 0

/-- The formal series of `f` in terms of `u` converges in the mean to `f`:
`‖f - ∑_{k<n} ⟪f, u k⟫ u k‖ → 0`, written with ε and N. -/
def ConvergesInMean {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (f : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ‖f - ∑ k ∈ Finset.range n, ⟪f, u k⟫ • u k‖ < ε

/-- Lauricella's theorem. -/
def Statement : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u v : ℕ → H),
    IsNormalOrthogonal u → IsNormalOrthogonal v → IsClosedSystem v →
      (IsClosedSystem u ↔ ∀ j, ConvergesInMean u (v j))

/-! ## Sanity section

Model: `H = ℓ²(ℕ, ℝ)` (`L2N` below) with its standard Hilbert basis `e`. -/

/-- `ℓ²(ℕ, ℝ)`, square-summable real sequences. -/
abbrev L2N : Type := lp (fun _ : ℕ => ℝ) 2

/-- The standard basis of `ℓ²(ℕ, ℝ)`. -/
noncomputable def e : HilbertBasis ℕ ℝ L2N := default

lemma e_normalOrthogonal : IsNormalOrthogonal (fun k => e k) := by
  classical
  intro i j
  simpa using orthonormal_iff_ite.mp e.orthonormal i j

lemma e_closed : IsClosedSystem (fun k => e k) := by
  intro x hx
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply, real_inner_comm, hx i, map_zero]
  rfl

/-- All hypotheses hold at once: take `u = v = e`. -/
example : ∃ (u v : ℕ → L2N),
    IsNormalOrthogonal u ∧ IsNormalOrthogonal v ∧ IsClosedSystem v :=
  ⟨_, _, e_normalOrthogonal, e_normalOrthogonal, e_closed⟩

/-- Hypotheses also hold with `u` *not* closed (so the left side of the `↔` is not trivially
true): the shifted system `u k = e (k+1)` is orthonormal, and `e 0` is orthogonal to all of it. -/
example : IsNormalOrthogonal (fun k => e (k + 1)) ∧ ¬ IsClosedSystem (fun k => e (k + 1)) := by
  classical
  refine ⟨fun i j => by simpa using e_normalOrthogonal (i + 1) (j + 1), fun h => ?_⟩
  have h0 : e 0 = 0 := h (e 0) fun k => by
    simpa using e_normalOrthogonal 0 (k + 1)
  have := e_normalOrthogonal 0 0
  simp [h0] at this

/-! ## Concrete checks -/

/-- With `u = v = e` and `j = 3`: the partial sum for `n = 5` is exactly `e 3`
(only the `k = 3` coefficient is nonzero), so the error is `0`. -/
example : ‖e 3 - ∑ k ∈ Finset.range 5, ⟪e 3, e k⟫ • e k‖ = 0 := by
  classical
  have h : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0 := e_normalOrthogonal
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h]
  norm_num

/-- With `u k = e (k+1)` and `v = e`, `j = 0`: every partial sum of the series for `e 0` is `0`,
so the error is `‖e 0‖ = 1` for every `n` — no convergence in the mean, matching the fact that
this `u` is not closed. -/
example : ¬ ConvergesInMean (fun k => e (k + 1)) (e 0) := by
  classical
  intro hc
  obtain ⟨N, hN⟩ := hc (1 / 2) (by norm_num)
  have h := hN N le_rfl
  have hz : ∀ k, ⟪e 0, e (k + 1)⟫ = 0 := fun k => by simpa using e_normalOrthogonal 0 (k + 1)
  simp only [hz, zero_smul, Finset.sum_const_zero, sub_zero] at h
  have h1 : ‖e 0‖ = 1 := e.orthonormal.1 0
  rw [h1] at h
  norm_num at h

end TuriMath.Lauricella.B
