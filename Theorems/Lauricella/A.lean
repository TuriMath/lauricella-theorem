import Mathlib

/-!
# Lauricella's theorem — statement A (Noether)

Source (Wikipedia, "Lauricella's theorem"; G. Lauricella, Rend. Lincei 1912):

> A necessary and sufficient condition that a normal orthogonal set {uk} be closed is that
> the formal series for each function of a known closed normal orthogonal set {vk} in terms
> of {uk} converge in the mean to that function.

Choices:
* The "functions" are elements of an arbitrary real Hilbert space `H` (complete real inner
  product space), not one particular `L²(a, b)`; `L²(a, b)` is an instance. `H : Type u`,
  universe-polymorphic.
* Both systems are sequences indexed by `ℕ` (k = 0, 1, 2, …; the shift from 1, 2, 3, … is
  immaterial).
* "Normal orthogonal" is Mathlib's `Orthonormal ℝ`.
* "Closed" is the classical sense: the only element orthogonal to every member is `0`.
* "Formal series of `v` in terms of `{uk}`" is `∑ₖ ⟪v, uₖ⟫ uₖ`; "converges in the mean to `v`"
  means its partial sums `∑_{k<n}` tend to `v` in the norm topology of `H`.
-/

namespace TuriMath.Lauricella.A

open Filter Topology
open scoped lp

universe u

/-- **Lauricella's theorem.**

Line-by-line mapping from the source quote:
* "functions" (of the theory of orthogonal functions) ↦ elements of a real Hilbert space
  `H` (`NormedAddCommGroup H`, `InnerProductSpace ℝ H`, `CompleteSpace H`).
* "a normal orthogonal set {uk}" ↦ `u : ℕ → H` with `Orthonormal ℝ u`.
* "a known closed normal orthogonal set {vk}" ↦ `v : ℕ → H` with `Orthonormal ℝ v` and
  `∀ x, (∀ k, ⟪x, v k⟫ = 0) → x = 0`.
* "{uk} be closed" ↦ `∀ x, (∀ k, ⟪x, u k⟫ = 0) → x = 0`.
* "a necessary and sufficient condition" ↦ `↔`.
* "for each function of {vk}" ↦ `∀ j : ℕ`, applied to `v j`.
* "the formal series … in terms of {uk}" ↦ partial sums `∑ k ∈ Finset.range n, ⟪v j, u k⟫ • u k`.
* "converge in the mean to that function" ↦ `Tendsto (partial sums) atTop (𝓝 (v j))` in the
  norm of `H`.
-/
def Statement : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (u v : ℕ → H),
    Orthonormal ℝ u →
    Orthonormal ℝ v →
    (∀ x : H, (∀ k, inner ℝ x (v k) = 0) → x = 0) →
    ((∀ x : H, (∀ k, inner ℝ x (u k) = 0) → x = 0) ↔
      ∀ j : ℕ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, inner ℝ (v j) (u k) • u k)
        atTop (𝓝 (v j)))

/-! ## Sanity section

The hypotheses (`u` orthonormal, `v` orthonormal, `v` closed) can all hold at once:
take `H = ℓ²(ℕ, ℝ)` and `u = v =` the standard Hilbert basis. -/

example : ∃ (u v : ℕ → ℓ²(ℕ, ℝ)), Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
    (∀ x : ℓ²(ℕ, ℝ), (∀ k, inner ℝ x (v k) = 0) → x = 0) := by
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  refine ⟨b, b, b.orthonormal, b.orthonormal, fun x hx => ?_⟩
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, real_inner_comm, hx k, map_zero]
  rfl

/-- The hypotheses also hold with `u` *not* closed (drop the first basis vector), so the
statement's `↔` is not vacuous on either side. -/
example : ∃ (u v : ℕ → ℓ²(ℕ, ℝ)), Orthonormal ℝ u ∧ Orthonormal ℝ v ∧
    (∀ x : ℓ²(ℕ, ℝ), (∀ k, inner ℝ x (v k) = 0) → x = 0) ∧
    ¬ (∀ x : ℓ²(ℕ, ℝ), (∀ k, inner ℝ x (u k) = 0) → x = 0) := by
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  refine ⟨fun k => b (k + 1), b,
    b.orthonormal.comp _ (fun _ _ h => Nat.succ_injective h), b.orthonormal,
    fun x hx => ?_, fun h => ?_⟩
  · apply b.repr.injective
    ext k
    rw [b.repr_apply_apply, real_inner_comm, hx k, map_zero]
    rfl
  · have h0 : b 0 = 0 := h (b 0) fun k => b.orthonormal.2 (by omega)
    have := b.orthonormal.1 0
    rw [h0, norm_zero] at this
    exact zero_ne_one this

end TuriMath.Lauricella.A
