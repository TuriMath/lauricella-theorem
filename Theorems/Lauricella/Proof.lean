import Theorems.Lauricella.A

/-!
# Lauricella's theorem: proof (Euler)

(→) A closed orthonormal sequence is a Hilbert basis (`HilbertBasis.mkOfOrthogonalEqBot`),
so `HilbertBasis.hasSum_repr` gives convergence of the Fourier series of every vector.
(←) If `x ⟂ uₖ` for all `k`, then `⟪x, vⱼ⟫` is the limit of `∑ₖ ⟪vⱼ, uₖ⟫ ⟪x, uₖ⟫ = 0`
(continuity of `⟪x, ·⟫`), so `x ⟂ vⱼ` for all `j` and closedness of `v` gives `x = 0`.
-/

namespace TuriMath.Lauricella

open Filter Topology

universe u

theorem main : A.Statement.{u} := by
  intro H _ _ _ u v hu hv hvc
  constructor
  · intro huc j
    have hsp : (Submodule.span ℝ (Set.range u))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      refine huc x fun k => ?_
      exact (Submodule.mem_orthogonal' _ _).1 hx _ (Submodule.subset_span ⟨k, rfl⟩)
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.mkOfOrthogonalEqBot hu hsp
    have hb : ⇑b = u := HilbertBasis.coe_mkOfOrthogonalEqBot hu hsp
    have h := b.hasSum_repr (v j)
    simp only [hb, HilbertBasis.repr_apply_apply] at h
    simp_rw [real_inner_comm (v j)] at h
    exact h.tendsto_sum_nat
  · intro h x hx
    apply hvc x
    intro j
    have hlim : Tendsto (fun n : ℕ => inner ℝ x (∑ k ∈ Finset.range n, inner ℝ (v j) (u k) • u k))
        atTop (𝓝 (inner ℝ x (v j))) :=
      (tendsto_const_nhds (x := x)).inner (h j)
    have hz : ∀ n : ℕ, inner ℝ x (∑ k ∈ Finset.range n, inner ℝ (v j) (u k) • u k) = 0 := by
      intro n
      simp only [inner_sum, inner_smul_right, hx, mul_zero, Finset.sum_const_zero]
    simp only [hz] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
end TuriMath.Lauricella
