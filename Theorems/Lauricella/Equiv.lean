import Theorems.Lauricella.A
import Theorems.Lauricella.B

/-!
# Lauricella: statements A and B are equivalent (Euler)

Matching proof: `Orthonormal ℝ w` is translated to `⟪w i, w j⟫ = δ_ij` and the
`Tendsto … (𝓝 _)` condition to the ε–N bound on the norm of the remainder; the two
statements are then transported to each other. Neither statement is proved on its own.
-/

namespace TuriMath.Lauricella

open Filter Topology

universe u

lemma orthonormal_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w : ℕ → H) : Orthonormal ℝ w ↔ B.IsNormalOrthogonal w := by
  classical
  rw [orthonormal_iff_ite]
  rfl

lemma tendsto_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : ℕ → H) (f : H) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, inner ℝ f (u k) • u k) atTop (𝓝 f) ↔
      B.ConvergesInMean u f := by
  rw [Metric.tendsto_atTop]
  unfold B.ConvergesInMean
  refine forall₂_congr fun ε _ => exists_congr fun N => forall₂_congr fun n _ => ?_
  rw [dist_eq_norm, norm_sub_rev]

theorem equiv : A.Statement.{u} ↔ B.Statement.{u} := by
  constructor
  · intro hA H _ _ _ u v hu hv hc
    have := hA H u v ((orthonormal_iff u).2 hu) ((orthonormal_iff v).2 hv) hc
    refine this.trans (forall_congr' fun j => tendsto_iff u (v j))
  · intro hB H _ _ _ u v hu hv hc
    have := hB H u v ((orthonormal_iff u).1 hu) ((orthonormal_iff v).1 hv) hc
    refine this.trans (forall_congr' fun j => (tendsto_iff u (v j)).symm)

end TuriMath.Lauricella
