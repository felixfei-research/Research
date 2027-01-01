import RobinAnisotropicH1
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 850000
theorem anisotropic_normalized_add (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u v : H1 K) :
    anisotropicNormalizedH1 K c L e hL he (u+v)=
      anisotropicNormalizedH1 K c L e hL he u+anisotropicNormalizedH1 K c L e hL he v := by
  unfold anisotropicNormalizedH1
  rw [map_add,smul_add]
theorem anisotropic_normalized_inner (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u v : H1 K) :
    ⟪H1Mass (anisotropicRegion K c L e hL he) (anisotropicNormalizedH1 K c L e hL he u),
      H1Mass (anisotropicRegion K c L e hL he) (anisotropicNormalizedH1 K c L e hL he v)⟫_ℝ=
        ⟪H1Mass K u,H1Mass K v⟫_ℝ := by
  have H:=anisotropic_normalized_mass_sq K c L e hL he (u+v)
  rw [anisotropic_normalized_add,map_add,map_add,norm_add_sq_real,norm_add_sq_real,
    anisotropic_normalized_mass_sq,anisotropic_normalized_mass_sq] at H
  linarith
theorem anisotropic_normalized_orthonormal {ι : Type*} (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e)
    (u : ι→H1 K) (hu : Orthonormal ℝ (H1Mass K∘u)) :
    Orthonormal ℝ (fun i=>H1Mass (anisotropicRegion K c L e hL he) (anisotropicNormalizedH1 K c L e hL he (u i))) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [anisotropic_normalized_inner]
  exact orthonormal_iff_ite.mp hu i j
#print axioms anisotropic_normalized_add
#print axioms anisotropic_normalized_inner
#print axioms anisotropic_normalized_orthonormal
end RobinFull
