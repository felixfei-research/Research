import RobinAnisotropicSmooth
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 900000
theorem anisotropic_graph_H1_mem (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : H1 K) :
    anisotropicBulkGraph K c L e hL he u.val∈H1 (anisotropicRegion K c L e hL he) := by
  let D := anisotropicRegion K c L e hL he
  let T := anisotropicBulkGraph K c L e hL he
  have hSub : MapsTo T (smoothCore K : Set (BulkGraph K.carrier)) (closure (smoothCore D : Set (BulkGraph D.carrier))) := by
    intro v hv
    rcases hv with ⟨f,hf,rfl⟩
    rw [anisotropic_smooth_graph]
    exact subset_closure ⟨f∘anisotropicPull c L e,hf.comp ((anisotropic_pull_smooth c L e).of_le (by norm_num)),rfl⟩
  exact closed_transfer (smoothCore K : Set (BulkGraph K.carrier)) (smoothCore D : Set (BulkGraph D.carrier))
    T T.continuous hSub u.property
def anisotropicH1 (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) : H1 K→L[ℝ]H1 (anisotropicRegion K c L e hL he) :=
  ((anisotropicBulkGraph K c L e hL he).comp (H1 K).subtypeL).codRestrict _ (anisotropic_graph_H1_mem K c L e hL he)
def anisotropicNormalizedH1 (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : H1 K) :
    H1 (anisotropicRegion K c L e hL he) :=
  Real.sqrt (L*e) • anisotropicH1 K c L e hL he u
theorem anisotropic_normalized_mass_sq (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : H1 K) :
    ‖H1Mass (anisotropicRegion K c L e hL he) (anisotropicNormalizedH1 K c L e hL he u)‖^2=‖H1Mass K u‖^2 := by
  unfold anisotropicNormalizedH1
  rw [map_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (mul_nonneg hL.le he.le)]
  change L*e*‖anisotropicBulkPull K c L e hL he (massMap K.carrier u.val)‖^2=_
  rw [anisotropic_bulk_pull_sq,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero hL.ne' he.ne'),one_mul]
  rfl
theorem anisotropic_normalized_partial_sq (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : H1 K) (i : Fin 2) :
    ‖partialMap (anisotropicRegion K c L e hL he).carrier i (anisotropicNormalizedH1 K c L e hL he u).val‖^2=
      (anisotropicFactor L e i)^2*‖partialMap K.carrier i u.val‖^2 := by
  unfold anisotropicNormalizedH1
  change ‖Real.sqrt (L*e) • (anisotropicFactor L e i • anisotropicBulkPull K c L e hL he (partialMap K.carrier i u.val))‖^2=_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hL.le he.le),
    Real.norm_eq_abs,sq_abs,anisotropic_bulk_pull_sq]
  field_simp [hL.ne',he.ne']
theorem anisotropic_normalized_mass_ae (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e) (u : H1 K) :
    (H1Mass (anisotropicRegion K c L e hL he) (anisotropicNormalizedH1 K c L e hL he u):Point 2→ℝ)=ᵐ[
      BulkMeasure (anisotropicRegion K c L e hL he).carrier] fun z=>Real.sqrt (L*e)*H1Mass K u (anisotropicPull c L e z) := by
  change (Real.sqrt (L*e) • anisotropicBulkPull K c L e hL he (massMap K.carrier u.val):BulkL2 _) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul (Real.sqrt (L*e)) (anisotropicBulkPull K c L e hL he (massMap K.carrier u.val)),
    anisotropic_bulk_pull_ae K c L e hL he (massMap K.carrier u.val)] with z hz hu
  rw [hz,Pi.smul_apply,smul_eq_mul,hu]
  rfl
#print axioms anisotropic_graph_H1_mem
#print axioms anisotropic_normalized_mass_sq
#print axioms anisotropic_normalized_partial_sq
#print axioms anisotropic_normalized_mass_ae
end RobinFull
