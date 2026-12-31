import EndoBoundaryGraphEstimate
open Set Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000
variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

def endoLpRestrictLinear (h : ν≤μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν where
  toFun f := ((Lp.memLp f).mono_measure h).toLp f
  map_add' f g := by
    rw [←MemLp.toLp_add]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact (Lp.coeFn_add f g).filter_mono (ae_mono h)
  map_smul' c f := by
    rw [←MemLp.toLp_const_smul]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact (Lp.coeFn_smul c f).filter_mono (ae_mono h)

theorem endo_Lp_self_toLp (u : Lp ℝ 2 μ) : (Lp.memLp u).toLp u=u :=
  Lp.ext (Lp.memLp u).coeFn_toLp

theorem endo_Lp_norm_sq (u : Lp ℝ 2 μ) : ‖u‖^2=∫ z,(u z)^2 ∂μ := by
  have H := endo_memLp_norm_sq (Lp.memLp u)
  rwa [endo_Lp_self_toLp] at H

theorem endo_Lp_restrict_norm (h : ν≤μ) (u : Lp ℝ 2 μ) :
    ‖endoLpRestrictLinear h u‖≤‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖((Lp.memLp u).mono_measure h).toLp u‖^2≤‖u‖^2
  rw [endo_memLp_norm_sq,endo_Lp_norm_sq]
  exact integral_mono_measure h (ae_of_all _ (fun z => sq_nonneg (u z))) (Lp.memLp u).integrable_sq

def endoLpRestrict (h : ν≤μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (endoLpRestrictLinear h).mkContinuous 1 (fun u => by simpa using endo_Lp_restrict_norm h u)

theorem endo_Lp_restrict_coe (h : ν≤μ) (u : Lp ℝ 2 μ) :
    (endoLpRestrict h u : α→ℝ) =ᵐ[ν] u :=
  ((Lp.memLp u).mono_measure h).coeFn_toLp

theorem endo_Lp_restrict_actual (h : ν≤μ) {f : α→ℝ} (hf : MemLp f 2 μ) :
    endoLpRestrict h (hf.toLp f)=(hf.mono_measure h).toLp f := by
  apply Lp.ext
  filter_upwards [endo_Lp_restrict_coe h (hf.toLp f),
    hf.coeFn_toLp.filter_mono (ae_mono h),(hf.mono_measure h).coeFn_toLp] with z h1 h2 h3
  rw [h1,h2,h3]
#print axioms endo_Lp_restrict_norm
#print axioms endo_Lp_restrict_actual
end EndoConnected
