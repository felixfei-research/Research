import EndoRectangleFullIBP
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1200000

theorem endo_v0_le (a b : ℝ) : endoBoundaryVertical b 0 ≤ endoBoundaryVolume a b := by
  unfold endoBoundaryVolume
  exact Measure.le_add_right (Measure.le_add_right (Measure.le_add_right le_rfl))
theorem endo_va_le (a b : ℝ) : endoBoundaryVertical b a ≤ endoBoundaryVolume a b := by
  unfold endoBoundaryVolume
  exact Measure.le_add_right (Measure.le_add_right (Measure.le_add_left le_rfl))
theorem endo_h0_le (a b : ℝ) : endoBoundaryHorizontal a 0 ≤ endoBoundaryVolume a b := by
  unfold endoBoundaryVolume
  exact Measure.le_add_right (Measure.le_add_left le_rfl)
theorem endo_hb_le (a b : ℝ) : endoBoundaryHorizontal a b ≤ endoBoundaryVolume a b := by
  unfold endoBoundaryVolume
  exact Measure.le_add_left le_rfl

def endoEdgePair {a b : ℝ} {ν : Measure (ℝ×ℝ)} (h : ν≤endoBoundaryVolume a b)
    (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) (u : EndoBoundaryL2 a b) : ℝ :=
  ⟪((endo_boundary_cont_memLp hc).mono_measure h).toLp φ,endoLpRestrict h u⟫_ℝ

theorem endo_edgePair_cont {a b : ℝ} {ν : Measure (ℝ×ℝ)} (h : ν≤endoBoundaryVolume a b)
    (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) : Continuous (endoEdgePair h φ hc) :=
  continuous_const.inner (endoLpRestrict h).continuous

theorem endo_edgePair_actual {a b : ℝ} {ν : Measure (ℝ×ℝ)} (h : ν≤endoBoundaryVolume a b)
    (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) {f : ℝ×ℝ→ℝ} (hf : Continuous f) :
    endoEdgePair h φ hc ((endo_boundary_cont_memLp hf).toLp f) = ∫ z,φ z*f z ∂ν := by
  rw [endoEdgePair,endo_Lp_restrict_actual,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [((endo_boundary_cont_memLp hc).mono_measure h).coeFn_toLp,
     ((endo_boundary_cont_memLp hf).mono_measure h).coeFn_toLp] with z hz1 hz2
  simp [hz1,hz2,mul_comm]

theorem endo_edgePair_v0_actual {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) {f : ℝ×ℝ→ℝ} (hf : Continuous f) :
    endoEdgePair (endo_v0_le a b) φ hc ((endo_boundary_cont_memLp hf).toLp f) =
      ∫ y in Icc (0:ℝ) b,φ (0,y)*f (0,y) := by
  rw [endo_edgePair_actual _ _ _ hf,endoBoundaryVertical]
  exact integral_map (by fun_prop) (hc.mul hf).aestronglyMeasurable

theorem endo_edgePair_va_actual {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) {f : ℝ×ℝ→ℝ} (hf : Continuous f) :
    endoEdgePair (endo_va_le a b) φ hc ((endo_boundary_cont_memLp hf).toLp f) =
      ∫ y in Icc (0:ℝ) b,φ (a,y)*f (a,y) := by
  rw [endo_edgePair_actual _ _ _ hf,endoBoundaryVertical]
  exact integral_map (by fun_prop) (hc.mul hf).aestronglyMeasurable

theorem endo_edgePair_h0_actual {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) {f : ℝ×ℝ→ℝ} (hf : Continuous f) :
    endoEdgePair (endo_h0_le a b) φ hc ((endo_boundary_cont_memLp hf).toLp f) =
      ∫ x in Icc (0:ℝ) a,φ (x,0)*f (x,0) := by
  rw [endo_edgePair_actual _ _ _ hf,endoBoundaryHorizontal]
  exact integral_map (by fun_prop) (hc.mul hf).aestronglyMeasurable

theorem endo_edgePair_hb_actual {a b : ℝ} (φ : ℝ×ℝ→ℝ) (hc : Continuous φ) {f : ℝ×ℝ→ℝ} (hf : Continuous f) :
    endoEdgePair (endo_hb_le a b) φ hc ((endo_boundary_cont_memLp hf).toLp f) =
      ∫ x in Icc (0:ℝ) a,φ (x,b)*f (x,b) := by
  rw [endo_edgePair_actual _ _ _ hf,endoBoundaryHorizontal]
  exact integral_map (by fun_prop) (hc.mul hf).aestronglyMeasurable
#print axioms endo_edgePair_actual
#print axioms endo_edgePair_v0_actual
#print axioms endo_edgePair_hb_actual
end EndoConnected
