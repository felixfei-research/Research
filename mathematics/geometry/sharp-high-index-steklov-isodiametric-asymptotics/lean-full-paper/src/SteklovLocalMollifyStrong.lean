import SteklovPhysicalGraphClosed
import EndoLpRestrict

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal ContDiff
namespace SharpSteklov
open EndoConnected

theorem steklov_indicator_memLp (K : DiameterAlignedBody) {f : Plane→ℝ}
    (hf : MemLp f 2 (steklovInteriorVolume K)) : MemLp ((interior K.carrier).indicator f) 2 volume :=
  (memLp_indicator_iff_restrict isOpen_interior.measurableSet).2 hf

def steklovBulkRestrict (K : DiameterAlignedBody) : Lp ℝ 2 (volume : Measure Plane)→L[ℝ] SteklovBulkL2 K :=
  endoLpRestrict Measure.restrict_le_self

theorem steklov_indicator_restrict_actual (K : DiameterAlignedBody) {f : Plane→ℝ}
    (hf : MemLp f 2 (steklovInteriorVolume K)) :
    steklovBulkRestrict K ((steklov_indicator_memLp K hf).toLp ((interior K.carrier).indicator f)) = hf.toLp f := by
  unfold steklovBulkRestrict
  rw [endo_Lp_restrict_actual]
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_mem (μ:=volume) isOpen_interior.measurableSet] with x hx
  exact indicator_of_mem hx _

def steklovLocalMollify (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (f : Plane→ℝ) : Plane→ℝ :=
  steklovMollify (steklovMollRadius ε n) (steklov_moll_radius_pos hε n) ((interior K.carrier).indicator f)

theorem steklov_local_mollify_smooth (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    (n : ℕ) {f : Plane→ℝ} (hf : MemLp f 2 (steklovInteriorVolume K)) :
    ContDiff ℝ ∞ (steklovLocalMollify K ε hε n f) :=
  steklov_mollify_smooth _ _ _ (steklov_indicator_memLp K hf)

theorem steklov_local_mollify_strong (K : DiameterAlignedBody) (ε : ℝ) (hε : 0<ε)
    {f : Plane→ℝ} (hf : MemLp f 2 (steklovInteriorVolume K)) :
    Tendsto (fun n=>(steklov_bulk_cont_memLp K (steklov_local_mollify_smooth K ε hε n hf).continuous).toLp
      (steklovLocalMollify K ε hε n f)) atTop (𝓝 (hf.toLp f)) := by
  have H := steklov_mollify_strong ε hε _ (steklov_indicator_memLp K hf)
  have H' := (steklovBulkRestrict K).continuous.continuousAt.tendsto.comp H
  rw [steklov_indicator_restrict_actual K hf] at H'
  convert H' using 1
  funext n
  simp only [Function.comp_apply]
  unfold steklovBulkRestrict
  rw [endo_Lp_restrict_actual]
  rfl

#print axioms steklov_indicator_restrict_actual
#print axioms steklov_local_mollify_strong
end SharpSteklov
