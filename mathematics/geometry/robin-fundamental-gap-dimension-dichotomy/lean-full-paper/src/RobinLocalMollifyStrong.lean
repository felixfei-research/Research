import RobinLocalWeakMollification
import RobinInwardDilation
import EndoLpRestrict

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal ContDiff
namespace RobinFull
variable {dim : ℕ}
open EndoConnected

theorem robin_indicator_memLp (K : Region dim) {f : Point dim→ℝ}
    (hf : MemLp f 2 (BulkMeasure K.carrier)) : MemLp ((K.carrier).indicator f) 2 volume :=
  (memLp_indicator_iff_restrict K.open_carrier.measurableSet).2 hf

def robinBulkRestrict (K : Region dim) : Lp ℝ 2 (volume : Measure (Point dim))→L[ℝ] BulkL2 K.carrier :=
  endoLpRestrict Measure.restrict_le_self

theorem robin_indicator_restrict_actual (K : Region dim) {f : Point dim→ℝ}
    (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    robinBulkRestrict K ((robin_indicator_memLp K hf).toLp ((K.carrier).indicator f)) = hf.toLp f := by
  unfold robinBulkRestrict
  rw [endo_Lp_restrict_actual]
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_mem (μ:=volume) K.open_carrier.measurableSet] with x hx
  exact indicator_of_mem hx _

def robinLocalMollify (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (f : Point dim→ℝ) : Point dim→ℝ :=
  robinMollify dim (robinMollRadius ε n) (robin_moll_radius_pos hε n) ((K.carrier).indicator f)

theorem robin_local_mollify_smooth (K : Region dim) (ε : ℝ) (hε : 0<ε)
    (n : ℕ) {f : Point dim→ℝ} (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    ContDiff ℝ ∞ (robinLocalMollify K ε hε n f) :=
  robin_mollify_smooth dim _ _ _ (robin_indicator_memLp K hf)

theorem robin_local_mollify_strong (K : Region dim) (ε : ℝ) (hε : 0<ε)
    {f : Point dim→ℝ} (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    Tendsto (fun n=>(cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (robin_local_mollify_smooth K ε hε n hf).continuous).toLp
      (robinLocalMollify K ε hε n f)) atTop (𝓝 (hf.toLp f)) := by
  have H := robin_mollify_strong dim ε hε _ (robin_indicator_memLp K hf)
  have H' := (robinBulkRestrict K).continuous.continuousAt.tendsto.comp H
  rw [robin_indicator_restrict_actual K hf] at H'
  convert H' using 1
  funext n
  simp only [Function.comp_apply]
  unfold robinBulkRestrict
  rw [endo_Lp_restrict_actual]
  rfl

#print axioms robin_indicator_restrict_actual
#print axioms robin_local_mollify_strong
end RobinFull
