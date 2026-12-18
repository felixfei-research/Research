import MZObservedTheorem3Draft
import MZRawDysonNecessity

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace MZResidue
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem observed_cutTime_continuous (T : ℝ) : Continuous (MZRawDyson.cutTime T) :=
  continuous_const.min (continuous_id.max continuous_const)

theorem observed_cutTime_eq (T s : ℝ) (hs : s∈Icc 0 T) : MZRawDyson.cutTime T s=s := by
  unfold MZRawDyson.cutTime
  rw [max_eq_left hs.1,min_eq_right hs.2]

theorem observed_cutTime_mem (T : ℝ) (hT : 0≤T) (s : ℝ) :
    MZRawDyson.cutTime T s∈Icc 0 T :=
  ⟨le_min hT (le_max_right _ _),min_le_left _ _⟩

set_option maxHeartbeats 1200000 in
theorem observed_forcing_continuous_on
    (U : ℝ → H →L[ℂ] H) (hU : MZRawDyson.SemigroupOnPositive U)
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (T : ℝ) (hT : 0≤T) (h : ℝ → H) (hh : IntegrableOn h (Ioc 0 T)) :
    ContinuousOn (MZRawDyson.forcingU U h) (Icc 0 T) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let B : ℝ → ℝ → H := fun t s => U (MZRawDyson.cutTime T (t-s)) (h s)
  let K : ℝ → ℝ → H := fun t => (Iic t).indicator (B t)
  have hJ := MZRawDyson.joint_clamped U hU hT (show (0:ℝ)≤1 by norm_num)
    (fun t ht v => by simpa using hc t ht.1 v)
  have hBMeas (t : ℝ) : AEStronglyMeasurable (B t) μ := hJ.comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hh.aestronglyMeasurable)
  have hKM (t : ℝ) : AEStronglyMeasurable (K t) μ := (hBMeas t).indicator measurableSet_Iic
  have hBCont (s : ℝ) : Continuous (fun t => B t s) :=
    hJ.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hKn (t s : ℝ) : ‖K t s‖≤‖h s‖ := by
    by_cases hs : s∈Iic t
    · rw [show K t s=B t s from indicator_of_mem hs _]
      exact hc _ (observed_cutTime_mem T hT _).1 _
    · rw [show K t s=0 from indicator_of_notMem hs _]
      simpa using norm_nonneg (h s)
  have hS (t : ℝ) (ht : t∈Icc 0 T) :
      MZRawDyson.forcingU U h t = ∫ s, K t s ∂μ := by
    unfold MZRawDyson.forcingU
    rw [intervalIntegral.integral_of_le ht.1]
    change _ = ∫ s, (Iic t).indicator (B t) s ∂volume.restrict (Ioc 0 T)
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    have he : Iic t ∩ Ioc (0:ℝ) T=Ioc 0 t := by
      ext s
      exact ⟨fun hs=>⟨hs.2.1,hs.1⟩,fun hs=>⟨hs.2,⟨hs.1,hs.2.trans ht.2⟩⟩⟩
    rw [he]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change U (t-s) (h s)=U (MZRawDyson.cutTime T (t-s)) (h s)
    rw [observed_cutTime_eq T _ ⟨sub_nonneg.mpr hs.2,by linarith [hs.1,ht.2]⟩]
  intro t ht
  have hcont : ContinuousAt (fun x => ∫ s, K x s ∂μ) t := by
    apply continuousAt_of_dominated (Filter.Eventually.of_forall hKM)
      (bound := fun s=>‖h s‖) (Filter.Eventually.of_forall fun _=>Filter.Eventually.of_forall (hKn _))
      hh.norm
    have hz : ∀ᵐ s : ℝ ∂volume, s≠t := by rw [ae_iff]; simp
    filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
    rcases lt_or_gt_of_ne hs with hst | hts
    · have hv : (fun x => K x s) =ᶠ[𝓝 t] fun x => B x s := by
        filter_upwards [lt_mem_nhds hst] with x hx
        exact indicator_of_mem (show s∈Iic x from hx.le) _
      exact (hBCont s).continuousAt.congr hv.symm
    · have hv : (fun x => K x s) =ᶠ[𝓝 t] fun _ => (0:H) := by
        filter_upwards [gt_mem_nhds hts] with x hx
        exact indicator_of_notMem (show s∉Iic x from hx.not_ge) _
      exact continuousAt_const.congr hv.symm
  exact hcont.continuousWithinAt.congr hS (hS t ht)

#print axioms observed_forcing_continuous_on
end MZResidue
