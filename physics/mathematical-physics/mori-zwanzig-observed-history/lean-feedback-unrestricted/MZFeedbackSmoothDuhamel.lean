import MZFeedbackDifferentiateGraph
import Mathlib.Analysis.Calculus.ParametricIntegral

open Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def causalDuhamel (S : ℝ → G →L[ℂ] G) (f : ℝ → G) (t : ℝ) :=
  ∫ s in Ioc (0:ℝ) t, S s (f (t-s))

theorem causalDuhamel_derivative (S : ℝ → G →L[ℂ] G)
    (hS : MZRawDyson.SemigroupOnPositive S) (hc : ∀ t≥0,∀ z, ‖S t z‖≤‖z‖)
    (f df : ℝ → G) (hf : Continuous f) (hdf : Continuous df)
    (hder : ∀ t,HasDerivAt f (df t) t) (hneg : ∀ t≤0,f t=0)
    (hneg' : ∀ t≤0,df t=0) (t : ℝ) :
    HasDerivAt (causalDuhamel S f) (causalDuhamel S df t) t := by
  let T := max t 0+2
  let μ := volume.restrict (Ioc 0 T)
  have hT : 0<T := by dsimp [T]; linarith [le_max_right t 0]
  have hb : ∀ s ∈ Icc 0 T,∀ x,‖S s x‖≤(1:ℝ)*‖x‖ := by
    intro s hs x
    simpa using hc s hs.1 x
  have hj := MZRawDyson.joint_clamped S hS hT.le zero_le_one hb
  let F := fun (x s : ℝ) => S (MZRawDyson.cutTime T s) (f (x-s))
  let dF := fun (x s : ℝ) => S (MZRawDyson.cutTime T s) (df (x-s))
  have hfc (x : ℝ) : Continuous (F x) :=
    hj.comp (continuous_id.prodMk (hf.comp (continuous_const.sub continuous_id)))
  have hdfc (x : ℝ) : Continuous (dF x) :=
    hj.comp (continuous_id.prodMk (hdf.comp (continuous_const.sub continuous_id)))
  have hinn : Integrable (F t) μ :=
    (hfc t).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdBound : BddAbove ((fun x => ‖df x‖) '' Icc (t-1-T) (t+1)) :=
    (isCompact_Icc.image hdf.norm).bddAbove
  obtain ⟨B,hB⟩ := hdBound
  have hdiff (x s : ℝ) : HasDerivAt (fun x=>F x s) (dF x s) x := by
    have hd := (hder (x-s)).scomp x ((hasDerivAt_id x).sub_const s)
    have he := ((S (MZRawDyson.cutTime T s)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hd
    simpa [F,dF,Function.comp_def] using he
  have hpoint : ∀ᵐ s ∂μ, ∀ x ∈ ball t 1, ‖dF x s‖≤B := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))] with s hs
    intro x hx
    have hh : |x-t|<1 := by simpa [Real.dist_eq] using hx
    have hh' := abs_lt.mp hh
    exact (hc _ (le_min hT.le (le_max_right _ _)) _).trans
      (hB (show ‖df (x-s)‖ ∈ (fun x => ‖df x‖) '' Icc (t-1-T) (t+1) from
        ⟨x-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,rfl⟩))
  have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=dF)
    (bound:=fun _ => B) (by norm_num : (0:ℝ)<1)
    (Eventually.of_forall fun x => (hfc x).aestronglyMeasurable) hinn
    (hdfc t).aestronglyMeasurable hpoint (integrable_const _)
    (Eventually.of_forall fun s x _ => hdiff x s)).2
  have heq (g : ℝ → G) (hg : ∀ x≤0,g x=0) (x : ℝ) (hx : x≤T) :
      (∫ s in Ioc (0:ℝ) T, S (MZRawDyson.cutTime T s) (g (x-s)))=causalDuhamel S g x := by
    unfold causalDuhamel
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with s
    by_cases hs : s ∈ Ioc (0:ℝ) x
    · have hst : s ∈ Ioc (0:ℝ) T := ⟨hs.1,hs.2.trans hx⟩
      simp [hs,hst,MZRawDyson.cutTime,max_eq_left hs.1.le,min_eq_right hst.2]
    · by_cases hsT : s ∈ Ioc (0:ℝ) T
      · have hxs : x-s≤0 := by
          by_contra! hh
          exact hs ⟨hsT.1,by linarith⟩
        simp [hs,hsT,hg _ hxs]
      · simp [hs,hsT]
  have htt : t < T := by dsimp [T]; linarith [le_max_left t 0]
  rw [heq df hneg' t htt.le] at hpar
  refine hpar.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds htt] with x hx
  exact (heq f hneg x (le_of_lt hx)).symm


theorem causalDuhamel_continuous (S : ℝ → G →L[ℂ] G)
    (hS : MZRawDyson.SemigroupOnPositive S) (hc : ∀ t≥0,∀ z, ‖S t z‖≤‖z‖)
    (f : ℝ → G) (hf : Continuous f) (hneg : ∀ t≤0,f t=0) :
    Continuous (causalDuhamel S f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let T := max t 0+2
  let μ := volume.restrict (Ioc 0 T)
  have hT : 0<T := by dsimp [T]; linarith [le_max_right t 0]
  have hb : ∀ s ∈ Icc 0 T,∀ x,‖S s x‖≤(1:ℝ)*‖x‖ := by
    intro s hs x
    simpa using hc s hs.1 x
  have hj := MZRawDyson.joint_clamped S hS hT.le zero_le_one hb
  let F := fun (x s : ℝ) => S (MZRawDyson.cutTime T s) (f (x-s))
  have hfc (x : ℝ) : Continuous (F x) :=
    hj.comp (continuous_id.prodMk (hf.comp (continuous_const.sub continuous_id)))
  obtain ⟨B,hB⟩ : BddAbove ((fun x => ‖f x‖) '' Icc (t-1-T) (t+1)) :=
    (isCompact_Icc.image hf.norm).bddAbove
  have hbnd : ∀ᶠ x in 𝓝 t, ∀ᵐ s ∂μ, ‖F x s‖≤B := by
    filter_upwards [ball_mem_nhds t (show 0<(1:ℝ) by norm_num)] with x hx
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))] with s hs
    have hh : |x-t|<1 := by simpa [Real.dist_eq] using hx
    have hh' := abs_lt.mp hh
    exact (hc _ (le_min hT.le (le_max_right _ _)) _).trans
      (hB (show ‖f (x-s)‖ ∈ (fun x => ‖f x‖) '' Icc (t-1-T) (t+1) from
        ⟨x-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,rfl⟩))
  have hcont : ContinuousAt (fun x => ∫ s, F x s ∂μ) t :=
    continuousAt_of_dominated (Eventually.of_forall fun x => (hfc x).aestronglyMeasurable)
      hbnd (integrable_const B) (Eventually.of_forall fun s =>
        ((S (MZRawDyson.cutTime T s)).continuous.comp (hf.comp (continuous_id.sub continuous_const))).continuousAt)
  have htt : t<T := by dsimp [T]; linarith [le_max_left t 0]
  refine hcont.congr ?_
  filter_upwards [Iio_mem_nhds htt] with x hx
  change (∫ s in Ioc (0:ℝ) T,S (MZRawDyson.cutTime T s) (f (x-s)))=causalDuhamel S f x
  unfold causalDuhamel
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [] with s
  by_cases hs : s ∈ Ioc (0:ℝ) x
  · have hst : s ∈ Ioc (0:ℝ) T := ⟨hs.1,hs.2.trans hx.le⟩
    simp [hs,hst,MZRawDyson.cutTime,max_eq_left hs.1.le,min_eq_right hst.2]
  · by_cases hsT : s ∈ Ioc (0:ℝ) T
    · have hxs : x-s≤0 := by
        by_contra! hh
        exact hs ⟨hsT.1,by linarith⟩
      simp [hs,hsT,hneg _ hxs]
    · simp [hs,hsT]

end MZFeedbackUnrestricted
