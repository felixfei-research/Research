import WassersteinHermiteCubicDraft
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def momentAction (p : ℝ) (μ : Measure E) (V : E → E) : ℝ :=
  ∫ x, ‖V x‖ ^ p ∂μ

def dualField (p : ℝ) (V : E → E) (x : E) : E :=
  (‖V x‖ ^ (p-2)) • V x

theorem firstVariation_normPower (p : ℝ) (hp : 1<p) (a b : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ=>‖a+s • b‖^p)
      (p * (‖a+t • b‖ ^ (p-2) * inner ℝ (a+t • b) b)) t := by
  have hlin : HasDerivAt (fun s : ℝ => a+s • b) b t :=
    by simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const b).const_add a
  have hd := (hasFDerivAt_norm_rpow (a+t • b) hp).comp_hasDerivAt t hlin
  simpa only [ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply,mul_assoc,Function.comp_def] using hd

set_option maxHeartbeats 1200000 in
theorem compact_variation_derivative_of_action (p : ℝ) (hp : 2≤p) (μ : Measure E)
    [IsLocallyFiniteMeasure μ] (V W : E → E)
    (hV : Continuous V) (hW : Continuous W) (hK : HasCompactSupport W)
    (hInt : Integrable (fun x=>‖V x‖^p) μ) :
    HasDerivAt (fun t : ℝ=>momentAction p μ (fun x=>V x+t • W x))
      (p*(∫ x, inner ℝ (dualField p V x) (W x) ∂μ)) 0 := by
  let F : ℝ → E → ℝ := fun t x=>‖V x+t • W x‖^p
  let D : ℝ → E → ℝ := fun t x=>p*(‖V x+t • W x‖^(p-2)*inner ℝ (V x+t • W x) (W x))
  have hp' : 1<p := by linarith
  have hp0 : 0≤p-2 := by linarith
  have hFc (t : ℝ) : Continuous (F t) :=
    (hV.add (hW.const_smul t)).norm.rpow_const (fun _ => Or.inr (by linarith))
  have hDc : Continuous (fun x : ℝ × E => D x.1 x.2) := by
    have hv : Continuous (fun x : ℝ × E => V x.2+x.1 • W x.2) :=
      (hV.comp continuous_snd).add (continuous_fst.smul (hW.comp continuous_snd))
    exact continuous_const.mul ((hv.norm.rpow_const (fun _ => Or.inr hp0)).mul
      (hv.inner (hW.comp continuous_snd)))
  have hDc' (t : ℝ) : Continuous (D t) := hDc.comp (continuous_const.prodMk continuous_id)
  let S := tsupport W
  have hComp : IsCompact (Icc (-1:ℝ) 1 ×ˢ S) := isCompact_Icc.prod hK
  obtain ⟨B,hB⟩ := (hComp.image hDc.norm).bddAbove
  let M : ℝ := max 0 B
  have hM : Integrable (S.indicator (fun _ : E=>M)) μ := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const (hK.measure_lt_top (μ:=μ)).ne
  have hDom (x : E) (t : ℝ) (ht : t∈ball 0 1) : ‖D t x‖≤S.indicator (fun _=>M) x := by
    by_cases hs : x∈S
    · rw [indicator_of_mem hs]
      have ht' : t∈Icc (-1:ℝ) 1 := by
        rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at ht
        exact ⟨ht.1.le,ht.2.le⟩
      exact (hB (show ‖D t x‖∈(fun z : ℝ × E => ‖D z.1 z.2‖) '' (Icc (-1:ℝ) 1 ×ˢ S)
        from ⟨(t,x),⟨ht',hs⟩,rfl⟩)).trans (le_max_right _ _)
    · have hz : W x=0 := image_eq_zero_of_notMem_tsupport hs
      simp [D,hz,indicator_of_notMem hs]
  have hD0 : ∀ᵐ x ∂μ, ∀ t∈ball (0:ℝ) 1, HasDerivAt (F · x) (D t x) t :=
    Filter.Eventually.of_forall fun x t _=>firstVariation_normPower p hp' (V x) (W x) t
  have hDer := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (x₀:=0) (μ:=μ)
    (show (0:ℝ)<1 by norm_num) (Filter.Eventually.of_forall fun t=>(hFc t).aestronglyMeasurable)
    (by simpa [F] using hInt) (hDc' 0).aestronglyMeasurable
    (Filter.Eventually.of_forall hDom) hM hD0).2
  have he : (∫ x, D 0 x ∂μ)=p*(∫ x, inner ℝ (dualField p V x) (W x) ∂μ) := by
    simp only [D,zero_smul,add_zero,dualField,inner_smul_left,RCLike.conj_to_real,
      ←integral_const_mul]
  rwa [he] at hDer

theorem compact_variation_stationary (p : ℝ) (hp : 2≤p) (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (V W : E → E) (hV : Continuous V) (hW : Continuous W) (hK : HasCompactSupport W)
    (hInt : Integrable (fun x=>‖V x‖^p) μ)
    (hmin : ∀ t : ℝ, momentAction p μ V≤momentAction p μ (fun x=>V x+t • W x)) :
    (∫ x, inner ℝ (dualField p V x) (W x) ∂μ)=0 := by
  let f := fun t : ℝ=>momentAction p μ (fun x=>V x+t • W x)
  have hM : IsLocalMin f 0 := (show IsMinOn f univ 0 from fun s _ => by simpa [f] using hmin s).isLocalMin
    (isOpen_univ.mem_nhds (mem_univ _))
  have hz := hM.hasDerivAt_eq_zero (compact_variation_derivative_of_action p hp μ V W hV hW hK hInt)
  exact (mul_eq_zero.mp hz).resolve_left (by linarith)

#print axioms compact_variation_stationary
end WassersteinHermite
