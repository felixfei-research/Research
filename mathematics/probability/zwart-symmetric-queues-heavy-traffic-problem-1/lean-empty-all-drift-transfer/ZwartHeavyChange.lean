import ZwartMarkedPoissonPath
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace ZwartEmpty

variable {Mark : Type*} [Inhabited Mark] [MeasurableSpace Mark]

theorem marked_event_cauchy (T rate ref : ℝ≥0) (hT : 0<T) (hr : 0<ref)
    (κ : Measure Mark) [IsProbabilityMeasure κ] {E : Set (MarkedPath Mark)} (hE : MeasurableSet E) :
    physicalMarkedLaw T rate κ E≤
      (ENNReal.ofReal (Real.exp ((T:ℝ)*((rate:ℝ)-ref)^2/ref)))^(1/2:ℝ)*
      (physicalMarkedLaw T ref κ E)^(1/2:ℝ) := by
  let f := fun p : MarkedPath Mark=> ENNReal.ofReal (physicalLikelihood T rate ref p.1)
  let g := E.indicator (fun _ : MarkedPath Mark=>(1:ℝ≥0∞))
  have hf : Measurable f := (measurable_of_countable (fun n=>ENNReal.ofReal (physicalLikelihood T rate ref n))).comp measurable_fst
  have hg : Measurable g := measurable_const.indicator hE
  have hEq (p : MarkedPath Mark) : (f*g) p=E.indicator f p := by
    by_cases hp : p∈E <;> simp [g,Set.indicator_of_mem,Set.indicator_of_notMem,hp]
  have hG (p : MarkedPath Mark) : g p ^ (2:ℝ)=g p := by
    by_cases hp : p∈E <;> simp [g,Set.indicator_of_mem,Set.indicator_of_notMem,hp,ENNReal.rpow_two]
  have h12 : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  let ν := physicalMarkedLaw T ref κ
  have HH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν h12 hf.aemeasurable hg.aemeasurable
  simp_rw [hEq,hG] at HH
  rw [lintegral_indicator hE] at HH
  unfold g at HH
  rw [lintegral_indicator_const hE,one_mul] at HH
  rw [←marked_path_likelihood T rate ref hT hr κ,withDensity_apply _ hE]
  simpa only [f,ENNReal.rpow_two,ν,physical_likelihood_square T rate ref hT hr κ] using HH

noncomputable def stableReference (mean β₀ : ℝ) (r : ℕ) : ℝ≥0 :=
  Real.toNNReal ((1-β₀/(r:ℝ))/mean)

theorem reference_eventually_positive {m β₀ : ℝ} (hm : 0<m) :
    ∀ᶠ r : ℕ in atTop,0<stableReference m β₀ r := by
  have hIn := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun r : ℕ=>(r:ℝ)⁻¹) atTop (𝓝 0)).const_mul β₀
  have hIn' : Tendsto (fun r : ℕ=>β₀/(r:ℝ)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using hIn
  filter_upwards [hIn'.eventually_lt_const (by norm_num : (0:ℝ)<1)] with r hr
  exact Real.toNNReal_pos.mpr (div_pos (sub_pos.mpr hr) hm)

theorem reference_rate_limit {m β₀ : ℝ} (hm : 0<m) :
    Tendsto (fun r : ℕ=>(stableReference m β₀ r:ℝ)) atTop (𝓝 (1/m)) := by
  have hIn := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop :
    Tendsto (fun r : ℕ=>(r:ℝ)⁻¹) atTop (𝓝 0)).const_mul β₀
  have hIn' : Tendsto (fun r : ℕ=>β₀/(r:ℝ)) atTop (𝓝 0) := by simpa [div_eq_mul_inv] using hIn
  have ht : Tendsto (fun r : ℕ=>(1-β₀/(r:ℝ))/m) atTop (𝓝 (1/m)) := by
    simpa using (tendsto_const_nhds.sub hIn').div_const m (f:=fun r : ℕ=>1-β₀/(r:ℝ))
  apply ht.congr'
  filter_upwards [hIn'.eventually_lt_const (by norm_num : (0:ℝ)<1)] with r hr
  exact (Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hr.le) hm.le)).symm

theorem diffusive_marked_moment_bound
    (rate : ℕ→ℝ≥0) {m β₀ β : ℝ} (hm : 0<m)
    (hHeavy : Tendsto (fun r : ℕ=>(r:ℝ)*(1-(rate r:ℝ)*m)) atTop (𝓝 β))
    (T : ℝ≥0) (hT : 0<T) (κ : Measure Mark) [IsProbabilityMeasure κ] :
    ∃ C : ℝ≥0∞, C≠⊤ ∧ ∀ᶠ r : ℕ in atTop,
      0<T*(r:ℝ≥0)^2 ∧ 0<stableReference m β₀ r ∧
      (∫⁻ p,(ENNReal.ofReal (physicalLikelihood (T*(r:ℝ≥0)^2) (rate r)
        (stableReference m β₀ r) p.1))^2 ∂physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ)≤C := by
  let ref := stableReference m β₀
  have hRef : ∀ᶠ r : ℕ in atTop,0<ref r := reference_eventually_positive hm
  have hRe : Tendsto (fun r : ℕ=>(ref r:ℝ)) atTop (𝓝 (1/m)) := reference_rate_limit hm
  have hHelp : Tendsto (fun r : ℕ=>(β₀-(r:ℝ)*(1-(rate r:ℝ)*m))/m) atTop (𝓝 ((β₀-β)/m)) :=
    (tendsto_const_nhds.sub hHeavy).div_const _
  have hScale : Tendsto (fun r : ℕ=>(r:ℝ)*((rate r:ℝ)-(ref r:ℝ))) atTop (𝓝 ((β₀-β)/m)) := by
    apply hHelp.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ),hRef] with r hr hRefPos
    have hR0 : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
    have hCoef : (0:ℝ)<(1-β₀/(r:ℝ))/m := Real.toNNReal_pos.mp hRefPos
    change _=(r:ℝ)*((rate r:ℝ)-((Real.toNNReal ((1-β₀/(r:ℝ))/m)):ℝ))
    rw [Real.coe_toNNReal _ hCoef.le]
    field_simp [hR0,hm.ne']
    <;> ring
  have hD : Tendsto (fun r : ℕ=>(T:ℝ)*((r:ℝ)*((rate r:ℝ)-(ref r:ℝ)))^2/(ref r:ℝ))
      atTop (𝓝 ((T:ℝ)*((β₀-β)/m)^2/(1/m))) :=
    ((hScale.pow 2).const_mul (T:ℝ)).div hRe (by positivity)
  let Z := Real.exp ((T:ℝ)*((β₀-β)/m)^2/(1/m))+1
  have hb : ∀ᶠ r : ℕ in atTop,
      Real.exp ((T:ℝ)*((r:ℝ)*((rate r:ℝ)-(ref r:ℝ)))^2/(ref r:ℝ)) < Z :=
    (Real.continuous_exp.continuousAt.tendsto.comp hD).eventually_lt_const (by dsimp [Z]; linarith)
  refine ⟨ENNReal.ofReal Z,ENNReal.ofReal_ne_top,?_⟩
  filter_upwards [hb,hRef,eventually_gt_atTop (0:ℕ)] with r hr hRefPos hr0
  have hT' : 0<T*(r:ℝ≥0)^2 := by positivity
  refine ⟨hT',hRefPos,?_⟩
  rw [physical_likelihood_square _ _ _ hT' hRefPos κ]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  simpa only [mul_pow,mul_assoc] using hr.le

theorem transfer_marked_SSC_events
    (rate : ℕ→ℝ≥0) {m β₀ β : ℝ} (hm : 0<m)
    (hHeavy : Tendsto (fun r : ℕ=>(r:ℝ)*(1-(rate r:ℝ)*m)) atTop (𝓝 β))
    (T : ℝ≥0) (hT : 0<T) (κ : Measure Mark) [IsProbabilityMeasure κ]
    (E : ℕ→Set (MarkedPath Mark)) (hMeas : ∀ r,MeasurableSet (E r))
    (h0 : Tendsto (fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ (E r)) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ=>physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ (E r)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hEv⟩ := diffusive_marked_moment_bound rate hm hHeavy T hT κ
  have hBound : ∀ᶠ r : ℕ in atTop,physicalMarkedLaw (T*(r:ℝ≥0)^2) (rate r) κ (E r)≤
      M^(1/2:ℝ)*(physicalMarkedLaw (T*(r:ℝ≥0)^2) (stableReference m β₀ r) κ (E r))^(1/2:ℝ) := by
    filter_upwards [hEv] with r hr
    rcases hr with ⟨ht,hq,hmom⟩
    have he := physical_likelihood_square (T*(r:ℝ≥0)^2) (rate r) (stableReference m β₀ r) ht hq κ
    refine (marked_event_cauchy _ _ _ ht hq κ (hMeas r)).trans ?_
    rw [←he]
    exact mul_le_mul_right' (ENNReal.rpow_le_rpow hmom (by norm_num)) _
  have hInf : (M^(1/2:ℝ))≠(⊤:ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hM
  have hh := (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hInf (by norm_num : (0:ℝ)<1/2)).comp h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _=>bot_le) hBound

end ZwartEmpty
