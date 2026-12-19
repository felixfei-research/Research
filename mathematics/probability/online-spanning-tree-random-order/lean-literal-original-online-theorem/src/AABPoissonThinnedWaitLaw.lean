import AABPoissonThinnedWaitLaplace
import Mathlib.Probability.Moments.ComplexMGF
open MeasureTheory ProbabilityTheory Set Filter Finset Function SimpleGraph OnlineTreeControl
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical Real Complex
set_option maxHeartbeats 1200000

def geometricElapsedLaw (r q : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (q*(1-q)^k) •
    (Measure.pi (fun _ : Fin (k+1) => expMeasure r)).map (finiteGapSum (k+1))

theorem geometric_wait_mgf_summable {r q s : ℝ} (hr : 0<r) (hq : 0<q) (hq1 : q≤1)
    (hs : s<r*q) :
    Summable (fun k : ℕ => q*(1-q)^k*(r/(r-s))^(k+1)) := by
  have hs' : s<r := hs.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hq1 hr.le])
  have hD := sub_pos.mpr hs'
  let a := r/(r-s)
  have ha : 0<a := div_pos hr hD
  have hG : (1-q)*a<1 := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ hD]
    linarith
  have H : Summable (fun k : ℕ => ((1-q)*a)^k) :=
    summable_geometric_of_norm_lt_one (by
      simpa [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hq1) ha.le)] using hG)
  convert H.mul_left (q*a) using 1
  funext k
  change q*(1-q)^k*a^(k+1) = (q*a)*((1-q)*a)^k
  rw [pow_succ,mul_pow]
  ring

theorem geometricElapsed_mgf_exact {r q s : ℝ} (hr : 0<r) (hq : 0<q) (hq1 : q≤1)
    (hs : s<r*q) :
    Integrable (fun t : ℝ => Real.exp (s*t)) (geometricElapsedLaw r q) ∧
      (∫ t,Real.exp (s*t) ∂geometricElapsedLaw r q) = (r*q)/(r*q-s) := by
  have hs' : s<r := hs.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hq1 hr.le])
  haveI := isProbabilityMeasure_expMeasure hr
  let f (t : ℝ) := Real.exp (s*t)
  have hf : Measurable f := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hx : ∀ t, 0≤f t := fun _ => (Real.exp_pos _).le
  have hi (k : ℕ) : Integrable (f ∘ finiteGapSum (k+1))
      (Measure.pi (fun _ : Fin (k+1) => expMeasure r)) := by
    have H : Integrable (fun x : Fin (k+1) → ℝ => ∏ i, f (x i))
        (Measure.pi (fun _ : Fin (k+1) => expMeasure r)) :=
      Integrable.fintype_prod (μ:=fun _ : Fin (k+1) => expMeasure r)
        (fun _ => (exp_raw_gap_mgf hr hs').1)
    convert H using 1
    funext x
    change Real.exp (s * ∑ i,x i) = ∏ i,Real.exp (s*x i)
    rw [Finset.mul_sum,Real.exp_sum]
  have hLin (k : ℕ) : (∫⁻ t, ENNReal.ofReal (f t)
      ∂(Measure.pi (fun _ : Fin (k+1) => expMeasure r)).map (finiteGapSum (k+1))) =
        ENNReal.ofReal ((r/(r-s))^(k+1)) := by
    change (∫⁻ t, (ENNReal.ofReal ∘ f) t
      ∂(Measure.pi (fun _ : Fin (k+1) => expMeasure r)).map (finiteGapSum (k+1))) = _
    rw [lintegral_map (ENNReal.measurable_ofReal.comp hf) (finiteGapSum_measurable _)]
    change (∫⁻ x : Fin (k+1)→ℝ, ENNReal.ofReal ((f ∘ finiteGapSum (k+1)) x)
      ∂Measure.pi (fun _ => expMeasure r)) = _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi k) (ae_of_all _ fun _ => hx _)]
    exact congrArg ENNReal.ofReal (finite_iid_exponential_gap_sum_mgf (k+1) hr hs')
  have E : (∫⁻ t, ENNReal.ofReal (f t) ∂geometricElapsedLaw r q) =
      ENNReal.ofReal ((r*q)/(r*q-s)) := by
    unfold geometricElapsedLaw
    rw [lintegral_sum_measure]
    have Eterms (k : ℕ) : (∫⁻ t, ENNReal.ofReal (f t) ∂ENNReal.ofReal (q*(1-q)^k) •
          (Measure.pi (fun _ : Fin (k+1) => expMeasure r)).map (finiteGapSum (k+1))) =
        ENNReal.ofReal (q*(1-q)^k*(r/(r-s))^(k+1)) := by
      rw [lintegral_smul_measure,hLin,smul_eq_mul,← ENNReal.ofReal_mul
        (mul_nonneg hq.le (pow_nonneg (sub_nonneg.mpr hq1) _))]
    simp_rw [Eterms]
    have hnn (k : ℕ) : 0 ≤ q*(1-q)^k*(r/(r-s))^(k+1) :=
      mul_nonneg (mul_nonneg hq.le (pow_nonneg (sub_nonneg.mpr hq1) _))
        (pow_nonneg (div_nonneg hr.le (sub_nonneg.mpr hs'.le)) _)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (geometric_wait_mgf_summable hr hq hq1 hs),
      geometric_wait_mgf_series hr hq hq1 hs]
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩,?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hx),E]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hx) hf.aestronglyMeasurable, E]
    exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hr.le hq.le) (sub_nonneg.mpr hs.le))

theorem geometricElapsed_probability {r q : ℝ} (hr : 0<r) (hq : 0<q) (hq1 : q≤1) :
    IsProbabilityMeasure (geometricElapsedLaw r q) := by
  have E := (geometricElapsed_mgf_exact hr hq hq1 (s:=0) (mul_pos hr hq)).1
  have H := (geometricElapsed_mgf_exact hr hq hq1 (s:=0) (mul_pos hr hq)).2
  have hF : Integrable (fun _ : ℝ => (1:ℝ)) (geometricElapsedLaw r q) := by simpa using E
  have hd := (integrable_const_iff.mp hF).resolve_left one_ne_zero
  have h : ((geometricElapsedLaw r q) Set.univ).toReal = 1 := by
    simpa [measureReal_def,div_self (mul_pos hr hq).ne'] using H
  letI := hd
  exact ⟨(ENNReal.toReal_eq_toReal (measure_ne_top _ _) (by simp)).mp (by simpa using h)⟩

theorem geometric_elapsed_is_exponential {r q : ℝ} (hr : 0<r) (hq : 0<q) (hq1 : q≤1) :
    geometricElapsedLaw r q = expMeasure (r*q) := by
  let μ := geometricElapsedLaw r q
  let ν := expMeasure (r*q)
  have hp : 0<r*q := mul_pos hr hq
  letI : IsProbabilityMeasure μ := geometricElapsed_probability hr hq hq1
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hp
  let S : Set ℂ := {z | z.re < r*q}
  have hμ : Set.Iio (r*q) ⊆ integrableExpSet id μ := fun t ht => (geometricElapsed_mgf_exact hr hq hq1 ht).1
  have hν : Set.Iio (r*q) ⊆ integrableExpSet id ν := fun t ht => (exp_raw_gap_mgf hp ht).1
  have hμ' : S ⊆ {z | z.re ∈ interior (integrableExpSet id μ)} := by
    intro z hz
    apply interior_mono hμ
    simpa [S] using hz
  have hν' : S ⊆ {z | z.re ∈ interior (integrableExpSet id ν)} := by
    intro z hz
    apply interior_mono hν
    simpa [S] using hz
  have Hμ : AnalyticOnNhd ℂ (complexMGF id μ) S := analyticOnNhd_complexMGF.mono hμ'
  have Hν : AnalyticOnNhd ℂ (complexMGF id ν) S := analyticOnNhd_complexMGF.mono hν'
  have hc : IsPreconnected S :=
    ((convex_Iio (r*q)).linear_preimage Complex.reLm).isPreconnected
  have eqAt : ∀ t : ℝ, t < r*q → complexMGF id μ t = complexMGF id ν t := by
    intro t ht
    rw [complexMGF_ofReal,complexMGF_ofReal]
    congr 1
    exact (geometricElapsed_mgf_exact hr hq hq1 ht).2.trans (exp_raw_gap_mgf hp ht).2.symm
  have hm : ∀ᶠ t : ℝ in 𝓝 0, t < r*q := Iio_mem_nhds hp
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, complexMGF id μ t = complexMGF id ν t :=
    (hm.filter_mono nhdsWithin_le_nhds).mono eqAt
  have hfre : ∃ᶠ z : ℂ in 𝓝[≠] 0, complexMGF id μ z = complexMGF id ν z := by
    have hnear' := hnear.frequently
    rw [frequently_iff_seq_forall] at hnear' ⊢
    obtain ⟨xs, hx_tendsto, hx_eq⟩ := hnear'
    refine ⟨fun n => (xs n : ℂ), ?_, hx_eq⟩
    rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
    constructor
    · have hx := Complex.continuous_ofReal.continuousAt.tendsto.comp hx_tendsto.1
      simpa using hx
    · simpa using hx_tendsto.2
  have final : Set.EqOn (complexMGF id μ) (complexMGF id ν) S :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq Hμ Hν hc (z₀:=0)
      (by simpa [S] using hp) hfre
  have inner_ne_zero (x : ℝ) (h : x ≠ 0) : bilinFormOfRealInner x ≠ 0 :=
    DFunLike.ne_iff.mpr ⟨x, inner_self_ne_zero.mpr h⟩
  change μ = ν
  apply MeasureTheory.ext_of_integral_char_eq continuous_probChar probChar_ne_one inner_ne_zero continuous_inner
  intro w
  have hx : (w : ℂ) * Complex.I ∈ S := by simpa [S,Complex.mul_re] using hp
  have H := final hx
  simp_rw [complexMGF, id_eq, mul_assoc, mul_comm Complex.I, ← mul_assoc] at H
  simpa only [BoundedContinuousFunction.char_apply, bilinFormOfRealInner_apply_apply,
    RCLike.inner_apply, conj_trivial, probChar_apply, Complex.ofReal_mul] using H

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem actual_first_eligible_elapsed_mark {n : ℕ} (G : SimpleGraph (Fin n))
    (ρ : Measure (CheapPhysicalOffer n)) [IsProbabilityMeasure ρ]
    (hq : 0 < ρ {z | repairOfferEligible G z})
    {r : ℝ} (hr : 0<r) (B : Set (CheapPhysicalOffer n)) (hB : MeasurableSet B)
    (A : Set ℝ) (hA : MeasurableSet A) :
    let q := (ρ {z | repairOfferEligible G z}).toReal
    ((rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => ρ))
      {p | ∃ k, finiteGapSum (k+1) (arrivalPrefix (k+1) p.1) ∈ A ∧
        repairFirstEligibleAt G k p.2 ∧ p.2 k∈B} =
      expMeasure (r*q) A * (normPoissonMeasure (ρ.restrict {z | repairOfferEligible G z})) B := by
  intro q
  let E : Set (CheapPhysicalOffer n) := {z | repairOfferEligible G z}
  have hE : MeasurableSet E :=
    (MeasurableSpace.measurableSet_top (s:={e : CompleteEdge n |
      ¬G.Reachable e.val.1 e.val.2})).preimage (measurable_fst.comp measurable_snd)
  have hqt : ρ E ≠ ⊤ := measure_ne_top _ _
  have hq0 : 0<q := (ENNReal.toReal_pos_iff).mpr ⟨hq, hqt.lt_top⟩
  have hq1 : q≤1 := by
    change (ρ E).toReal ≤ 1
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (by simpa using (measure_mono (Set.subset_univ E) : ρ E ≤ ρ Set.univ))
  let P := (rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => ρ)
  let S (k : ℕ) : Set ((ℕ → ℝ) × (ℕ → CheapPhysicalOffer n)) :=
    {p | finiteGapSum (k+1) (arrivalPrefix (k+1) p.1) ∈ A ∧
        repairFirstEligibleAt G k p.2 ∧ p.2 k∈B}
  have hx (k : ℕ) : MeasurableSet {p : ℕ→CheapPhysicalOffer n | repairFirstEligibleAt G k p} :=
    (measurable_iff_comap_le.mp (arrivalPrefix_measurable (X:=CheapPhysicalOffer n) (k+1))) _
      (repairFirstEligibleAt_prefix G k)
  have hm (k : ℕ) : MeasurableSet (S k) := by
    change MeasurableSet ((((finiteGapSum (k+1)) ∘ arrivalPrefix (k+1)) ⁻¹' A) ×ˢ
      ({p | repairFirstEligibleAt G k p} ∩ (fun p => p k) ⁻¹' B))
    exact (((finiteGapSum_measurable _).comp (arrivalPrefix_measurable _)) hA).prod
      ((hx k).inter ((measurable_pi_apply k) hB))
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hi hj
    have HI : repairFirstEligibleAt G i p.2 := hi.2.1
    have HJ : repairFirstEligibleAt G j p.2 := hj.2.1
    rcases lt_or_gt_of_ne hij with h | h
    · exact (HJ.2 i h) HI.1
    · exact (HI.2 j h) HJ.1
  have HE : {p | ∃ k, finiteGapSum (k+1) (arrivalPrefix (k+1) p.1) ∈ A ∧
        repairFirstEligibleAt G k p.2 ∧ p.2 k∈B} = ⋃ k,S k := by ext p; simp [S]
  have Hq : ENNReal.ofReal q = ρ E := ENNReal.ofReal_toReal hqt
  have Hqc : ρ Eᶜ = ENNReal.ofReal (1-q) := by
    rw [measure_compl hE hqt,measure_univ,← ENNReal.ofReal_one, ← Hq, ← ENNReal.ofReal_sub 1 hq0.le]
  have HG : (expMeasure (r*q)) A = ∑' k : ℕ, ENNReal.ofReal (q*(1-q)^k) *
      ((Measure.pi fun _ : Fin (k+1) => expMeasure r).map (finiteGapSum (k+1))) A := by
    rw [← geometric_elapsed_is_exponential hr hq0 hq1, geometricElapsedLaw, Measure.sum_apply _ hA]
    simp only [Measure.smul_apply,smul_eq_mul]
  rw [HE,measure_iUnion hd hm,HG,normPoissonMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply_univ,Measure.restrict_apply hB,← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro k
  rw [repair_first_eligible_elapsed_mark_slice G ρ k hr B hB A hA]
  change ((Measure.pi fun _ : Fin (k+1) => expMeasure r).map (finiteGapSum (k+1))) A *
    ((ρ Eᶜ)^k * ρ (E∩B)) = ENNReal.ofReal (q*(1-q)^k) *
    ((Measure.pi fun _ : Fin (k+1) => expMeasure r).map (finiteGapSum (k+1))) A * ((ρ E)⁻¹ * ρ (B∩E))
  rw [Set.inter_comm B E,ENNReal.ofReal_mul hq0.le,ENNReal.ofReal_pow (sub_nonneg.mpr hq1),Hq,← Hqc]
  let a := ((Measure.pi fun _ : Fin (k+1) => expMeasure r).map (finiteGapSum (k+1))) A
  change a * ((ρ Eᶜ)^k * ρ (E∩B)) =
      ρ E * (ρ Eᶜ)^k * a * ((ρ E)⁻¹ * ρ (E∩B))
  rw [show ρ E * (ρ Eᶜ)^k * a * ((ρ E)⁻¹ * ρ (E∩B)) =
    (ρ E * (ρ E)⁻¹) * (a * ((ρ Eᶜ)^k * ρ (E∩B))) by ac_rfl,
    ENNReal.mul_inv_cancel hq.ne' hqt,one_mul]

#print axioms actual_first_eligible_elapsed_mark
#print axioms geometric_elapsed_is_exponential
#print axioms geometricElapsed_mgf_exact
end AABFluid
