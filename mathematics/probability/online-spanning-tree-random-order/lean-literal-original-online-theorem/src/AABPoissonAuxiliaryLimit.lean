import AABPoissonAuxiliaryExpected
import AABActualFluidLimit
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1200000
attribute [local irreducible] poissonVirtualNoise poissonThresholdPolicy continuousValue
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def poissonAuxLaw (n : ℕ) (h M : ℝ) : Measure (PoissonRectangleSample (CheapPhysicalOffer n)) :=
  poissonRectangleLaw (cheapPoissonRate n h M) (cheapPhysicalClockFirstLaw n h M)

theorem poissonAuxLaw_probability {n : ℕ} (hn : 2≤n) {h M : ℝ} (hh : 0<h) (hM : 0<M) :
    IsProbabilityMeasure (poissonAuxLaw n h M) := by
  haveI := cheapPhysicalClockFirstLaw_probability hn hh hM
  exact poissonRectangleLaw_probability _ _

def poissonAuxBad {n : ℕ} (K : ℕ) (h M : ℝ) (D : PoissonVirtualRule n) (ε : ℝ) :
    Set (PoissonRectangleSample (CheapPhysicalOffer n)) :=
  ⋃ i : Fin K,{s | ∃ t∈Icc 0 h, ε<‖poissonVirtualNoise h M D i s t‖}

def poissonAuxBadBound (n K : ℕ) (h M ε : ℝ) : ℝ := (K:ℝ)*((2*h*M/n)/ε^2)

theorem poissonAuxBad_le {n K : ℕ} (hn : 2≤n) (hK : 1≤K) {h M : ℝ} (hh : 0<h) (hM : 0<M)
    (D : PoissonVirtualRule n) (hD : TapeMeasurablePoissonRule D) {ε : ℝ} (hε : 0<ε) :
    (poissonAuxLaw n h M).real (poissonAuxBad K h M D ε)≤poissonAuxBadBound n K h M ε := by
  let m := poissonAuxLaw n h M
  haveI : IsProbabilityMeasure m := poissonAuxLaw_probability hn hh hM
  let E (i : Fin K) : Set (PoissonRectangleSample (CheapPhysicalOffer n)) :=
    {s | ∃ t∈Icc 0 h, ε<‖poissonVirtualNoise h M D i s t‖}
  have hE (i : Fin K) : m.real (E i)≤(2*h*M/n)/ε^2 := by
    have H := actualPoissonVirtual_measurable_rule_uniform_error hn hK hh hM D hD i hε
    change ENNReal.ofReal (ε^2)*m (E i)≤ENNReal.ofReal (2*h*M/n) at H
    have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg ε),
      ENNReal.toReal_ofReal (by positivity : 0≤2*h*M/(n:ℝ))] at H'
    exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa [Measure.real,mul_comm] using H')
  unfold poissonAuxBad poissonAuxBadBound
  exact (measureReal_iUnion_fintype_le E).trans (by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hE i)))

theorem poissonAuxFluxValue_integrable {n : ℕ} (hn : 2≤n) (K : ℕ) {h M A : ℝ}
    (hh : 0<h) (hM : 0<M) (hA : 0≤A) (D : PoissonVirtualRule n) (hD : TapeMeasurablePoissonRule D) :
    Integrable (poissonAuxFluxValue K h M A D) (poissonAuxLaw n h M) := by
  haveI := poissonAuxLaw_probability hn hh hM
  refine Integrable.of_bound (poissonAuxFluxValue_measurable K hh.le D hD).aestronglyMeasurable (h*M^2+A)
    (ae_of_all _ (fun s => ?_))
  obtain ⟨h0,h1⟩ := poissonAuxFluxValue_bounds K (by omega : 0<n) hh.le hM.le hA D s
  simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1

def poissonAuxExpected {n : ℕ} (K : ℕ) (h M A : ℝ) (D : PoissonVirtualRule n) : ℝ :=
  ∫ s,genuinePoissonAuxCost K h M A D s ∂poissonAuxLaw n h M

theorem poissonAux_expected_lower (K : ℕ) (hK : 1≤K) {h M A : ℝ}
    (hh : 0<h) (hM : 0<M) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ {n : ℕ} (hn : 2≤n) (D : PoissonVirtualRule n) (hD : TapeMeasurablePoissonRule D)
      {ε : ℝ} (hε : 0<ε),
      continuousValue K h M A ≤ poissonAuxExpected K h M A D + A/n +
        C*(ε+1/(n:ℝ)) + max (continuousValue K h M A) 0 * poissonAuxBadBound n K h M ε := by
  obtain ⟨C,hC,H⟩ := poissonAux_pathwise_lower K hK hh hM hA
  refine ⟨C,hC,?_⟩
  intro n hn D hD ε hε
  let m := poissonAuxLaw n h M
  haveI : IsProbabilityMeasure m := poissonAuxLaw_probability hn hh hM
  let J := continuousValue K h M A
  let R := C*(ε+1/(n:ℝ))
  have hR : 0≤R := by unfold R; positivity
  let Bad := poissonAuxBad K h M D ε
  let S := toMeasurable m Bad
  have hS : MeasurableSet S := measurableSet_toMeasurable ..
  let f := poissonAuxFluxValue K h M A D
  let g := S.indicator (fun _ => max J 0)
  have hiF := poissonAuxFluxValue_integrable hn K hh hM hA D hD
  have hiG : Integrable g m := (integrable_const _).indicator hS
  have hdom (s) : J≤f s+R+g s := by
    by_cases hs : s∈S
    · have hf := (poissonAuxFluxValue_bounds K (by omega : 0<n) hh.le hM.le hA D s).1
      rw [show g s=max J 0 from Set.indicator_of_mem hs _]
      linarith only [hf,hR,le_max_left J 0]
    · have hnoise (t) (ht : t∈Icc 0 h) (i : Fin K) : ‖poissonVirtualNoise h M D i s t‖≤ε :=
        le_of_not_gt (fun h => hs (subset_toMeasurable m Bad (mem_iUnion.mpr ⟨i,t,ht,h⟩)))
      rw [show g s=0 from Set.indicator_of_notMem hs _ ,add_zero]
      exact H hn D hD s hε.le hnoise
  have hi := integral_mono (integrable_const (μ:=m) J) ((hiF.add (integrable_const R)).add hiG) hdom
  change (∫ s,J ∂m)≤∫ s,(f s+R)+g s ∂m at hi
  have hIf : Integrable (fun s => f s+R) m := hiF.add (integrable_const R)
  rw [integral_add hIf hiG,integral_add hiF (integrable_const R)] at hi
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hi
  have hg : (∫ s,g s ∂m)≤max J 0*poissonAuxBadBound n K h M ε := by
    unfold g
    rw [integral_indicator hS,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
    have hU : (m S).toReal≤poissonAuxBadBound n K h M ε := by
      rw [show m S=m Bad from measure_toMeasurable ..]
      exact poissonAuxBad_le hn hK hh hM D hD hε
    exact (mul_le_mul_of_nonneg_right hU (le_max_right _ _)).trans_eq (mul_comm _ _)
  have hgap := (neg_le_abs _).trans
    (poissonAuxFluxValue_expectation_error hn K hK hh hM hA D hD)
  change -((poissonAuxExpected K h M A D)-(∫ s,f s ∂m))≤A/n at hgap
  linarith only [hi,hg,hgap]

theorem poissonAux_threshold_expected_upper (K : ℕ) (hK : 1≤K) {h M A : ℝ}
    (hh : 0<h) (hM : 0<M) (hA : 0≤A) :
    ∃ C : ℝ, 0≤C ∧ ∀ {n : ℕ} (hn : 2≤n) (c : ℝ→Rates K) (hc : isControl M c)
      (z : ℝ→State K) (hz : Solution h c z) {ε : ℝ} (hε : 0<ε),
      poissonAuxExpected K h M A (poissonThresholdPolicy (n:=n) (fun j t => c t j)) ≤
        actualCost h A c z + C*(ε+1/(n:ℝ)) +
          (h*M^2+A+|actualCost h A c z|)*poissonAuxBadBound n K h M ε + A/n := by
  obtain ⟨C,hC,H⟩ := poissonAux_threshold_pathwise_upper K hK hh hM hA
  refine ⟨C,hC,?_⟩
  intro n hn c hc z hz ε hε
  let D := poissonThresholdPolicy (n:=n) (fun j t => c t j)
  have hD : TapeMeasurablePoissonRule D := poissonThresholdPolicy_measurable (n:=n) _
    (fun j => (measurable_pi_apply j).comp hc.1)
  let m := poissonAuxLaw n h M
  haveI : IsProbabilityMeasure m := poissonAuxLaw_probability hn hh hM
  let J := actualCost h A c z
  let R := C*(ε+1/(n:ℝ))
  let B := h*M^2+A+|J|
  have hB : 0≤B := by dsimp [B]; positivity
  have hR : 0≤R := by unfold R; positivity
  let Bad := poissonAuxBad K h M D ε
  let S := toMeasurable m Bad
  have hS : MeasurableSet S := measurableSet_toMeasurable ..
  let f := poissonAuxFluxValue K h M A D
  let g := S.indicator (fun _ => B)
  have hiF := poissonAuxFluxValue_integrable hn K hh hM hA D hD
  have hiG : Integrable g m := (integrable_const _).indicator hS
  have hdom (s) : f s≤J+R+g s := by
    by_cases hs : s∈S
    · have hf := (poissonAuxFluxValue_bounds K (by omega : 0<n) hh.le hM.le hA D s).2
      rw [show g s=B from Set.indicator_of_mem hs _]
      unfold B
      linarith only [hf,hR,neg_le_abs J]
    · have hnoise (t) (ht : t∈Icc 0 h) (i : Fin K) : ‖poissonVirtualNoise h M D i s t‖≤ε :=
        le_of_not_gt (fun h => hs (subset_toMeasurable m Bad (mem_iUnion.mpr ⟨i,t,ht,h⟩)))
      rw [show g s=0 from Set.indicator_of_notMem hs _ ,add_zero]
      exact H hn c hc z hz s hε.le hnoise
  have hi := integral_mono hiF ((integrable_const (μ:=m) (J+R)).add hiG) hdom
  change (∫ s,f s ∂m)≤∫ s,(J+R)+g s ∂m at hi
  rw [integral_add (integrable_const (J+R)) hiG] at hi
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at hi
  have hg : (∫ s,g s ∂m)≤B*poissonAuxBadBound n K h M ε := by
    unfold g
    rw [integral_indicator hS,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
    have hU : (m S).toReal≤poissonAuxBadBound n K h M ε := by
      rw [show m S=m Bad from measure_toMeasurable ..]
      exact poissonAuxBad_le hn hK hh hM D hD hε
    exact (mul_le_mul_of_nonneg_right hU hB).trans_eq (mul_comm _ _)
  have hgap := (le_abs_self _).trans
    (poissonAuxFluxValue_expectation_error hn K hK hh hM hA D hD)
  change (poissonAuxExpected K h M A D)-(∫ s,f s ∂m)≤A/n at hgap
  change poissonAuxExpected K h M A D ≤ J+R+B*poissonAuxBadBound n K h M ε+A/n
  linarith only [hi,hg,hgap]

def genuinePoissonAuxCosts (K n : ℕ) (h M A : ℝ) : Set ℝ :=
  {v | ∃ D : PoissonVirtualRule n, TapeMeasurablePoissonRule D ∧ v=poissonAuxExpected K h M A D}

def genuinePoissonAuxValue (K n : ℕ) (h M A : ℝ) : ℝ :=
  sInf (genuinePoissonAuxCosts K n h M A)

theorem genuinePoissonAuxCosts_valid {n : ℕ} (hn : 2≤n) (K : ℕ) (hK : 1≤K)
    {h M A : ℝ} (hh : 0<h) (hM : 0<M) (hA : 0≤A) :
    (genuinePoissonAuxCosts K n h M A).Nonempty ∧ BddBelow (genuinePoissonAuxCosts K n h M A) := by
  let D : PoissonVirtualRule n := fun _ _ _ => false
  refine ⟨⟨_,D,fun _ _ => measurable_const,rfl⟩,⟨-(A/n),?_⟩⟩
  rintro v ⟨D',hD',rfl⟩
  have hl : 0≤∫ s,poissonAuxFluxValue K h M A D' s ∂poissonAuxLaw n h M :=
    integral_nonneg (fun s => (poissonAuxFluxValue_bounds K (by omega : 0<n) hh.le hM.le hA D' s).1)
  have hg := (neg_le_abs _).trans (poissonAuxFluxValue_expectation_error hn K hK hh hM hA D' hD')
  change -((poissonAuxExpected K h M A D')-(∫ s,poissonAuxFluxValue K h M A D' s ∂poissonAuxLaw n h M))≤A/n at hg
  linarith only [hl,hg]

theorem poissonAuxBadBound_tendsto_zero (K : ℕ) (h M ε : ℝ) :
    Tendsto (fun n : ℕ => poissonAuxBadBound n K h M ε) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n : ℕ => (2*h*M)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  simpa [poissonAuxBadBound] using (H.div_const (ε^2)).const_mul (K:ℝ)

/-- §3: original Poisson virtual priced control value tends to the same continuous value. -/
theorem genuine_poisson_auxiliary_value_limit (K : ℕ) (hK : 1≤K)
    {h M A : ℝ} (hh : 0<h) (hM : 0<M) (hA : 0≤A) :
    Tendsto (fun n : ℕ => genuinePoissonAuxValue K n h M A) atTop (𝓝 (continuousValue K h M A)) := by
  obtain ⟨CL,hCL,hL⟩ := poissonAux_expected_lower K hK hh hM hA
  obtain ⟨CU,hCU,hU⟩ := poissonAux_threshold_expected_upper K hK hh hM hA
  let J := continuousValue K h M A
  let G (n : ℕ) := genuinePoissonAuxValue K n h M A
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε := η/(4*(CL+CU+1))
  have hε : 0<ε := by unfold ε; positivity
  have heL : CL*ε ≤ η/4 := by
    have hp : 0<4*(CL+CU+1) := by positivity
    unfold ε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg hCU hη.le,hη]
  have heU : CU*ε ≤ η/4 := by
    have hp : 0<4*(CL+CU+1) := by positivity
    unfold ε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg hCL hη.le,hη]
  have hNE := (continuousCosts_valid K hh.le hM.le hA).1
  have hltJ : sInf (continuousCosts K h M A)<J+η/4 := by
    unfold J
    rw [continuousValue]
    linarith
  obtain ⟨j,⟨c,z,hc,hz,rfl⟩,hj⟩ := exists_lt_of_csInf_lt hNE hltJ
  let B := h*M^2+A+|actualCost h A c z|
  let l (n : ℕ) := CL/(n:ℝ)+max J 0*poissonAuxBadBound n K h M ε+A/n
  let r (n : ℕ) := CU/(n:ℝ)+B*poissonAuxBadBound n K h M ε+A/n
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hCLdiv : Tendsto (fun n : ℕ => CL/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hCUdiv : Tendsto (fun n : ℕ => CU/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hAdiv : Tendsto (fun n : ℕ => A/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hb := poissonAuxBadBound_tendsto_zero K h M ε
  have hlt : Tendsto l atTop (𝓝 0) := by
    simpa [l] using (hCLdiv.add (hb.const_mul (max J 0))).add hAdiv
  have hrt : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (hCUdiv.add (hb.const_mul B)).add hAdiv
  filter_upwards [eventually_ge_atTop (2:ℕ),hlt.eventually_lt_const (show 0<η/4 by positivity),
    hrt.eventually_lt_const (show 0<η/4 by positivity)] with n hn0 hln hrn
  obtain ⟨hNe,hBb⟩ := genuinePoissonAuxCosts_valid hn0 K hK hh hM hA
  have hlo : J-CL*ε-l n ≤ G n := by
    apply le_csInf hNe
    rintro v ⟨D,hD,rfl⟩
    have H := hL hn0 D hD hε
    change J≤poissonAuxExpected K h M A D+A/n+CL*(ε+1/(n:ℝ))+
      max J 0*poissonAuxBadBound n K h M ε at H
    simp only [l,div_eq_mul_inv] at H ⊢
    linarith only [H]
  let D := poissonThresholdPolicy (n:=n) (fun a t => c t a)
  have hD : TapeMeasurablePoissonRule D := poissonThresholdPolicy_measurable (n:=n) _
    (fun j => (measurable_pi_apply j).comp hc.1)
  have hG : G n≤poissonAuxExpected K h M A D := csInf_le hBb ⟨D,hD,rfl⟩
  have H := hU hn0 c hc z hz hε
  change poissonAuxExpected K h M A D ≤ actualCost h A c z +
    CU*(ε+1/(n:ℝ))+ B*poissonAuxBadBound n K h M ε+A/n at H
  have hhi : G n ≤ actualCost h A c z + CU*ε + r n := by
    simp only [r,div_eq_mul_inv] at H ⊢
    linarith only [H,hG]
  change dist (G n) J<η
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hlo,heL,hln,hη],by linarith only [hhi,heU,hrn,hj,hη]⟩

#print axioms genuine_poisson_auxiliary_value_limit
#print axioms poissonAux_expected_lower
#print axioms poissonAux_threshold_expected_upper
end AABFluid
