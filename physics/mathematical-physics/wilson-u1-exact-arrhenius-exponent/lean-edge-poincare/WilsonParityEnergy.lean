import WilsonParityMass
import WilsonParitySymmetry

noncomputable section
namespace WilsonUpper
open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology ProbabilityTheory

theorem repGibbs_probability (n : ℕ) (β : ℝ) (hβ : 0≤β) :
    IsProbabilityMeasure (wilsonQuotientLaw (plaqueCount n) β) := by
  obtain ⟨M,L,U⟩ := quotientTilt_bounds (plaqueCount n) β hβ
  exact tiltedLaw_isProbability _ _ ⟨measurable_subtype_coe.comp M,Real.exp β,
    fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact U x⟩
    _ (Real.exp_pos _) L

theorem edgeGibbs_probability (n : ℕ) (hn : 0<n) (β : ℝ) (hβ : 0≤β) :
    IsProbabilityMeasure (actualWilsonEdgeLaw n β) := by
  haveI := repGibbs_probability n β hβ
  have R := (actual_Wilson_representative_pushforward n β hβ).measure_preimage
    (MeasurableSet.univ (α := QuotientCoordinate n → CircleAngle)).nullMeasurableSet
  have E := (actual_Wilson_edge_pushforward n hn β).measure_preimage
    (MeasurableSet.univ (α := QuotientCoordinate n → CircleAngle)).nullMeasurableSet
  exact ⟨by simpa using E.trans R.symm⟩

def angleBand (d : ℝ) : Set CircleAngle :=
  {θ | Real.cos (Real.pi-2*d) ≥ circleCos θ}ᶜᶜ

theorem angleBand_measurable (d : ℝ) : MeasurableSet (angleBand d) := by
  unfold angleBand
  exact (isClosed_le circleCos_cont continuous_const).measurableSet.compl.compl

theorem angleBand_iff (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi) (x : CircleAngle) :
    x ∈ angleBand d ↔ Real.pi-2*d ≤ |principalAngle x| := by
  have hr : 0 ≤ Real.pi-2*d := by linarith
  have hR : Real.pi-2*d ≤ Real.pi := by linarith
  have H := principalAngle_mem x
  have hX : |principalAngle x| ≤ Real.pi := abs_le.mpr ⟨H.1.le,H.2⟩
  simp only [angleBand,compl_compl,mem_setOf_eq]
  have J := Real.strictAntiOn_cos.le_iff_ge ⟨abs_nonneg _,hX⟩
    (show Real.pi-2*d ∈ Icc (0:ℝ) Real.pi from ⟨hr,hR⟩)
  simpa only [Real.cos_abs,← circleCos_coe (principalAngle x),principalAngle_coe] using J

theorem edgeBand_mass_equal (n : ℕ) (hn : 0<n) (β d : ℝ) (p q : Vertex n) :
    actualWilsonEdgeLaw n β {x | edgeCurl x p ∈ angleBand d} =
      actualWilsonEdgeLaw n β {x | edgeCurl x q ∈ angleBand d} := by
  let u := p-q
  have H := edgeShift_Gibbs n hn β u
  have HC : Continuous (fun a : Edge n → CircleAngle => edgeCurl a q) := by
    unfold edgeCurl horizontal vertical
    fun_prop
  have B := H.measure_preimage (HC.measurable (angleBand_measurable d)).nullMeasurableSet
  have E : (fun a : Edge n → CircleAngle => a ∘ edgeShift u) ⁻¹' {x | edgeCurl x q ∈ angleBand d} =
      {x | edgeCurl x p ∈ angleBand d} := by
    ext a
    simp only [mem_preimage,mem_setOf_eq,shift_curl n hn]
    have J : vertexShift u q = p := by change q+(p-q)=p; abel
    rw [J]
  change actualWilsonEdgeLaw n β ((fun a : Edge n → CircleAngle => a ∘ edgeShift u) ⁻¹'
    {x | edgeCurl x q ∈ angleBand d}) = _ at B
  rwa [E] at B

theorem product_rep_exactBand (n : ℕ) (β d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi)
    (i : Fin (plaqueCount n)) :
    let j : independentPlaquette n := (Fintype.equivFin (independentPlaquette n)).symm i
    (angleProduct (quotientTemperature (plaqueCount n) β))
      {x | circleRep n x (.inl j) ∈ angleBand d} =
      angleLaw β {x | Real.pi-2*d ≤ |x|} := by
  dsimp only
  let m := plaqueCount n
  let b := quotientTemperature m β
  let μ := angleProduct b
  letI (j : Fin (m+2)) : IsProbabilityMeasure (angleLaw (b j)) := angleLaw_isProbability _
  let c := Fin.castAdd 2 i
  have he := measurePreserving_eval (μ := fun j => angleLaw (b j)) c
  have hBB : MeasurableSet {x : ℝ | (x : CircleAngle) ∈ angleBand d} :=
    (show Continuous ((↑) : ℝ → CircleAngle) from continuous_quotient_mk').measurable (angleBand_measurable d)
  have V := he.measure_preimage hBB.nullMeasurableSet
  have B : b c = β := if_pos i.isLt
  rw [B] at V
  change μ {x | circleRep n x (.inl _ ) ∈ angleBand d} = _
  simp_rw [circleRep_left]
  exact V.trans (by
    have hSupport : ∀ᵐ x ∂angleLaw β, x ∈ Ioc (-Real.pi) Real.pi := by
      unfold angleLaw
      exact Measure.ae_smul_measure ((ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (-Real.pi) Real.pi))).filter_mono
        ((withDensity_absolutelyContinuous _ _).ae_le)) _
    apply measure_congr
    filter_upwards [hSupport] with x hx
    change ((x : CircleAngle) ∈ angleBand d) = (Real.pi-2*d ≤ |x|)
    simp only [angleBand_iff _ hd hp,principalAngle_of_rep x hx])

#print axioms edgeBand_mass_equal
#print axioms product_rep_exactBand
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory Filter ProbabilityTheory WilsonTorus
open scoped BigOperators ENNReal Topology ProbabilityTheory

theorem actual_edge_band_upper (n : ℕ) (hn : 0<n) (β d a : ℝ)
    (hβ : 0≤β) (hd : 0<d) (hp : 2*d<Real.pi) (ha : 0<a) (haP : a≤Real.pi)
    (p : Vertex n) :
    (actualWilsonEdgeLaw n β).real {x | edgeCurl x p ∈ angleBand d} ≤
    (tiltZ (angleProduct (quotientTemperature (plaqueCount n) β))
      (quotientTilt (plaqueCount n) β))⁻¹ * Real.exp β *
      ((2*Real.pi)*Real.exp (-2*β+β*(2*d)^2/2) / (a * Real.exp (-β*a^2/2))) := by
  let p₁ : independentPlaquette n := ⟨(⟨1,by omega⟩,0),by
    intro E
    have Q := congrArg (fun p : Vertex n => p.1.val) E
    exact Nat.one_ne_zero Q⟩
  let i := Fintype.equivFin (independentPlaquette n) p₁
  let T : Set (QuotientCoordinate n → CircleAngle) := {q | q (.inl p₁) ∈ angleBand d}
  have hT : MeasurableSet T := measurable_pi_apply _ (angleBand_measurable _)
  have H₁ := (actual_Wilson_edge_pushforward n hn β).measure_preimage hT.nullMeasurableSet
  have H₂ := (actual_Wilson_representative_pushforward n β hβ).measure_preimage hT.nullMeasurableSet
  let S := circleRep n ⁻¹' T
  let m := plaqueCount n
  let b := quotientTemperature m β
  let μ := angleProduct b
  let R := wilsonQuotientLaw m β
  have H : (actualWilsonEdgeLaw n β).real {x | edgeCurl x p ∈ angleBand d} = R.real S := by
    unfold Measure.real
    rw [edgeBand_mass_equal n hn β d p p₁.val]
    exact congrArg ENNReal.toReal (H₁.trans H₂.symm)
  have hb (j : Fin (m+2)) : 0≤ b j := by unfold b quotientTemperature; split <;> simp [hβ]
  have hS : MeasurableSet S := (circleRep_preserving n).measurable hT
  have hμ : μ.real S = (angleLaw β).real {x | Real.pi-2*d ≤ |x|} := by
    dsimp [Measure.real]
    have E := product_rep_exactBand n β d hd hp i
    dsimp only at E
    have eq : (Fintype.equivFin (independentPlaquette n)).symm i = p₁ :=
      (Fintype.equivFin (independentPlaquette n)).symm_apply_apply p₁
    rw [eq] at E
    exact congrArg ENNReal.toReal E
  obtain ⟨hM,hL,hU⟩ := quotientTilt_bounds m β hβ
  have Hw : BoundedMeasurable (fun x => (quotientTilt m β x : ℝ)) :=
    ⟨measurable_subtype_coe.comp hM, Real.exp β, fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact hU x⟩
  have hW := tiltZ_pos μ Hw _ (Real.exp_pos _) hL
  rw [H]
  change (tiltedLaw μ (quotientTilt m β)).real S ≤ _
  rw [tilted_event_integral μ _ hM _ (Real.exp_pos _) hL _ hU S hS]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hW.le)
  have J := setIntegral_mono_on ((Hw.integrable μ).integrableOn)
    (integrable_const (Real.exp β)) hS (fun x _ => hU x)
  simp only [integral_const,Measure.restrict_apply MeasurableSet.univ,Measure.real,Set.univ_inter,
    smul_eq_mul] at J
  apply J.trans
  change μ.real S * Real.exp β ≤ _
  rw [hμ,mul_comm _ (Real.exp β)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact angleLaw_event_bound β a _ hβ ha haP _ (isClosed_le continuous_const continuous_abs).measurableSet
    (Real.exp_pos _).le (fun x hx =>
      centeredWeight_cut_band β (2*d) x hβ (by positivity)
        (abs_le.mpr ⟨hx.2.1.le,hx.2.2⟩) hx.1)

#print axioms actual_edge_band_upper
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory Filter ProbabilityTheory WilsonTorus
open scoped BigOperators ENNReal Topology ProbabilityTheory

/-- The squared gradient of the actual compact observable is charged only to
the union of actual plaquette branch-cut bands. -/
theorem actual_parity_energy (n : ℕ) (hn : 0<n) (β d a : ℝ)
    (hβ : 0≤β) (hd : 0<d) (hp : 2*d<Real.pi) (ha : 0<a) (haP : a≤Real.pi)
    (B : ℝ) (hB : 0≤B)
    (hBd : ∀ x ∈ Icc (-Real.pi) Real.pi, |deriv (cutoff d hd hp) x| ≤ B) :
    ∃ G : (Edge n → CircleAngle) → EDeriv n, Continuous G ∧
      (∀ x, G (circleEdges x) = fderiv ℝ (edgeFn (parityObservable n d hd hp)) x) ∧
      (∫ x, ∑ j : Edge n, (G x (Pi.single j 1))^2 ∂actualWilsonEdgeLaw n β) ≤
      (2*(area n : ℝ)^2*(4*B*(area n : ℝ))^2) *
      ((tiltZ (angleProduct (quotientTemperature (plaqueCount n) β))
        (quotientTilt (plaqueCount n) β))⁻¹ * Real.exp β *
        ((2*Real.pi)*Real.exp (-2*β+β*(2*d)^2/2) / (a * Real.exp (-β*a^2/2)))) := by
  let f := parityObservable n d hd hp
  let μ := actualWilsonEdgeLaw n β
  haveI := edgeGibbs_probability n hn β hβ
  have Hs : ContDiff ℝ 1 (edgeFn f) := (parityObservable_chart_smooth n d hd hp).of_le (by norm_num)
  obtain ⟨G,hG,hGe,_⟩ := actual_Wilson_edge_poincare_area n hn β hβ f
    (parityObservable_continuous n d hd hp) (parityObservable_gauge n d hd hp) Hs
  have hD := parityObservable_directional_estimate n d hd hp B hB hBd
  refine ⟨G,hG,hGe,?_⟩
  let S (p : Vertex n) := {x : Edge n → CircleAngle | edgeCurl x p ∈ angleBand d}
  let U := ⋃ p, S p
  have hS (p : Vertex n) : MeasurableSet (S p) := by
    have C : Continuous (fun x : Edge n → CircleAngle => edgeCurl x p) := by
      unfold edgeCurl horizontal vertical
      fun_prop
    exact C.measurable (angleBand_measurable d)
  have hU : MeasurableSet U := MeasurableSet.iUnion hS
  let A := 4*B*(area n : ℝ)
  have hA : 0≤A := by positivity
  have hdA (x : Edge n → CircleAngle) (j : Edge n) :
      (G x (Pi.single j 1))^2 ≤ U.indicator (fun _ => A^2) x := by
    obtain ⟨y,rfl⟩ := circleEdges_surjective n x
    have H := hD y j
    rw [hGe]
    by_cases Q : ∃ p : Vertex n, Real.pi-2*d ≤ |principalAngle (edgeCurl (circleEdges y) p)|
    · rw [if_pos Q] at H
      have hu : circleEdges y ∈ U := by
        obtain ⟨p,hp'⟩ := Q
        exact mem_iUnion.mpr ⟨p,(angleBand_iff d hd hp _).mpr hp'⟩
      rw [indicator_of_mem hu]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
    · rw [if_neg Q] at H
      have E := abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
      rw [E]
      simpa using (Set.indicator_nonneg (s := U) (fun _ _ => sq_nonneg A) (circleEdges y))
  let C : ℝ := (2*(area n : ℝ))*A^2
  have hC : 0≤C := by positivity
  have P (x : Edge n → CircleAngle) : (∑ j : Edge n,(G x (Pi.single j 1))^2) ≤
      U.indicator (fun _ => C) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Edge n))) (fun j _ => hdA x j)
      simp only [indicator_of_mem hx,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at H
      simpa [C,area,pow_two,mul_assoc] using H
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonpos (fun j _ => by simpa only [indicator_of_notMem hx] using hdA x j)
  have hCont : Continuous (fun x => ∑ j : Edge n, (G x (Pi.single j 1))^2) := by fun_prop
  have II := integral_mono ((continuous_bounded_compact hCont).integrable μ)
    ((integrable_const C).indicator hU) P
  rw [integral_indicator hU,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,smul_eq_mul] at II
  have hCount : μ.real U ≤ ∑ p : Vertex n, μ.real (S p) := by
    have H := measure_iUnion_le (μ := μ) S
    rw [tsum_fintype] at H
    have J := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _) H
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at J
    exact J
  have hBand := fun p => actual_edge_band_upper n hn β d a hβ hd hp ha haP p
  have Hmax := hCount.trans (Finset.sum_le_sum (s := Finset.univ) (fun p _ => hBand p))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul] at Hmax
  have II' : (∫ x, ∑ j : Edge n, (G x (Pi.single j 1))^2 ∂μ) ≤ C*μ.real U := by
    rw [mul_comm C]
    exact II
  apply II'.trans
  have E : ((n+1:ℕ):ℝ)*((n+1:ℕ):ℝ) = (area n : ℝ) := by
    simp [area,pow_two]
  rw [E] at Hmax
  have F : C*(area n:ℝ) = 2*(area n:ℝ)^2*(4*B*(area n:ℝ))^2 := by
    dsimp [C,A]; ring
  simpa only [← mul_assoc,F] using (mul_le_mul_of_nonneg_left Hmax hC)

#print axioms actual_parity_energy
end WilsonUpper
end
