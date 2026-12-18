import WilsonParitySectors
import WilsonParityTransport
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
namespace WilsonUpper
open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ENNReal Topology

theorem parityObservable_continuous (n : ℕ) (d : ℝ) (hd : 0<d) (hp : 2*d<Real.pi) :
    Continuous (parityObservable n d hd hp) := by
  have H := (IsOpenQuotientMap.piMap
    (f := fun (_ : Edge n) (x : ℝ) => (x : CircleAngle))
    (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)).isQuotientMap
  exact H.continuous_iff.mpr (parityObservable_chart_smooth n d hd hp).continuous

theorem measurable_parityBin (N : ℕ) : Measurable (parityBin N) := by
  let f : ℝ → ℤ := fun s => ⌊s/binWidth N⌋
  exact (measurable_of_countable (fun j : ℤ => j % (N:ℤ))).comp
    (Int.measurable_floor.comp (measurable_id.div_const _))

/-- Both true parity values occur with the stated lower mass under the original edge law. -/
theorem actual_parity_mass (n : ℕ) (hn : 0<n) (hm : 0<plaqueCount n)
    (β r d : ℝ) (hβ : 0≤β) (hr : 0≤r) (hd : 0<d) (hp : 2*d<Real.pi)
    (N : ℕ) (hN : 0<N) (hW : binWidth N ≤ Real.pi-2*d)
    (hsmall : r + 4*Real.pi/(plaqueCount n:ℝ) ≤ Real.pi-2*d)
    (p : ℝ) (hp0 : 0≤p)
    (hpMass : p ≤ (angleProduct (quotientTemperature (plaqueCount n) β)).real (repGood n r))
    (odd : Bool) :
    (p/(N:ℝ))*Real.exp (β-(4*Real.pi*β*(r+4*Real.pi/(plaqueCount n:ℝ))) -
        β*(binWidth N)^2/2) ≤ tiltZ (angleProduct (quotientTemperature (plaqueCount n) β))
        (quotientTilt (plaqueCount n) β) ∧
    (p/(N:ℝ))*Real.exp (-(4*Real.pi*β*(r+4*Real.pi/(plaqueCount n:ℝ))) -
        β*(binWidth N)^2/2) ≤
    (actualWilsonEdgeLaw n β).real
      {a | parityObservable n d hd hp a = if odd then -1 else 1} := by
  let m := plaqueCount n
  let b := quotientTemperature m β
  let μ := angleProduct b
  let A (i : Fin N) := repGood n r ∩ {x | parityBin N (repPlaquetteSum n x) = i.val}
  have hA (i : Fin N) : MeasurableSet (A i) := by
    apply (repGood_measurable n r).inter
    have hs : Measurable (repPlaquetteSum n) := by unfold repPlaquetteSum; fun_prop
    exact ((measurable_parityBin N).comp hs) (measurableSet_singleton _)
  have hCover : repGood n r ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨h0,h1⟩ := parityBin_mem N hN (repPlaquetteSum n x)
    let k : Fin N := ⟨(parityBin N (repPlaquetteSum n x)).toNat,by omega⟩
    exact mem_iUnion.mpr ⟨k,hx,by change _ = (k.val:ℤ); dsimp [k]; omega⟩
  obtain ⟨k,hk⟩ := finite_cover_heavy_cell μ hN _ A hCover
  let δ := parityDrift N k.val odd
  let v := repDrift n δ
  let S := (fun x : Rep n => x+v) '' A k
  let u := r+4*Real.pi/(m:ℝ)
  let K := 4*Real.pi*β*u
  have hM : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hN' : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hcδ (x : Rep n) (hx : x ∈ A k) : |δ| ≤ 4*Real.pi := by
    have h := parityDrift_abs N hN (repPlaquetteSum n x) odd
    rw [show parityBin N (repPlaquetteSum n x) = k.val from hx.2] at h
    exact h
  have hb (i : Fin (m+2)) : 0≤ b i := by unfold b quotientTemperature; split <;> simp [hβ]
  have HV (x : Rep n) (hx : x ∈ A k) (i : Fin (m+2)) (hi : i.val<m) :
      |x i + v i| ≤ u := by
    have hi' : ∃ j : Fin m, Fin.castAdd 2 j = i := ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    obtain ⟨j,rfl⟩ := hi'
    exact (abs_add_le _ _).trans (add_le_add (hx.1.2 j)
      (by
        have E : v (Fin.castAdd 2 j) = δ/(m:ℝ) := if_pos j.isLt
        rw [E,abs_div,abs_of_pos hM]
        exact div_le_div_of_nonneg_right (hcδ x hx) hM.le))
  have hSB : S ⊆ Box (m+2) := by
    rintro y ⟨x,hx,rfl⟩
    intro i _
    by_cases Hi : i.val<m
    · obtain ⟨L,U⟩ := abs_le.mp ((HV x hx i Hi).trans hsmall)
      change x i+v i ∈ Ioc (-Real.pi) Real.pi
      exact ⟨by linarith [hd],by linarith [hd]⟩
    · have H : v i = 0 := if_neg Hi
      simpa only [Pi.add_apply,H,add_zero] using hx.1.1 i (mem_univ i)
  have W (x : Rep n) (hx : x ∈ A k) : Real.exp (-K)*productWeight b x ≤ productWeight b (x+v) := by
    have H := productWeight_local_shift b hb x v u
      (fun i hi => by
        have H₀ : i.val<m := by by_contra! Q; exact hi (if_neg (not_lt.mpr Q))
        obtain ⟨j,rfl⟩ : ∃ j : Fin m, Fin.castAdd 2 j = i := ⟨⟨i.val,H₀⟩,Fin.ext rfl⟩
        exact (hx.1.2 j).trans (le_add_of_nonneg_right (by positivity)))
      (fun i hi => by
        have H₀ : i.val<m := by by_contra! Q; exact hi (if_neg (not_lt.mpr Q))
        exact HV x hx i H₀)
    apply (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le).trans H
    have U : (∑ i, b i*u*|v i|) = β*u*|δ| := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
      have L (i : Fin m) : b (Fin.castAdd 2 i) = β := if_pos i.isLt
      have R (i : Fin 2) : b (Fin.natAdd m i) = 0 := if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _))
      have LV (i : Fin m) : v (Fin.castAdd 2 i) = δ/(m:ℝ) := if_pos i.isLt
      simp only [L,R,LV,zero_mul,Finset.sum_const_zero,add_zero,abs_div,abs_of_pos hM,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
    rw [U]
    calc
      β*u*|δ| ≤ β*u*(4*Real.pi) := mul_le_mul_of_nonneg_left (hcδ x hx) (by dsimp [u]; positivity)
      _ = K := by dsimp [K]; ring
  have VV := productLaw_translate_lower b hb v (A k) (hA k)
    (fun _ hx => hx.1.1) hSB K W
  have Hs : MeasurableSet S := (MeasurableEquiv.addRight v).measurableEmbedding.measurableSet_image.mpr (hA k)
  have VV' : Real.exp (-K)*μ.real (A k) ≤ μ.real S := by
    have H := ENNReal.toReal_mono (measure_ne_top μ S) VV
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] using H
  have parts (y : Rep n) (hy : y ∈ S) :
      (∀ i : Fin m, |y (Fin.castAdd 2 i)| ≤ Real.pi-2*d) ∧
      ∃ q : ℤ, (if odd then (-1:ℝ)^q = -1 else (-1:ℝ)^q = 1) ∧
        repPlaquetteSum n y -(q:ℝ)*(2*Real.pi) ∈ Ico 0 (binWidth N) := by
    obtain ⟨x,hx,rfl⟩ := hy
    refine ⟨fun i => (HV x hx (Fin.castAdd 2 i) i.isLt).trans hsmall,?_⟩
    rw [repPlaquetteSum_shift n hm]
    obtain ⟨q,h₁,h₀,hpos⟩ := parityDrift_center N hN (repPlaquetteSum n x) odd
    have H : parityBin N (repPlaquetteSum n x) = k.val := hx.2
    rw [H] at hpos
    exact ⟨q,by cases odd <;> simp_all, hpos⟩
  let l := Real.exp (β*(1-(binWidth N)^2/2))
  have Tilt (y : Rep n) (hy : y ∈ S) : l ≤ quotientTilt m β y := by
    obtain ⟨_,q,_,H⟩ := parts y hy
    rw [quotientTilt,Real.coe_toNNReal _ (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hβ
    have E : omittedPlaquette m y = -repPlaquetteSum n y := rfl
    rw [E,Real.cos_neg,← Real.cos_sub_int_mul_two_pi (repPlaquetteSum n y) q]
    have F := Real.one_sub_sq_div_two_le_cos (x := repPlaquetteSum n y - (q:ℝ)*(2*Real.pi))
    linarith [pow_le_pow_left₀ H.1 H.2.le 2]
  let R := wilsonQuotientLaw m β
  obtain ⟨hM₁,hL,hU⟩ := quotientTilt_bounds m β hβ
  have Vtilt := tilted_event_lower_real μ (quotientTilt m β) hM₁ (Real.exp (-β)) (Real.exp_pos _)
    hL (Real.exp β) hU S Hs l (Real.exp_pos _).le Tilt
  have vL : p/(N:ℝ) ≤ μ.real (A k) := (div_le_div_of_nonneg_right hpMass hN'.le).trans hk
  have hScale : l / Real.exp β = Real.exp (-β*(binWidth N)^2/2) := by
    dsimp [l]
    rw [← Real.exp_sub]
    congr 1
    ring
  have massS : (p/(N:ℝ))*Real.exp (-K-β*(binWidth N)^2/2) ≤ R.real S := by
    rw [← show -K + (-β*(binWidth N)^2/2) = -K-β*(binWidth N)^2/2 by ring,
      Real.exp_add, ← hScale]
    calc
      _ = (l/Real.exp β)*(Real.exp (-K)*(p/(N:ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left vL (Real.exp_pos _).le).trans VV') (by positivity)).trans Vtilt
  let T : Set (QuotientCoordinate n → CircleAngle) :=
    {q | parityObservable n d hd hp (Classical.choose (edgeQuotient_surjective hn q)) =
      if odd then -1 else 1}
  have fC := parityObservable_continuous n d hd hp
  obtain ⟨F,hF,hFQ⟩ := compact_fiber_descend (edgeQuotient_continuous n)
    (edgeQuotient_surjective hn) fC (fun {_ _} h => actual_edgeGauge_fiber (parityObservable_gauge n d hd hp) h)
  have E : T = {q | F q = if odd then -1 else 1} := by
    ext q
    simp only [T,mem_setOf_eq]
    rw [← hFQ, Classical.choose_spec (edgeQuotient_surjective hn q)]
  have hT : MeasurableSet T := E ▸ hF.measurable (measurableSet_singleton _)
  have Ssub : S ⊆ circleRep n ⁻¹' T := by
    intro y hy
    let a : Edge n → CircleAngle := Classical.choose (edgeQuotient_surjective hn (circleRep n y))
    have Q : edgeQuotient a = circleRep n y := Classical.choose_spec (edgeQuotient_surjective hn _)
    obtain ⟨H₁,q,H₂,H₃⟩ := parts y hy
    have P := edge_observable_on_recentered_bin n d hd hp y a Q H₁ q
      (by rw [abs_of_nonneg H₃.1]; exact H₃.2.le.trans hW)
    change parityObservable n d hd hp a = _
    rw [P]
    cases odd <;> simp_all
  have H₁ := (actual_Wilson_representative_pushforward n β hβ).measure_preimage hT.nullMeasurableSet
  have H₂ := (actual_Wilson_edge_pushforward n hn β).measure_preimage hT.nullMeasurableSet
  have HK : R S ≤ actualWilsonEdgeLaw n β (edgeQuotient ⁻¹' T) :=
    (measure_mono Ssub).trans_eq (H₁.trans H₂.symm)
  have preE : (edgeQuotient (n := n) (A := CircleAngle)) ⁻¹' T =
      {a | parityObservable n d hd hp a = if odd then -1 else 1} := by
    rw [E]
    ext a
    simp only [mem_preimage,mem_setOf_eq,hFQ]
  rw [preE] at HK
  have fin : IsFiniteMeasure (actualWilsonEdgeLaw n β) := by
    have hK : IsFiniteMeasure R := by
      have hz := tiltZ_pos μ ⟨measurable_subtype_coe.comp hM₁,Real.exp β,
        fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact hU x⟩
        (Real.exp (-β)) (Real.exp_pos _) hL
      haveI : IsProbabilityMeasure R := tiltedLaw_isProbability μ _ ⟨measurable_subtype_coe.comp hM₁,Real.exp β,
        fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact hU x⟩
        (Real.exp (-β)) (Real.exp_pos _) hL
      infer_instance
    have hR := (actual_Wilson_representative_pushforward n β hβ).measure_preimage
      (MeasurableSet.univ (α := QuotientCoordinate n → CircleAngle)).nullMeasurableSet
    have hE := (actual_Wilson_edge_pushforward n hn β).measure_preimage
      (MeasurableSet.univ (α := QuotientCoordinate n → CircleAngle)).nullMeasurableSet
    exact ⟨by simpa using (hE.trans hR.symm).trans_lt (measure_lt_top R Set.univ)⟩
  refine ⟨?_,massS.trans (ENNReal.toReal_mono (measure_ne_top _ _) HK)⟩
  have Hw : BoundedMeasurable (fun x => (quotientTilt m β x : ℝ)) :=
    ⟨measurable_subtype_coe.comp hM₁, Real.exp β, fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact hU x⟩
  have L₁ := setIntegral_mono_on (integrable_const l) ((Hw.integrable μ).integrableOn) Hs Tilt
  have L₂ := setIntegral_le_integral (s := S) (Hw.integrable μ)
    (Filter.Eventually.of_forall fun x => NNReal.coe_nonneg (quotientTilt m β x))
  simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, smul_eq_mul] at L₁
  have L₃ := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left vL (Real.exp_pos _).le).trans VV') (show 0 ≤ l by dsimp [l]; positivity)
  change (p/(N:ℝ))*Real.exp (β-K-β*(binWidth N)^2/2) ≤ tiltZ μ (quotientTilt m β)
  have FF : Real.exp (β-K-β*(binWidth N)^2/2) = Real.exp (-K)*l := by
    dsimp [l]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [FF,← mul_assoc,mul_comm (p/(N:ℝ))]
  exact L₃.trans (L₁.trans L₂)

#print axioms actual_parity_mass
end WilsonUpper
end
