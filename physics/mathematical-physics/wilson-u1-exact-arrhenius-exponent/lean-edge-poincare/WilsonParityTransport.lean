import WilsonParityDensity
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace WilsonUpper
open Set MeasureTheory
open scoped ENNReal BigOperators

abbrev Box (m : ℕ) := Set.univ.pi (fun _ : Fin m => Ioc (-Real.pi) Real.pi)
def productWeight {m : ℕ} (b : Fin m → ℝ) (x : Fin m → ℝ) : ℝ :=
  Real.exp (∑ i, b i * (Real.cos (x i) - 1))

theorem angleLaw_eq_centered (β : ℝ) :
    angleLaw β = normDensity angleVolume (fun x => ENNReal.ofReal (centeredAngleWeight β x)) := by
  let w := fun x => ENNReal.ofReal (centeredAngleWeight β x)
  have Z : (∫⁻ x, w x ∂angleVolume) = ENNReal.ofReal (centeredAngleZ β) := by
    rw [centeredAngleZ,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((centeredWeight_cont β).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  have C (x : ℝ) : w x = ENNReal.ofReal (Real.exp (-β)) * arcDensity β x := by
    unfold arcDensity
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    change ENNReal.ofReal (centeredAngleWeight β x) = ENNReal.ofReal (Real.exp (-β)*vonMisesWeight β x)
    rw [centeredAngleWeight,vonMisesWeight,← Real.exp_add]
    congr 2
    ring
  have hC := ENNReal.ofReal_pos.mpr (Real.exp_pos (-β))
  have hK := ENNReal.ofReal_pos.mpr (angleZ_pos β)
  rw [angleLaw_eq_normDensity_arc]
  unfold normDensity
  rw [Z,centeredZ_eq,ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.mul_inv (Or.inl hC.ne') (Or.inl ENNReal.ofReal_ne_top)]
  have I : (∫⁻ x, arcDensity β x ∂angleVolume) = ENNReal.ofReal (angleZ β) := by
    rw [angleZ,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact (ofReal_integral_eq_lintegral_ofReal
      ((angleWeight_cont β).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
  have hArc : Measurable (arcDensity β) := ENNReal.measurable_ofReal.comp (angleWeight_cont _).measurable
  rw [I,show (fun x => ENNReal.ofReal (centeredAngleWeight β x)) =
      (ENNReal.ofReal (Real.exp (-β))) • arcDensity β from funext C,
    withDensity_smul _ hArc,smul_smul]
  congr 1
  rw [mul_right_comm, ENNReal.inv_mul_cancel hC.ne' ENNReal.ofReal_ne_top,one_mul]

theorem productLaw_eq_box {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) :
    angleProduct b = normDensity (volume.restrict (Box m))
      (fun x => ENNReal.ofReal (productWeight b x)) := by
  let w (i : Fin m) := fun x => ENNReal.ofReal (centeredAngleWeight (b i) x)
  let μ : Fin m → Measure ℝ := fun _ => angleVolume
  haveI : IsFiniteMeasure angleVolume := ⟨by simp [angleVolume,Real.volume_Ioc]⟩
  haveI (i : Fin m) : SigmaFinite (μ i) := inferInstanceAs (SigmaFinite angleVolume)
  have H (i : Fin m) : normDensity (μ i) (w i) = angleLaw (b i) := (angleLaw_eq_centered _).symm
  letI (i : Fin m) : IsProbabilityMeasure (angleLaw (b i)) := angleLaw_isProbability _
  haveI (i : Fin m) : SigmaFinite (normDensity (μ i) (w i)) := (H i).symm ▸ inferInstance
  have hw (i : Fin m) : Measurable (w i) := ENNReal.measurable_ofReal.comp (centeredWeight_cont _).measurable
  have hz (i : Fin m) : (∫⁻ x, w i x ∂μ i) ≠ ∞ := by
    have E (x : ℝ) : w i x ≤ 1 := by
      apply ENNReal.ofReal_le_one.mpr
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (hb i) (sub_nonpos.mpr (Real.cos_le_one x)))
    exact ne_top_of_le_ne_top (measure_ne_top (μ i) Set.univ)
      ((lintegral_mono E).trans_eq (by simp))
  have R := normDensity_pi μ w hw hz
  simp_rw [H] at R
  have M : Measure.pi μ = volume.restrict (Box m) := (Measure.restrict_pi_pi
    (fun _ : Fin m => (volume : Measure ℝ)) _).symm
  rw [M] at R
  rw [angleProduct,R]
  congr 1
  funext x
  unfold w productWeight centeredAngleWeight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]

theorem normDensity_apply_of_subset_box {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (S : Set (Fin m → ℝ)) (hS : MeasurableSet S) (hB : S ⊆ Box m) :
    angleProduct b S = (∫⁻ x, ENNReal.ofReal (productWeight b x) ∂volume.restrict (Box m))⁻¹ *
      ∫⁻ x in S, ENNReal.ofReal (productWeight b x) := by
  rw [productLaw_eq_box b hb,normDensity,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS,
    Measure.restrict_restrict hS,inter_eq_left.mpr hB]

theorem local_cos_shift (a x y : ℝ) (hx : |x| ≤ a) (hy : |y| ≤ a) :
    |Real.cos y - Real.cos x| ≤ a * |y-x| := by
  have H : ∀ z ∈ Icc (-a) a, ‖deriv Real.cos z‖ ≤ a := by
    intro z hz
    rw [Real.deriv_cos,Real.norm_eq_abs,abs_neg]
    exact (Real.abs_sin_le_abs).trans (abs_le.mpr hz)
  simpa only [Real.norm_eq_abs] using (convex_Icc (-a) a).norm_image_sub_le_of_norm_deriv_le
    (fun _ _ => Real.differentiable_cos.differentiableAt) H (abs_le.mp hx) (abs_le.mp hy)

#print axioms productLaw_eq_box
#print axioms local_cos_shift
end WilsonUpper
end
noncomputable section
namespace WilsonUpper
open Set MeasureTheory
open scoped ENNReal BigOperators

/-- Translate an actual collection of representative angles, keeping the same
normalizer, with a pointwise product-weight comparison on the original cell. -/
theorem productLaw_translate_lower {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (v : Fin m → ℝ) (S : Set (Fin m → ℝ)) (hS : MeasurableSet S)
    (hB : S ⊆ Box m) (hT : ((fun x => x+v) '' S) ⊆ Box m)
    (K : ℝ) (hw : ∀ x ∈ S, Real.exp (-K)*productWeight b x ≤ productWeight b (x+v)) :
    ENNReal.ofReal (Real.exp (-K)) * angleProduct b S ≤ angleProduct b ((fun x => x+v) '' S) := by
  let f := fun x => ENNReal.ofReal (productWeight b x)
  let A := ENNReal.ofReal (Real.exp (-K))
  let e := MeasurableEquiv.addRight v
  have hI : MeasurableSet ((fun x => x+v) '' S) := e.measurableEmbedding.measurableSet_image.mpr hS
  rw [normDensity_apply_of_subset_box _ hb _ hS hB,normDensity_apply_of_subset_box _ hb _ hI hT]
  change A * (_ * ∫⁻ x in S, f x) ≤ _ * ∫⁻ x in (fun x => x+v) '' S, f x
  rw [mul_left_comm]
  gcongr
  have HV : MeasurePreserving (fun x => x+v) volume volume := measurePreserving_add_right _ _
  rw [← HV.setLIntegral_comp_emb e.measurableEmbedding f S]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with x hx
  change A*f x ≤ f (x+v)
  exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm.le.trans (ENNReal.ofReal_le_ofReal (hw x hx))

theorem productWeight_local_shift {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i)
    (x v : Fin m → ℝ) (r : ℝ)
    (hx : ∀ i, v i ≠ 0 → |x i| ≤ r)
    (hT : ∀ i, v i ≠ 0 → |x i+v i| ≤ r) :
    Real.exp (-(∑ i, b i*r*|v i|)) * productWeight b x ≤ productWeight b (x+v) := by
  rw [productWeight,productWeight,← Real.exp_add,Real.exp_le_exp]
  rw [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : v i = 0
  · simp [h]
  · have H := (abs_le.mp (local_cos_shift r _ _ (hx i h) (hT i h))).1
    rw [add_sub_cancel_left] at H
    change -(b i*r*|v i|)+b i*(Real.cos (x i)-1) ≤ b i*(Real.cos (x i+v i)-1)
    linarith [mul_le_mul_of_nonneg_left H (hb i)]

#print axioms productLaw_translate_lower
#print axioms productWeight_local_shift
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem angleProduct_box_full {m : ℕ} (b : Fin m → ℝ) (hb : ∀ i, 0 ≤ b i) :
    angleProduct b (Box m) = 1 := by
  have H : angleProduct b (Box m)ᶜ = 0 := by
    rw [productLaw_eq_box _ hb,normDensity,Measure.smul_apply,withDensity_apply _
      (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).compl,
      Measure.restrict_restrict (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).compl]
    simp
  have hB : MeasurableSet (Box m) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  simpa [H] using (measure_add_measure_compl hB (μ := angleProduct b))

def repGood (n : ℕ) (r : ℝ) : Set (Rep n) :=
    Box (plaqueCount n+2) ∩ {x | ∀ i : Fin (plaqueCount n), |x (Fin.castAdd 2 i)| ≤ r}

theorem repGood_measurable (n : ℕ) (r : ℝ) : MeasurableSet (repGood n r) := by
  apply (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).inter
  rw [show {x : Rep n | ∀ i : Fin (plaqueCount n), |x (Fin.castAdd 2 i)| ≤ r} =
    ⋂ i : Fin (plaqueCount n), {x : Rep n | |x (Fin.castAdd 2 i)| ≤ r} by ext; simp]
  exact MeasurableSet.iInter (fun i =>
    (isClosed_le ((continuous_apply (Fin.castAdd 2 i) : Continuous (fun x : Rep n => x (Fin.castAdd 2 i))).abs)
      (continuous_const (y := r))).measurableSet)

theorem representative_good_mass (n : ℕ) (β r a : ℝ) (hβ : 0 ≤ β)
    (hr : 0 ≤ r) (ha : 0 < a) (haP : a ≤ Real.pi) :
    1 - (plaqueCount n : ℝ)*((2*Real.pi)*Real.exp (-2*β*r^2/Real.pi^2) /
      (a*Real.exp (-β*a^2/2))) ≤
      (angleProduct (quotientTemperature (plaqueCount n) β)).real (repGood n r) := by
  let b := quotientTemperature (plaqueCount n) β
  let μ := angleProduct b
  have hb (i : Fin (plaqueCount n+2)) : 0 ≤ b i := by unfold b quotientTemperature; split <;> simp [hβ]
  have hB := angleProduct_box_full b hb
  let S (i : Fin (plaqueCount n)) : Set (Rep n) := {x | r < |x (Fin.castAdd 2 i)|}
  have hU : (repGood n r)ᶜ ⊆ (Box (plaqueCount n+2))ᶜ ∪ ⋃ i, S i := by
    intro x hx
    classical
    by_cases h : x ∈ Box (plaqueCount n+2)
    · right
      have K : ¬ ∀ i : Fin (plaqueCount n), |x (Fin.castAdd 2 i)| ≤ r := fun H => hx ⟨h,H⟩
      push_neg at K
      obtain ⟨i,hi⟩ := K
      exact Set.mem_iUnion.mpr ⟨i,hi⟩
    · exact Or.inl h
  have hsupp : μ (Box (plaqueCount n+2))ᶜ = 0 := by
    rw [measure_compl (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)),hB,measure_univ,tsub_self]
    exact measure_ne_top _ _
  have H := (measure_mono (μ := μ) hU).trans (measure_union_le _ _)
  rw [hsupp,zero_add] at H
  have HH := H.trans (measure_iUnion_le (μ := μ) S)
  rw [tsum_fintype] at HH
  have J := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top _ _)) HH
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at J
  have J' : 1 - μ.real (repGood n r) ≤ ∑ i, μ.real (S i) := by
    have HL : μ (repGood n r) ≤ 1 := by rw [← measure_univ (μ := μ)]; exact measure_mono (subset_univ _)
    rwa [measure_compl (repGood_measurable n r) (measure_ne_top _ _),measure_univ,
      ENNReal.toReal_sub_of_le HL ENNReal.one_ne_top, ENNReal.toReal_one] at J
  have H' (i : Fin (plaqueCount n)) : μ.real (S i) ≤ (2*Real.pi)*Real.exp (-2*β*r^2/Real.pi^2) /
      (a*Real.exp (-β*a^2/2)) := by
    let D : Set ℝ := {x | r < |x|}
    have hD : MeasurableSet D := (isOpen_lt continuous_const continuous_abs).measurableSet
    letI (i : Fin (plaqueCount n+2)) : IsProbabilityMeasure (angleLaw (b i)) := angleLaw_isProbability _
    have P := measurePreserving_eval (μ := fun i => angleLaw (b i)) (Fin.castAdd 2 i)
    have Q := P.measure_preimage hD.nullMeasurableSet
    have Q' : μ (S i) = angleLaw β D := by
      have B : b (Fin.castAdd 2 i) = β := if_pos i.isLt
      simpa only [B] using Q
    rw [Measure.real,Q']
    exact angleLaw_event_bound β a _ hβ ha haP D hD (Real.exp_pos _).le
      (fun x hx => centeredWeight_quadratic_tail β r x hβ hr (abs_le.mpr ⟨hx.2.1.le,hx.2.2⟩) hx.1.le)
  have HL := J'.trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => H' i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at HL
  linarith

#print axioms representative_good_mass
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem tilted_event_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (w : X → NNReal) (hW : Measurable w)
    (c : ℝ) (hc : 0 < c) (h₀ : ∀ x, c ≤ w x)
    (B : ℝ) (hB : ∀ x, (w x : ℝ) ≤ B) (S : Set X) (hS : MeasurableSet S) :
    (tiltedLaw μ w).real S = (tiltZ μ w)⁻¹*(∫ x in S, (w x : ℝ) ∂μ) := by
  have hw : BoundedMeasurable (fun x => (w x : ℝ)) :=
    ⟨measurable_subtype_coe.comp hW, B, fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact hB x⟩
  have H := tiltedLaw_integral μ w hW (tiltZ_pos μ hw c hc h₀)
    (S.indicator (fun _ => (1:ℝ)))
  rw [integral_indicator hS,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,smul_eq_mul,mul_one] at H
  unfold Measure.real
  rw [H]
  congr 1
  rw [← integral_indicator hS]
  congr
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

theorem tilted_event_lower_real {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (w : X → NNReal) (hW : Measurable w)
    (c : ℝ) (hc : 0 < c) (h₀ : ∀ x, c ≤ w x)
    (B : ℝ) (hB : ∀ x, (w x : ℝ) ≤ B) (S : Set X) (hS : MeasurableSet S)
    (l : ℝ) (hl : 0 ≤ l) (hL : ∀ x ∈ S, l ≤ w x) :
    l/B * μ.real S ≤ (tiltedLaw μ w).real S := by
  have hw : BoundedMeasurable (fun x => (w x : ℝ)) :=
    ⟨measurable_subtype_coe.comp hW, B, fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]; exact hB x⟩
  have H0 := tiltZ_pos μ hw c hc h₀
  have hZ : tiltZ μ w ≤ B := by
    have H := integral_mono (hw.integrable μ) (integrable_const B) hB
    simpa [tiltZ] using H
  have hs : μ.real S*l ≤ ∫ x in S, (w x : ℝ) ∂μ := by
    simpa only [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul] using setIntegral_mono_on (integrable_const l)
      ((hw.integrable μ).integrableOn) hS hL
  rw [tilted_event_integral μ w hW c hc h₀ B hB S hS]
  calc
    _ = B⁻¹ * (μ.real S*l) := by ring
    _ ≤ (tiltZ μ w)⁻¹ * (μ.real S*l) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ H0 hZ) (by unfold Measure.real; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr H0.le)

#print axioms tilted_event_lower_real
end WilsonUpper
end
