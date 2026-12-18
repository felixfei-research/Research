import AABRepairScale
import AABRepairForest

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace AABRepair

noncomputable def totalCost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n J : ℕ} {η q : ℝ} (T : GenuineRepair μ n J η q) : ℝ :=
    ∫ ω, (∑ j ∈ Finset.range J, stageSpend (T.U (j+1) ω) (T.A j ω) (T.order j ω)) +
      stageSpend ⊥ (T.A J ω) (T.endOrder ω) ∂μ

noncomputable def cStar : ℝ := (4/3)*choosePrice (1/16)

noncomputable def costError (η : ℝ) (n : ℕ) : ℝ :=
    (4*choosePrice (1/16)/η+4)/(n:ℝ)^2 + 2/n + (Real.sqrt n)⁻¹

theorem costError_vanishes {η : ℝ} : Tendsto (costError η) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ := tendsto_inv_atTop_zero.comp hnat
  have hs : Tendsto Real.sqrt atTop atTop := by
    have he : Real.sqrt = (fun x : ℝ => x^(1/2:ℝ)) := funext Real.sqrt_eq_rpow
    rw [he]
    exact tendsto_rpow_atTop (by norm_num)
  have h₂ := tendsto_inv_atTop_zero.comp (hs.comp hnat)
  have ha := (h₁.pow 2).const_mul (4*choosePrice (1/16)/η+4)
  have hb := h₁.const_mul (2:ℝ)
  unfold costError
  simpa [div_eq_mul_inv,inv_pow,Function.comp_def] using (ha.add hb).add h₂

theorem expected_repair_with_uniform_vanishing_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n J : ℕ} {η : ℝ} (hn : 2≤n) (hη : 0<η)
    (hscale : ∀ j≤J, 80*Real.log n ≤ decayWidth η j*n)
    (hprice : ∀ j<J,stagePrice n η (1/16) j≤1)
    (hJ : J+1≤n) (hpow : (2:ℝ)^J≤n) (hpow' : (n:ℝ)≤((2:ℝ)^J)^2)
    (T : GenuineRepair μ n J η (1/16)) :
    totalCost T ≤ cStar*(∫ ω, residual (T.A 0 ω) ∂μ)/(n*η) + costError η n := by
  let b := choosePrice (1/16)
  let E₀ := ∫ ω, residual (T.A 0 ω) ∂μ
  let P : ℝ := (J+1)*(2*(n:ℝ)⁻¹^4)
  let t : ℝ := (2:ℝ)^J
  have hmain := genuine_repair_expected_bound μ hn hη
    (show 0<(1/16:ℝ) by norm_num) (show (1/16:ℝ)<1/8 by norm_num) hscale hprice T
  change totalCost T ≤ b*E₀/(n*η*(1-4*(1/16))) +
       (b*((n:ℝ)*P)/(n*η*(1-2*(1/16))))*(t-1) +
       J*n*P + (2*(1/16))^J*E₀ + n*P/(1-2*(1/16)) at hmain
  apply hmain.trans
  have hb : 0<b := choosePrice_pos (by norm_num) (by norm_num)
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hJ' : (J:ℝ)+1≤n := by exact_mod_cast hJ
  have hP : P ≤ 2/(n:ℝ)^3 := by
    have hpc : P ≤ (n:ℝ)*(2*(n:ℝ)⁻¹^4) :=
      mul_le_mul_of_nonneg_right hJ' (by positivity)
    refine hpc.trans_eq ?_
    field_simp [hn'.ne']
  have hP0 : 0≤P := by unfold P; positivity
  have hNP : (n:ℝ)*P ≤ 2/(n:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left hP hn'.le).trans_eq ?_
    field_simp [hn'.ne']
  have hfirst : b*E₀/(n*η*(1-4*(1/16))) = cStar*E₀/(n*η) := by
    unfold cStar b
    ring_nf
  have hsr : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have ht : 0<t := by unfold t; positivity
  have hsr' : Real.sqrt n≤t := by
    exact (Real.sqrt_le_iff.mpr ⟨ht.le,hpow'⟩)
  have hV : E₀≤n := by
    calc
      _ ≤ ∫ _ : Ω, (n:ℝ) ∂μ := integral_mono (T.residualIntegrable 0 (by omega))
        (integrable_const _) (fun ω => residual_size (T.A 0 ω))
      _ = _ := by simp
  have hlast : (2*(1/16):ℝ)^J*E₀ ≤ (Real.sqrt n)⁻¹ := by
    calc
      _ ≤ (2*(1/16):ℝ)^J*(n:ℝ) := mul_le_mul_of_nonneg_left hV (by positivity)
      _ = n/t^3 := by
        have he : (2*(1/16):ℝ)^J = (t^3)⁻¹ := by
          unfold t
          rw [show (2*(1/16):ℝ)=((2:ℝ)^3)⁻¹ by norm_num, inv_pow, ← pow_mul,
            Nat.mul_comm 3 J, pow_mul]
        rw [he,div_eq_mul_inv,mul_comm]
      _ ≤ t⁻¹ := by
        rw [← one_div]
        apply (div_le_div_iff₀ (pow_pos ht _) ht).2
        nlinarith only [mul_le_mul_of_nonneg_right hpow' ht.le]
      _ ≤ _ := inv_anti₀ hsr hsr'
  have hover : ((J:ℝ)*n)*P ≤ 2/(n:ℝ) := by
    calc
      _ = J*((n:ℝ)*P) := by ring
      _ ≤ n*(2/(n:ℝ)^2) := mul_le_mul (by linarith only [hJ']) hNP (by positivity) hn'.le
      _ = _ := by field_simp [hn'.ne']
  have hf : (n:ℝ)*P/(1-2*(1/16)) ≤ 4/(n:ℝ)^2 := by
    norm_num
    apply (div_le_iff₀ (show (0:ℝ)<7/8 by norm_num)).mpr
    have hnn : 0≤(1:ℝ)/(n:ℝ)^2 := by positivity
    exact hNP.trans (by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hsmall : (b*((n:ℝ)*P)/(n*η*(1-2*(1/16))))*(t-1) ≤ (4*b/η)/(n:ℝ)^2 := by
    have hnη : 0 < (n:ℝ)*η := by positivity
    have h0 : 0 ≤ b*((n:ℝ)*P)/(n*η*(1-2*(1/16))) :=
      div_nonneg (by positivity) (mul_nonneg hnη.le (by norm_num))
    calc
      _ ≤ (b*((n:ℝ)*P)/(n*η*(1-2*(1/16))))*(n:ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith only [hpow]) h0
      _ = (b/η) * ((n:ℝ)*P/(1-2*(1/16))) := by
        field_simp [hn'.ne', hη.ne']
      _ ≤ (b/η)*(4/(n:ℝ)^2) := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]; ring
  unfold costError
  rw [hfirst]
  have hmerge : (4*b/η)/(n:ℝ)^2 + 4/(n:ℝ)^2 =
        (4*choosePrice (1/16)/η+4)/(n:ℝ)^2 := by rw [add_div]
  linarith only [hlast,hover,hf,hsmall,hmerge]

theorem genuine_random_order_repair
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, ∀ T : GenuineRepair μ n J η (1/16),
      (∀ ω, (runStage ⊥ (T.A J ω) ((T.endOrder ω).map PaidOffer.offer)).Connected) ∧
      totalCost T ≤ cStar*(∫ ω, residual (T.A 0 ω) ∂μ)/(n*η) + costError η n := by
  filter_upwards [eventually_ge_atTop (2:ℕ),fixed_reserve_dyadic hη hη1] with n hn hs
  obtain ⟨J,hscale,hprice,hJ,hpow,hpow'⟩ := hs
  exact ⟨J,fun T => ⟨finished_spans T, expected_repair_with_uniform_vanishing_error μ
    hn hη hscale hprice hJ hpow hpow' T⟩⟩

theorem genuine_random_order_repair_tree
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, ∀ T : GenuineRepair μ n J η (1/16),
      (∀ ω, (T.A 0 ω).IsAcyclic) →
      (∀ ω, (runStage ⊥ (T.A J ω) ((T.endOrder ω).map PaidOffer.offer)).IsTree) ∧
      totalCost T ≤ cStar*(∫ ω, residual (T.A 0 ω) ∂μ)/(n*η) + costError η n := by
  filter_upwards [genuine_random_order_repair μ hη hη1] with n hn
  obtain ⟨J,hJ⟩ := hn
  exact ⟨J,fun T hf => ⟨fun ω => finished_tree T ω (hf ω),(hJ T).2⟩⟩

#print axioms genuine_random_order_repair_tree
#print axioms genuine_random_order_repair
#print axioms costError_vanishes
end AABRepair
