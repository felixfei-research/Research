import OverhauserTangent

noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace OverhauserActual

def spinSinc (t a : ℝ) := if a=0 then 1 else Real.sin (t*a)/(t*a)
def spinCos (t a : ℝ) := spinSinc t a * Real.cos (t*a)

lemma spinSinc_bound (t a : ℝ) : |spinSinc t a|≤1 := by
  by_cases h : a=0
  · simp [spinSinc,h]
  · simp only [spinSinc,if_neg h,abs_div]
    by_cases hp : |t*a|=0
    · simp [hp]
    · exact (div_le_one (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hp))).mpr Real.abs_sin_le_abs

lemma spinCos_bound (t a : ℝ) : |spinCos t a|≤1 := by
  rw [spinCos,abs_mul]
  exact (mul_le_mul (spinSinc_bound t a) (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
    (abs_nonneg _) zero_le_one).trans (by simp)

lemma spinSinc_limit (a : ℝ) : Tendsto (fun t => spinSinc t a) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  by_cases h : a=0
  · simp [spinSinc,h]
  · have ht := (tendsto_sin_scaled a).div_const a
    rw [div_self h] at ht
    apply ht.congr
    intro t
    rw [spinSinc,if_neg h,div_div]

lemma spinCos_limit (a : ℝ) : Tendsto (fun t => spinCos t a) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have hc : ContinuousWithinAt (fun t : ℝ => Real.cos (t*a)) ({0}ᶜ : Set ℝ) 0 :=
    Continuous.continuousAt (by fun_prop) |>.continuousWithinAt
  have ht : Tendsto (fun t : ℝ => Real.cos (t*a)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using hc
  simpa [spinCos] using (spinSinc_limit a).mul ht

lemma integral_with_tangent_factor
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω→ℝ) (hi : Integrable f μ)
    (R : ℝ→Ω→ℝ) (hm : ∀ t, AEStronglyMeasurable (R t) μ)
    (hb : ∀ t x, |R t x|≤1)
    (ht : ∀ x, Tendsto (fun t=>R t x) (𝓝[≠] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun t=>∫ x, f x*R t x ∂μ) (𝓝[≠] (0:ℝ)) (𝓝 (∫ x,f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Filter.Eventually.of_forall (fun t => hi.aestronglyMeasurable.mul (hm t))
  · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul,Real.norm_eq_abs (R t x)]
    exact (mul_le_mul_of_nonneg_left (hb t x) (norm_nonneg _)).trans_eq (mul_one _)
  · exact hi.norm
  · exact Filter.Eventually.of_forall (fun x => by simpa using (ht x).const_mul (f x))

def spinAngle (U ε : ℝ) (u : ℝ→ℝ) (s : Bool) (x : ℝ) :=
  u x/|tangentSeparation U x ε s|

def rotatedCost (U ε : ℝ) (u : ℝ→ℝ) (occ slope : Bool→ℝ→ℝ) (t : ℝ) :=
  ∑ s, ∫ x, (2*occ s x*slope s x*(u x)^2)*(spinSinc t (spinAngle U ε u s x))^2 ∂Jmeasure U

def rotatedGain (U ε : ℝ) (u : ℝ→ℝ) (occ : Bool→ℝ→ℝ)
    (K : Bool→Bool→ℝ→ℝ→ℝ) (θ : ℝ) :=
  ∑ s, ∑ t, (1/Real.pi)*(∫ x, ∫ y,
    (occ s x*occ t y*(ε/(2*Real.pi)*K s t x y)*u x*u y)*
      (spinCos θ (spinAngle U ε u s x)*spinCos θ (spinAngle U ε u t y)) ∂Jmeasure U ∂Jmeasure U)

lemma angle_meas (U ε : ℝ) (u : ℝ→ℝ) (hu : Measurable u) (s : Bool) :
    Measurable (spinAngle U ε u s) := by
  unfold spinAngle tangentSeparation
  fun_prop

lemma sinc_angle_meas (U ε θ : ℝ) (u : ℝ→ℝ) (hu : Measurable u) (s : Bool) :
    Measurable (fun x=>spinSinc θ (spinAngle U ε u s x)) := by
  have ha := angle_meas U ε u hu s
  unfold spinSinc
  exact Measurable.ite (measurableSet_eq_fun ha measurable_const) measurable_const (by fun_prop)

lemma cos_angle_meas (U ε θ : ℝ) (u : ℝ→ℝ) (hu : Measurable u) (s : Bool) :
    Measurable (fun x=>spinCos θ (spinAngle U ε u s x)) := by
  have ha := angle_meas U ε u hu s
  apply (sinc_angle_meas U ε θ u hu s).mul
  fun_prop

theorem rotated_cost_tendsto (U ε : ℝ) (u : ℝ→ℝ) (hu : Measurable u)
    (occ slope : Bool→ℝ→ℝ)
    (hI : ∀ s, Integrable (fun x=>2*occ s x*slope s x*(u x)^2) (Jmeasure U)) :
    Tendsto (rotatedCost U ε u occ slope) (𝓝[≠] (0:ℝ)) (𝓝 (linearCost U u occ slope)) := by
  unfold rotatedCost linearCost
  apply tendsto_finset_sum
  intro s _
  apply integral_with_tangent_factor (Jmeasure U) _ (hI s)
  · intro t
    exact ((sinc_angle_meas U ε t u hu s).pow_const 2).aestronglyMeasurable
  · intro t x
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (spinSinc_bound _ _)
  · intro x
    simpa using (spinSinc_limit (spinAngle U ε u s x)).pow 2

end OverhauserActual

namespace OverhauserActual

def exchangeCore (ε : ℝ) (u : ℝ→ℝ) (occ : Bool→ℝ→ℝ) (K : Bool→Bool→ℝ→ℝ→ℝ)
    (s t : Bool) (p : ℝ×ℝ) :=
  occ s p.1*occ t p.2*(ε/(2*Real.pi)*K s t p.1 p.2)*u p.1*u p.2

theorem rotated_gain_tendsto (U ε : ℝ) (u : ℝ→ℝ) (hu : Measurable u)
    (occ : Bool→ℝ→ℝ) (K : Bool→Bool→ℝ→ℝ→ℝ)
    (hI : ∀ s t, Integrable (exchangeCore ε u occ K s t) ((Jmeasure U).prod (Jmeasure U))) :
    Tendsto (rotatedGain U ε u occ K) (𝓝[≠] (0:ℝ)) (𝓝 (exchangeGain U ε u occ K)) := by
  unfold rotatedGain exchangeGain
  apply tendsto_finset_sum
  intro s _
  apply tendsto_finset_sum
  intro t _
  let R := fun θ (p : ℝ × ℝ) =>
    spinCos θ (spinAngle U ε u s p.1)*spinCos θ (spinAngle U ε u t p.2)
  have hR (θ : ℝ) : Measurable (R θ) := ((cos_angle_meas U ε θ u hu s).comp measurable_fst).mul
    ((cos_angle_meas U ε θ u hu t).comp measurable_snd)
  have hB (θ : ℝ) (p : ℝ×ℝ) : |R θ p|≤1 := by
    unfold R
    rw [abs_mul]
    exact (mul_le_mul (spinCos_bound _ _) (spinCos_bound _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hT (p : ℝ×ℝ) : Tendsto (fun θ=>R θ p) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
    simpa [R] using (spinCos_limit (spinAngle U ε u s p.1)).mul (spinCos_limit (spinAngle U ε u t p.2))
  have J : IsFiniteMeasure (Jmeasure U) := by unfold Jmeasure; infer_instance
  have hp := integral_with_tangent_factor ((Jmeasure U).prod (Jmeasure U)) (exchangeCore ε u occ K s t)
    (hI s t) R (fun θ => (hR θ).aestronglyMeasurable) hB hT
  have hRT (θ : ℝ) : Integrable (fun p => exchangeCore ε u occ K s t p * R θ p)
      ((Jmeasure U).prod (Jmeasure U)) := by
    apply (hI s t).mono ((hI s t).aestronglyMeasurable.mul (hR θ).aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun p => ?_
    change ‖exchangeCore ε u occ K s t p * R θ p‖ ≤ ‖exchangeCore ε u occ K s t p‖
    rw [norm_mul,Real.norm_eq_abs (R θ p)]
    exact (mul_le_mul_of_nonneg_left (hB θ p) (norm_nonneg _)).trans_eq (mul_one _)
  have hbase := integral_prod _ (hI s t)
  change Tendsto _ _ (𝓝 ((1/Real.pi)*(∫ x, ∫ y, exchangeCore ε u occ K s t (x,y) ∂Jmeasure U ∂Jmeasure U)))
  rw [←hbase]
  apply (hp.const_mul (1/Real.pi)).congr
  intro θ
  rw [integral_prod _ (hRT θ)]
  rfl

end OverhauserActual

namespace OverhauserActual

lemma spinSinc_mul (θ a : ℝ) (hθ : θ≠0) :
    Real.sin (θ*a)=θ*a*spinSinc θ a := by
  by_cases ha : a=0
  · simp [ha,spinSinc]
  · rw [spinSinc,if_neg ha]
    field_simp

lemma spinCos_mul (θ a : ℝ) (hθ : θ≠0) :
    Real.sin (θ*a)*Real.cos (θ*a)=θ*a*spinCos θ a := by
  rw [spinCos,←mul_assoc,←spinSinc_mul θ a hθ]

def signedSpinAngle (n₁ n₂ a : ℝ) := if n₁<n₂ then -a else a

theorem selected_rotation_exchange_exact (n₁ n₂ a θ : ℝ) (hθ : θ≠0) :
    (block n₁ n₂ (θ*signedSpinAngle n₁ n₂ a)) 0 1 =
      |n₁-n₂| *θ*a*spinCos θ a := by
  rw [block_entries]
  change (n₁-n₂)*Real.sin (θ*signedSpinAngle n₁ n₂ a)*
    Real.cos (θ*signedSpinAngle n₁ n₂ a) = _
  by_cases hh : n₁<n₂
  · rw [signedSpinAngle,if_pos hh,mul_neg,Real.sin_neg,Real.cos_neg,abs_of_neg (sub_neg.mpr hh)]
    have hx := congrArg (fun v : ℝ => -(n₁-n₂)*v) (spinCos_mul θ a hθ)
    nlinarith only [hx]
  · rw [signedSpinAngle,if_neg hh,abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hh)),
      mul_assoc,spinCos_mul θ a hθ]
    ring

theorem selected_rotation_cost_exact (n₁ n₂ e₁ e₂ a θ : ℝ) (hθ : θ≠0) :
    fockCost n₁ n₂ e₁ e₂ (θ*signedSpinAngle n₁ n₂ a) =
      θ^2*(n₁-n₂)*(e₂-e₁)*a^2*(spinSinc θ a)^2 := by
  rw [fockCost_exact]
  by_cases hh : n₁<n₂
  · rw [signedSpinAngle,if_pos hh,mul_neg,Real.sin_neg,neg_sq,spinSinc_mul θ a hθ]
    ring
  · rw [signedSpinAngle,if_neg hh,spinSinc_mul θ a hθ]
    ring

end OverhauserActual
