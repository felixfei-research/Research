import VirasoroDistanceEquality
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.AddCircle

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology

theorem sobolev_inverse_weights_summable {s : ℝ} (hs : 1/2 < s) :
    Summable (fun k : ℤ => (1+(k:ℝ)^2)^(-s)) := by
  have T : Summable (fun k : ℤ => |(k:ℝ)| ^ (-(2*s))) :=
    Real.summable_abs_int_rpow (b := 2*s) (by linarith)
  apply Summable.of_norm_bounded_eventually T
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with k hk
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hp : 0 < |(k:ℝ)| ^ (2:ℕ) := pow_pos (abs_pos.mpr hk') _
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (1+(k:ℝ)^2)^(-s) ≤ (|(k:ℝ)| ^ (2:ℕ))^(-s) := by
      apply Real.rpow_le_rpow_of_nonpos hp _ (by linarith)
      rw [sq_abs]
      linarith
    _ = |(k:ℝ)| ^ (-(2*s)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num


open VirasoroCollapse in
theorem weighted_coefficients_bound (s : ℝ) (hs : 1/2 < s) (u : ℝ → ℂ)
    (hE : normSq s u ≠ ∞) :
    Summable (fun k : ℤ => ‖coeff u k‖) ∧
      (∑' k : ℤ, ‖coeff u k‖) ≤
        Real.sqrt ((normSq s u).toReal) * Real.sqrt (∑' k : ℤ, (1+(k:ℝ)^2)^(-s)) := by
  let A (k : ℤ) := (1+(k:ℝ)^2)^s
  let B (k : ℤ) := (1+(k:ℝ)^2)^(-s)
  let F (k : ℤ) := Real.sqrt (A k * ‖coeff u k‖^2)
  let G (k : ℤ) := Real.sqrt (B k)
  have hA (k : ℤ) : 0 < A k := by dsimp [A]; positivity
  have hB (k : ℤ) : 0 ≤ B k := by dsimp [B]; positivity
  have hF (k : ℤ) : 0 ≤ A k * ‖coeff u k‖^2 := by positivity
  have L (k : ℤ) : F k * G k = ‖coeff u k‖ := by
    simp only [F, G, ← Real.sqrt_mul (hF k)]
    convert Real.sqrt_sq (norm_nonneg (coeff u k)) using 2
    have H : A k * B k = 1 := by
      unfold A B
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc A k * ‖coeff u k‖^2 * B k = (A k * B k) * ‖coeff u k‖^2 := by ring
      _ = _ := by rw [H,one_mul]
  have S (t : Finset ℤ) : (∑ k ∈ t, A k * ‖coeff u k‖^2) ≤ (normSq s u).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hE,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => hF k)]
    exact ENNReal.sum_le_tsum t
  have hsB : Summable B := sobolev_inverse_weights_summable hs
  let C := Real.sqrt ((normSq s u).toReal) * Real.sqrt (∑' k, B k)
  have H (t : Finset ℤ) : ∑ k ∈ t, ‖coeff u k‖ ≤ C := by
    simp_rw [← L]
    apply (Real.sum_mul_le_sqrt_mul_sqrt t F G).trans
    simp_rw [F, G, Real.sq_sqrt (hF _), Real.sq_sqrt (hB _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (S t)) (Real.sqrt_le_sqrt (hsB.sum_le_tsum t (fun k _ => hB k)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have su := summable_of_sum_le (fun _ => norm_nonneg _) H
  exact ⟨su, su.tsum_le_of_sum_le H⟩

#print axioms weighted_coefficients_bound

open VirasoroCollapse in
theorem periodic_sobolev_pointwise (s : ℝ) (hs : 1/2 < s) (u : ℝ → ℂ)
    (hu : Continuous u) (hp : Periodic u VirasoroCollapse.period) (x : ℝ)
    (hE : normSq s u ≠ ∞) :
    ‖u x‖ ≤ Real.sqrt ((normSq s u).toReal) * Real.sqrt (∑' k : ℤ, (1+(k:ℝ)^2)^(-s)) := by
  haveI : Fact (0 < VirasoroCollapse.period) := ⟨by unfold VirasoroCollapse.period; positivity⟩
  let U : C(AddCircle VirasoroCollapse.period, ℂ) :=
    ⟨hp.lift, isQuotientMap_quotient_mk'.continuous_iff.mpr (by simpa only [comp_def, Periodic.lift_coe] using hu)⟩
  have hU (y : ℝ) : U (y : AddCircle VirasoroCollapse.period) = u y := hp.lift_coe y
  have hc (k : ℤ) : fourierCoeff U k = coeff u k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
    have HT : ((VirasoroCollapse.period : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
      unfold VirasoroCollapse.period
      push_cast
      ring
    have hTwist (y : ℝ) : @fourier VirasoroCollapse.period (-k) (y : AddCircle VirasoroCollapse.period) = twist k y := by
      rw [fourier_coe_apply, HT]
      unfold twist
      push_cast
      congr 1
      field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
    simp_rw [hU, hTwist, smul_eq_mul, mul_comm (twist k _)]
    unfold coeff
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, div_eq_mul_inv, one_mul,
      div_eq_mul_inv, mul_comm]
  have H := weighted_coefficients_bound s hs u hE
  have SC : Summable (fourierCoeff U) := (summable_norm_iff.mp (by simpa only [hc] using H.1))
  have R := has_pointwise_sum_fourier_series_of_summable SC (x : AddCircle VirasoroCollapse.period)
  rw [← hU x, ← R.tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_smul, show ∀ i : ℤ, ‖@fourier VirasoroCollapse.period i (x : AddCircle VirasoroCollapse.period)‖ = 1 from fun _ => Circle.norm_coe _, mul_one, hc] using H.1
  · simpa only [norm_smul, show ∀ i : ℤ, ‖@fourier VirasoroCollapse.period i (x : AddCircle VirasoroCollapse.period)‖ = 1 from fun _ => Circle.norm_coe _, mul_one, hc] using H.2

#print axioms periodic_sobolev_pointwise

theorem BaseLeg.euler_periodic_inter (p : BaseLeg) {t : ℝ}
    (ht : t ∈ Ioo 0 p.duration) : Periodic (p.euler t) turn := by
  intro x
  have J : (p.lift t).inv (x+turn) = (p.lift t).inv x + turn := by
    apply (p.lift t).leftInv.injective
    rw [(p.lift t).equivariant, (p.lift t).rightInv, (p.lift t).rightInv]
  have P (y : ℝ) : p.phiT t (y+turn) = p.phiT t y := by
    have H := p.phiT_exact t ht (y+turn)
    simp_rw [(p.lift _).equivariant] at H
    exact H.unique ((p.phiT_exact t ht y).add_const turn)
  unfold BaseLeg.euler
  rw [J,P]

theorem BaseLeg.euler_continuous_slice (p : BaseLeg) {t : ℝ}
    (ht : t ∈ Icc 0 p.duration) : Continuous (p.euler t) := by
  apply Complex.continuous_ofReal.comp
  exact continuousOn_univ.mp (p.phiT_cont.comp
    (continuous_const.prodMk (p.lift t).smoothInv.continuous).continuousOn
      (fun _ _ => ⟨ht,mem_univ _⟩))

def sobolevLengthFactor (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∑' k : ℤ, (1+(k:ℝ)^2)^(-s)))

lemma sobolevLengthFactor_ne_top (s : ℝ) : sobolevLengthFactor s ≠ ∞ := ENNReal.ofReal_ne_top

lemma sobolevLengthFactor_pos {s : ℝ} (hs : 1/2 < s) : 0 < sobolevLengthFactor s := by
  unfold sobolevLengthFactor
  rw [ENNReal.ofReal_pos, Real.sqrt_pos]
  have H := (sobolev_inverse_weights_summable hs).le_tsum (0:ℤ) (fun _ _ => by positivity)
  simp only [Int.cast_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero, Real.one_rpow] at H
  linarith

theorem BaseLeg.actual_position_speed (p : BaseLeg) {s t : ℝ} (hs : 1/2 < s)
    (ht : t ∈ Ioo 0 p.duration) (x : ℝ) :
    ENNReal.ofReal ‖p.phiT t x‖ ≤ sobolevLengthFactor s * p.baseSpeed s t := by
  unfold BaseLeg.baseSpeed
  dsimp only
  by_cases hE : VirasoroCollapse.normSq s (p.euler t) = ∞
  · rw [if_pos hE, ENNReal.mul_top ((sobolevLengthFactor_pos hs).ne')]
    exact le_top
  rw [if_neg hE]
  have E := periodic_sobolev_pointwise s hs (p.euler t)
    (p.euler_continuous_slice (Ioo_subset_Icc_self ht)) (p.euler_periodic_inter ht)
    ((p.lift t).f x) hE
  simp only [BaseLeg.euler,Complex.norm_real] at E
  rw [(p.lift t).leftInv x] at E
  unfold sobolevLengthFactor
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_comm] using E

#print axioms BaseLeg.actual_position_speed

theorem BaseLeg.actual_position_length (p : BaseLeg) {s : ℝ} (hs : 1/2 < s) (x : ℝ) :
    ENNReal.ofReal ‖(p.lift p.duration).f x - (p.lift 0).f x‖ ≤
      sobolevLengthFactor s * p.length s := by
  have V : ContinuousOn (fun t => p.phiT t x) (Icc 0 p.duration) :=
    p.phiT_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,mem_univ x⟩)
  have F : ContinuousOn (fun t => (p.lift t).f x) (Icc 0 p.duration) :=
    p.phi_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht,mem_univ x⟩)
  have Vi : IntervalIntegrable (fun t => p.phiT t x) volume 0 p.duration := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le p.duration_pos.le] using V
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.duration_pos.le F (fun t ht => p.phiT_exact t ht x) Vi]
  refine (ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm p.duration_pos.le)).trans ?_
  rw [intervalIntegral.integral_of_le p.duration_pos.le, ofReal_integral_norm_eq_lintegral_enorm Vi.1,
      BaseLeg.length, ← lintegral_const_mul' _ _ (sobolevLengthFactor_ne_top s)]
  rw [← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Icc]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [ofReal_norm_eq_enorm] using p.actual_position_speed hs ht x

theorem BasePath.actual_position_length {φ ψ : SmoothLift} (p : BasePath φ ψ)
    {s : ℝ} (hs : 1/2 < s) (x : ℝ) :
    ENNReal.ofReal ‖ψ.f x-φ.f x‖ ≤ sobolevLengthFactor s * p.length s := by
  induction p with
  | nil => simp [BasePath.length]
  | @step l ψ tail IH =>
    have T := dist_triangle (ψ.f x) ((l.lift l.duration).f x) ((l.lift 0).f x)
    simp only [Real.dist_eq, ← Real.norm_eq_abs] at T
    refine (ENNReal.ofReal_le_ofReal T).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    simpa only [BasePath.length,mul_add,add_comm] using add_le_add IH (l.actual_position_length hs x)

#print axioms BasePath.actual_position_length

def circleEval (φ : SmoothLift) (x : ℝ) : AddCircle turn := (φ.f x : ℝ)

theorem circleEval_eq_of_same {φ ψ : SmoothLift} (H : SameCircleLift φ ψ) (x : ℝ) :
    circleEval φ x = circleEval ψ x := by
  obtain ⟨k,hk⟩ := H
  apply Eq.symm
  apply QuotientAddGroup.eq.mpr
  rw [add_comm, ← sub_eq_add_neg]
  change φ.f x - ψ.f x ∈ AddSubgroup.zmultiples turn
  rw [hk x, add_comm (ψ.f x), add_sub_cancel_right]
  exact ⟨k,rfl⟩

theorem same_of_circleEval_eq {φ ψ : SmoothLift} (H : ∀ x, circleEval φ x = circleEval ψ x) :
    SameCircleLift φ ψ := by
  let g (x : ℝ) := φ.f x - ψ.f x
  have hg : Continuous g := φ.smooth.continuous.sub ψ.smooth.continuous
  have Hk (x : ℝ) : g x ∈ AddSubgroup.zmultiples turn := by
    simpa only [g,sub_eq_add_neg,add_comm] using QuotientAddGroup.eq.mp ((H x).symm)
  have hz : volume (Set.range g) = 0 := by
    have hCount : (↑(AddSubgroup.zmultiples turn) : Set ℝ).Countable := Set.countable_range _
    exact (hCount.mono (by rintro _ ⟨x,rfl⟩; exact Hk x)).measure_zero _
  have const : ∀ x, g x = g 0 := by
    intro x
    have o := (isPreconnected_range hg).ordConnected
    have a : g x ∈ Set.range g := mem_range_self x
    have b : g 0 ∈ Set.range g := mem_range_self 0
    have aux (v w : ℝ) (hv : v ∈ Set.range g) (hw : w ∈ Set.range g) (h : v < w) : False := by
      have M := measure_mono (μ := volume) ((Ioo_subset_Icc_self : Ioo v w ⊆ Icc v w).trans (o.out hv hw))
      rw [hz, Real.volume_Ioo] at M
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))) M
    rcases lt_trichotomy (g x) (g 0) with L|E|R
    · exact (aux _ _ a b L).elim
    · exact E
    · exact (aux _ _ b a R).elim
  obtain ⟨k,hk⟩ := Hk 0
  exact ⟨k, fun x => (sub_eq_iff_eq_add.mp ((const x).trans hk.symm)).trans (add_comm _ _)⟩

theorem BasePath.actual_circle_position_length {φ ψ : SmoothLift} (p : BasePath φ ψ)
    {s : ℝ} (hs : 1/2 < s) (x : ℝ) :
    ENNReal.ofReal ‖circleEval ψ x-circleEval φ x‖ ≤ sobolevLengthFactor s * p.length s := by
  apply le_trans _ (p.actual_position_length hs x)
  apply ENNReal.ofReal_le_ofReal
  change ‖QuotientAddGroup.mk' (AddSubgroup.zmultiples turn) (ψ.f x) -
    QuotientAddGroup.mk' (AddSubgroup.zmultiples turn) (φ.f x)‖ ≤ _
  rw [← map_sub]
  exact QuotientAddGroup.norm_mk_le_norm

#print axioms same_of_circleEval_eq

theorem cycleBaseDistance_positive {φ ψ : CircleEndpoint} (hne : φ ≠ ψ)
    {s : ℝ} (hs : 1/2 < s) : 0 < cycleBaseDistance s φ ψ := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep φ
  obtain ⟨b, rfl⟩ := Quotient.exists_rep ψ
  have Hn : ¬ (∀ x, circleEval a x = circleEval b x) := fun H =>
    hne (Quotient.sound (same_of_circleEval_eq H))
  push_neg at Hn
  obtain ⟨x,hx⟩ := Hn
  let num := ENNReal.ofReal ‖circleEval b x - circleEval a x‖
  have qpos : 0 < num / sobolevLengthFactor s :=
    ENNReal.div_pos (by
      unfold num
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      exact not_le_of_gt (norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm))) (sobolevLengthFactor_ne_top s)
  refine qpos.trans_le ?_
  unfold cycleBaseDistance baseDistance
  apply le_iInf
  intro aa
  apply le_iInf
  intro bb
  apply le_iInf
  intro P
  apply (ENNReal.div_le_iff' (sobolevLengthFactor_pos hs).ne' (sobolevLengthFactor_ne_top s)).mpr
  have Ea := circleEval_eq_of_same (Quotient.exact aa.property) x
  have Eb := circleEval_eq_of_same (Quotient.exact bb.property) x
  have L := P.actual_circle_position_length hs x
  rw [Ea,Eb] at L
  exact L

theorem cycleBaseDistance_self (φ : CircleEndpoint) (s : ℝ) : cycleBaseDistance s φ φ = 0 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep φ
  apply le_antisymm _ bot_le
  unfold cycleBaseDistance baseDistance
  exact (iInf_le _ ⟨a,rfl⟩).trans ((iInf_le _ ⟨a,rfl⟩).trans (iInf_le _ (BasePath.nil a)))

/-- In the concrete piecewise-C¹ periodic coordinate model the zero-distance classes in
the intermediate range are exactly the central fibers. -/
theorem actual_intermediate_central_fibers (φ ψ : CircleEndpoint) (A B s : ℝ)
    (hlo : 1/2 < s) (hhi : s < 3/2) :
    cycleBottDistance s φ ψ A B = 0 ↔ φ = ψ := by
  rw [actual_circle_distance_equality φ ψ A B s (by linarith) hhi]
  constructor
  · intro H
    by_contra hn
    exact (cycleBaseDistance_positive hn hlo).ne' H
  · rintro rfl
    exact cycleBaseDistance_self φ s

#print axioms actual_intermediate_central_fibers
