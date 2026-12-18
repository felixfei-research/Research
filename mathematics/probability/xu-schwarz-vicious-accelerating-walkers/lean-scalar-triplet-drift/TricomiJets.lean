import TricomiEnvelope

open Real Set Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace XuSchwarz

theorem integrable_gamma_mul_of_bounded_deriv {a q : ℝ} (ha : 0<a) {f : ℝ → ℝ}
    (hF : Differentiable ℝ f) {C : ℝ} (hC : ∀ x, |deriv f x| ≤ C) :
    IntegrableOn (fun t => gammaWeight a t * f (q*t)) (Ioi 0) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hγ : ContinuousOn (gammaWeight a) (Ioi 0) :=
    continuous_neg.rexp.continuousOn.mul (fun t ht =>
      (continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))).continuousWithinAt)
  have hM : AEStronglyMeasurable (fun t => gammaWeight a t * f (q*t)) μ :=
    ((hγ).mul (hF.continuous.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hI : Integrable (fun t => |f 0| * gammaWeight a t + C*|q| * gammaWeight (a+1) t) μ :=
    ((gammaWeight_integrable ha).const_mul _).add ((gammaWeight_integrable (by linarith : 0<a+1)).const_mul _)
  refine hI.mono' hM ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  have ht' : 0<t := ht
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := univ)
    (fun x _ => hF x) (fun x _ => by simpa only [Real.norm_eq_abs] using hC x)
    convex_univ (mem_univ (0:ℝ)) (mem_univ (q*t))
  simp only [Real.norm_eq_abs,sub_zero,abs_mul,abs_of_pos ht'] at hb
  have hb2 : |f (q*t)| ≤ |f 0|+C * (|q| * t) := by
    have HH := abs_add_le (f (q*t)-f 0) (f 0)
    rw [sub_add_cancel] at HH
    linarith
  have hgp : 0 ≤ gammaWeight a t := mul_nonneg (exp_pos _).le (rpow_nonneg ht'.le _)
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hgp]
  rw [← gammaWeight_mul a ht']
  calc
    gammaWeight a t * |f (q*t)| ≤ gammaWeight a t * (|f 0|+C * (|q| * t)) :=
      mul_le_mul_of_nonneg_left hb2 hgp
    _ = _ := by ring

def jet (a c : ℝ) (n : ℕ) (q : ℝ) : ℝ :=
  (∫ t in Ioi 0, gammaWeight (a+n) t * iteratedDeriv n (powerExtension c) (q*t)) / Gamma a

theorem jet_hasDerivAt {a c : ℝ} (ha : 0<a) (hc : c≤1) (n : ℕ) (q : ℝ) :
    HasDerivAt (jet a c n) (jet a c (n+1) q) q := by
  have hlt : ((n:ℕ):WithTop ℕ∞) < ∞ := by exact_mod_cast (ENat.coe_lt_top n)
  have hdiff := (powerExtension_contDiff c).differentiable_iteratedDeriv n hlt
  have hC : Continuous (deriv (iteratedDeriv n (powerExtension c))) := by
    rw [← iteratedDeriv_succ]
    exact (powerExtension_contDiff c).continuous_iteratedDeriv (n+1)
      (by exact_mod_cast (show ((n+1:ℕ):ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨C,hB⟩ := powerExtension_deriv_bound hc n
  have hB' : ∀ x, |deriv (iteratedDeriv n (powerExtension c)) x| ≤ C := by
    rw [← iteratedDeriv_succ]
    exact hB
  have hpos : 0 < a+(n:ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n)
  have HI := integrable_gamma_mul_of_bounded_deriv (q := q) hpos hdiff hB'
  have H := (integral_gamma_deriv hpos hdiff hC hB' HI).div_const (Gamma a)
  simpa only [jet, Nat.cast_succ, ← add_assoc, iteratedDeriv_succ] using H

theorem scaledSmoothU_jet (a c : ℝ) : scaledSmoothU a c = jet a c 0 := by
  funext q
  simp [jet,scaledSmoothU,gammaWeight,iteratedDeriv_zero]

theorem scaledSmoothU_iteratedDeriv {a c : ℝ} (ha : 0<a) (hc : c≤1) (n : ℕ) :
    iteratedDeriv n (scaledSmoothU a c) = jet a c n := by
  induction n with
  | zero => rw [iteratedDeriv_zero,scaledSmoothU_jet]
  | succ n IH =>
    rw [iteratedDeriv_succ,IH]
    exact funext fun q => (jet_hasDerivAt ha hc n q).deriv

theorem scaledSmoothU_deriv_zero {a c : ℝ} (ha : 0<a) (hc : c≤1) :
    deriv (scaledSmoothU a c) 0 = a*c := by
  rw [← iteratedDeriv_one,scaledSmoothU_iteratedDeriv ha hc]
  unfold jet
  simp only [Nat.cast_one,zero_mul,iteratedDeriv_one,powerExtension_deriv_zero,
    integral_mul_const,gammaWeight]
  rw [← Gamma_eq_integral (by linarith : 0<a+1),Gamma_add_one ha.ne']
  field_simp [(Gamma_pos_of_pos ha).ne']

#print axioms scaledSmoothU_iteratedDeriv
#print axioms scaledSmoothU_deriv_zero
end XuSchwarz
