import ExactQuotient
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set
open scoped BigOperators ComplexConjugate
noncomputable section
namespace SphericalFH

theorem capNorm_pos_of_integrable (N : ℕ) (a : ℝ) (i : ℕ)
    (hi : Integrable (fun z : ℂ => ‖z‖ ^ (2*i) * capWeight N a z)) :
    0 < capNorm N a i := by
  unfold capNorm
  apply (integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (by positivity)
    (capWeight_pos N a z).le) hi).2
  refine (Metric.isOpen_ball.measure_pos (volume : Measure ℂ) (show (Metric.ball (1:ℂ) (1/2)).Nonempty from ⟨1,Metric.mem_ball_self (by norm_num)⟩)).trans_le (measure_mono ?_)
  intro z hz
  have hz' : z ≠ 0 := by
    intro h
    subst z
    have HH : dist (0:ℂ) 1 < 1/2 := hz
    norm_num at HH
  exact (mul_pos (pow_pos (norm_pos_iff.mpr hz') _) (capWeight_pos N a z)).ne'

theorem capNorm_pos_of_gram_integrable {N : ℕ} (a : ℝ) (i : Fin N)
    (h : Integrable (fun z : ℂ => z^(i:ℕ) * conj z^(i:ℕ) * Complex.ofReal (capWeight N a z))) :
    0 < capNorm N a i := by
  apply capNorm_pos_of_integrable
  have H := h.norm
  refine H.congr (Filter.Eventually.of_forall fun z=>?_ )
  simp only [norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (capWeight_pos N a z).le,pow_mul]
  ring

theorem finite_microscopic_eq5_no_assumed_positivity {ι : Type*} [Fintype ι] (N : ℕ) (hN : 0 < N)
    (γ : ι → ℝ) (c : ι → ℂ)
    (hq : ∀ i j : Fin N, Integrable fun z : ℂ =>
        z ^ (i:ℕ)*conj z ^ (j:ℕ)*Complex.ofReal (multiWeight N γ c z))
    (hw : ∀ i j : Fin N, Integrable fun z : ℂ =>
        z ^ (i:ℕ)*conj z ^ (j:ℕ)*Complex.ofReal (capWeight N (chargeSum γ) z)) :
    partition (n := N) (microscopicInserted N γ c) /
      partition (n := N) (microscopicCapped N (chargeSum γ)) =
        Complex.ofReal ((locationPrefactor N γ c)^N) * (capNormalizedGram N γ c).det :=
    finite_microscopic_eq5 N hN γ c hq hw
      (fun i => capNorm_pos_of_gram_integrable (chargeSum γ) i (hw i i))
#print axioms finite_microscopic_eq5_no_assumed_positivity
end SphericalFH
end

noncomputable section
namespace SphericalFH
open MeasureTheory Set

theorem cap_le_base_weight (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    capWeight N a z ≤ microscopicBaseWeight N z := by
  have hb : 0 < base N z := by unfold base radiusSq; positivity
  have hcb : base N z ≤ cap N z := le_max_right _ _
  have H := Real.rpow_le_rpow_of_nonpos hb hcb (neg_nonpos.mpr ha)
  unfold capWeight microscopicBaseWeight
  calc
    _ ≤ base N z ^ (-(N:ℝ)-1+a) * base N z ^ (-a) :=
      mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hb.le _)
    _ = _ := by rw [← Real.rpow_add hb]; congr 1; ring

theorem moment_times_base_bound {N : ℕ} (hN : 0 < N)
    (i j : Fin N) (z : ℂ) :
    ‖z‖ ^ ((i:ℕ)+(j:ℕ)) * microscopicBaseWeight N z ≤
        (N:ℝ)^(N+1) * (1+‖z‖^2)^(-(2:ℝ)) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hb : 0 < base N z := by unfold base radiusSq; positivity
  have hx : (N:ℝ)*base N z = N+‖z‖^2 := by
    unfold base radiusSq
    field_simp [hN'.ne']
  let r := max 1 ‖z‖
  have hr : 1 ≤ r := le_max_left _ _
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hr2 : r^2 ≤ (N:ℝ)*base N z := by
    rw [hx]
    rcases le_total ‖z‖ 1 with h|h
    · have H : r = 1 := max_eq_left h
      rw [H]; nlinarith [sq_nonneg ‖z‖]
    · have H : r = ‖z‖ := max_eq_right h
      rw [H]; linarith
  have hk : (i:ℕ)+(j:ℕ) ≤ 2*(N-1) := by omega
  have hpow : ‖z‖ ^ ((i:ℕ)+(j:ℕ)) ≤ ((N:ℝ)*base N z)^(N-1) := calc
    _ ≤ r^((i:ℕ)+(j:ℕ)) := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ r^(2*(N-1)) := pow_le_pow_right₀ hr hk
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hr2 _
  have hbb : (1+‖z‖^2) / N ≤ base N z := by
    unfold base radiusSq
    rw [add_div]
    have h := (div_le_one hN').2 hN1
    linarith
  have hbb0 : 0 < (1+‖z‖^2)/(N:ℝ) := by positivity
  have Hbb := Real.rpow_le_rpow_of_nonpos hbb0 hbb (by norm_num : (-2:ℝ) ≤ 0)
  have e1 : ((N:ℝ)*base N z)^(N-1) * microscopicBaseWeight N z =
      (N:ℝ)^(N-1) * base N z^(-(2:ℝ)) := by
    unfold microscopicBaseWeight
    rw [mul_pow,mul_assoc,← Real.rpow_natCast (base N z),← Real.rpow_add hb]
    congr 2
    rw [Nat.cast_sub hN]
    ring
  have e2 : ((1+‖z‖^2)/(N:ℝ))^(-(2:ℝ)) = (N:ℝ)^2 * (1+‖z‖^2)^(-(2:ℝ)) := by
    rw [Real.div_rpow (by positivity) hN'.le,Real.rpow_neg hN'.le,div_inv_eq_mul,
      Real.rpow_two]
    ring
  calc
    _ ≤ ((N:ℝ)*base N z)^(N-1) * microscopicBaseWeight N z :=
      mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hb.le _)
    _ = _ := e1
    _ ≤ (N:ℝ)^(N-1) * (((1+‖z‖^2)/(N:ℝ))^(-(2:ℝ))) :=
      mul_le_mul_of_nonneg_left Hbb (by positivity)
    _ = _ := by
      rw [e2,← mul_assoc,← pow_add]
      congr 2
      omega

theorem cap_mixed_integrable (N : ℕ) (hN : 0 < N) (a : ℝ) (ha : 0 ≤ a) (i j : Fin N) :
    Integrable (fun z : ℂ => z^(i:ℕ)*conj z^(j:ℕ)*Complex.ofReal (capWeight N a z)) := by
  have Hi : Integrable (fun z : ℂ => (1+‖z‖^2)^(-(2:ℝ))) := by
    convert integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := (volume : Measure ℂ)) (r := 4)
      (by rw [Complex.finrank_real_complex]; norm_num) using 1 <;> norm_num
  apply (Hi.const_mul ((N:ℝ)^(N+1))).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold capWeight cap base radiusSq
    fun_prop
  · simp only [norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (capWeight_pos N a z),← pow_add]
    exact (mul_le_mul_of_nonneg_left (cap_le_base_weight N ha z) (pow_nonneg (norm_nonneg _) _)).trans
      (moment_times_base_bound hN i j z)

#print axioms cap_mixed_integrable
end SphericalFH
end
