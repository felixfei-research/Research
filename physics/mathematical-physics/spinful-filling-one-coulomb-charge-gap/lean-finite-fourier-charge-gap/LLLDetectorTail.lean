import LLLGramOperator

open MeasureTheory
namespace LLLCharge
noncomputable section

def sampleConst := Real.sqrt Hconst * (36*Real.exp 1)

theorem actual_periodized_sample_bound (n : ℕ) {L a x : ℝ}
    (hL : 1≤L) (hx : |x|≤L/2) :
    |periodize L a n x| ≤ Real.sqrt a*sampleConst*((n:ℝ)+2)^2 := by
  let B : ℝ := (n:ℝ)+2
  have b1 : 1≤B := by dsimp [B]; have H := Nat.cast_nonneg (α := ℝ) n; linarith
  have bc : 0≤oscEnvelopeConstant n := Real.sqrt_nonneg _
  have c0 : 0<oscEnvelopeRate n := by unfold oscEnvelopeRate; positivity
  have c1 : oscEnvelopeRate n≤1 := by
    unfold oscEnvelopeRate
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have C : oscEnvelopeConstant n ≤ Real.sqrt Hconst * B := by
    unfold oscEnvelopeConstant Hconst
    rw [← Real.sqrt_sq (show 0≤B by linarith),← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (by dsimp [B]; nlinarith [sq_nonneg ((n:ℝ)+1)]) (by positivity)
  obtain ⟨Hg,Hb⟩ := alias_explicit_grid_bound c0 hL hx
  have H : (∑' k : ℤ, |oscillator n (x+(k:ℝ)*L)|) ≤
      oscEnvelopeConstant n*imageGridBound (oscEnvelopeRate n) := by
    have K := (periodized_samples_absolutely_summable hL hx n).tsum_le_tsum
      (fun k : ℤ => oscillator_abs_gaussian_envelope n (x+(k:ℝ)*L)) (Hg.mul_left (oscEnvelopeConstant n))
    rw [tsum_mul_left] at K
    exact K.trans (mul_le_mul_of_nonneg_left Hb bc)
  have I : imageGridBound (oscEnvelopeRate n) ≤ (36*Real.exp 1)*B := by
    refine (imageGridBound_linear_inv c0).trans ?_
    have E : 4/oscEnvelopeRate n = 4*(4*(n:ℝ)+6) := by unfold oscEnvelopeRate; field_simp
    rw [E]
    have J : (2:ℝ)*(1+4*(4*(n:ℝ)+6)) ≤ 36*B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have A := mul_le_mul J (Real.exp_le_exp.mpr c1) (Real.exp_pos _).le
      (show 0≤36*B by positivity)
    convert A using 1 <;> ring
  have HS : Summable (fun k : ℤ => ‖oscillator n (x+(k:ℝ)*L)‖) := by
    simpa [Real.norm_eq_abs] using periodized_samples_absolutely_summable hL hx n
  have Ho : |∑' k : ℤ, oscillator n (x+(k:ℝ)*L)| ≤ ∑' k : ℤ, |oscillator n (x+(k:ℝ)*L)| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm HS
  unfold periodize
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg a)
  refine Ho.trans (H.trans ?_)
  have G := mul_le_mul C I (by unfold imageGridBound; positivity)
    (show 0≤Real.sqrt Hconst*B by positivity)
  convert G using 1 <;> unfold sampleConst <;> dsimp [B] <;> ring

#print axioms actual_periodized_sample_bound
end
end LLLCharge

namespace LLLCharge
noncomputable section

theorem polynomial_geometric_majorant {r ρ : ℝ} (hr : 0<r) (hρ : r<ρ) :
    ∃ K : ℝ, 0≤K ∧ ∀ n : ℕ, r^n*((n:ℝ)+2)^4 ≤ K*ρ^n := by
  have hρ0 : 0<ρ := hr.trans hρ
  let q := r/ρ
  have hq0 : 0<q := div_pos hr hρ0
  have hq1 : q<1 := (div_lt_one hρ0).mpr hρ
  let c := -Real.log q
  have hc : 0<c := neg_pos.mpr (Real.log_neg hq0 hq1)
  let f := fun n : ℕ => ((n:ℝ)+2)^4*q^n
  have hf : Summable f := by
    have H := ((summable_nat_add_iff 2).mpr
      (Real.summable_pow_mul_exp_neg_nat_mul 4 hc)).mul_left (Real.exp (2*c))
    apply H.congr
    intro n
    dsimp [f]
    have Eq : q^n = Real.exp (-c*(n:ℝ)) := by
      rw [show -c=Real.log q by dsimp [c]; ring, mul_comm, Real.exp_nat_mul, Real.exp_log hq0]
    rw [Eq,Nat.cast_add,Nat.cast_ofNat]
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  refine ⟨∑' n, f n, tsum_nonneg (by intro n; dsimp [f]; positivity), ?_⟩
  intro n
  have H := mul_le_mul_of_nonneg_right
    (hf.le_tsum n (fun m _ => by dsimp [f]; positivity)) (pow_nonneg hρ0.le n)
  refine H.trans_eq' ?_
  dsimp [f,q]
  have E : (r/ρ)^n*ρ^n=r^n := by rw [← mul_pow,div_mul_cancel₀ _ hρ0.ne']
  rw [mul_assoc,E,mul_comm]

/-- The actual periodized detector's omitted modes have a geometric
tail, uniformly in the flux geometry and the two sample coordinates. -/
theorem actual_periodized_detector_tail {r ρ : ℝ} (hr : 0<r) (hρ : r<ρ) (hρ' : ρ<1) :
    ∃ C : ℝ, 0≤C ∧ ∀ (J : ℕ) (L a x y : ℝ), 1≤L → 0≤a → |x|≤L/2 → |y|≤L/2 →
      let f := fun n : ℕ => r^(J+n)*|periodize L a (J+n) x * periodize L a (J+n) y|
      Summable f ∧ (∑' n, f n) ≤ a*C*ρ^J := by
  obtain ⟨K,hK,hp⟩ := polynomial_geometric_majorant hr hρ
  have hρ0 : 0<ρ := hr.trans hρ
  let C := sampleConst^2*K/(1-ρ)
  refine ⟨C,div_nonneg (mul_nonneg (sq_nonneg _) hK) (sub_nonneg.mpr hρ'.le),?_⟩
  intro J L a x y hL ha hx hy f
  have H (n : ℕ) : f n ≤ a*sampleConst^2*K*ρ^J*ρ^n := by
    dsimp [f]
    rw [abs_mul]
    have G := mul_le_mul (actual_periodized_sample_bound (a := a) (J+n) hL hx)
      (actual_periodized_sample_bound (a := a) (J+n) hL hy) (abs_nonneg _) (by unfold sampleConst; positivity)
    have W := mul_le_mul_of_nonneg_left G (pow_nonneg hr.le (J+n))
    refine W.trans ?_
    have E : Real.sqrt a * sampleConst * ((↑(J+n):ℝ)+2)^2 *
        (Real.sqrt a * sampleConst * ((↑(J+n):ℝ)+2)^2)
          = a*sampleConst^2*((↑(J+n):ℝ)+2)^4 := by
      have hh := Real.sq_sqrt ha
      linear_combination sampleConst^2*((↑(J+n):ℝ)+2)^4*hh
    rw [E]
    have Ht := mul_le_mul_of_nonneg_left (hp (J+n)) (by positivity : 0≤a*sampleConst^2)
    simp only [pow_add] at Ht ⊢
    convert Ht using 1 <;> ring
  have Hgeo := hasSum_geometric_of_lt_one hρ0.le hρ'
  have HG := Hgeo.summable.mul_left (a*sampleConst^2*K*ρ^J)
  have HS := Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hr.le _) (abs_nonneg _)) H HG
  refine ⟨HS,?_⟩
  have G := HS.tsum_le_tsum H HG
  rw [tsum_mul_left,Hgeo.tsum_eq] at G
  exact G.trans_eq (by dsimp [C]; ring)

#print axioms actual_periodized_detector_tail
end
end LLLCharge

namespace LLLCharge
noncomputable section

theorem logarithmic_tail_power {ρ D : ℝ} (hρ : 0<ρ) (hρ' : ρ<1) (hD : 0≤D)
    {M : ℕ} (hM : 1≤M) :
    ρ^(logWindow (D/(-Real.log ρ)) M) ≤ (M:ℝ)^(-D) := by
  have hM' : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have b : 0< -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ')
  have H := Nat.le_ceil (D/(-Real.log ρ)*Real.log (M:ℝ))
  change D/(-Real.log ρ)*Real.log (M:ℝ) ≤ (logWindow (D/(-Real.log ρ)) M:ℝ) at H
  have J := mul_le_mul_of_nonneg_right H b.le
  have E : D / (-Real.log ρ) * Real.log (M:ℝ) * -Real.log ρ = D*Real.log (M:ℝ) := by
    have Hn := (Real.log_neg hρ hρ').ne
    field_simp
  rw [E] at J
  rw [← Real.exp_log (pow_pos hρ _),Real.log_pow,Real.rpow_def_of_pos hM']
  apply Real.exp_le_exp.mpr
  linarith

/-- Choosing a concrete logarithmic window gives the actual periodized
operator's discarded entries an arbitrarily prescribed algebraic decay. -/
theorem actual_log_detector_tail_power {r ρ D : ℝ}
    (hr : 0<r) (hρ : r<ρ) (hρ' : ρ<1) (hD : 0≤D) :
    ∃ C : ℝ, 0≤C ∧ ∀ (M : ℕ), 1≤M →
      ∀ (L a x y : ℝ), 1≤L → 0≤a → |x|≤L/2 → |y|≤L/2 →
      let J := logWindow (D/(-Real.log ρ)) M
      let f := fun n : ℕ => r^(J+n)*|periodize L a (J+n) x * periodize L a (J+n) y|
      Summable f ∧ (∑' n, f n) ≤ a*C*(M:ℝ)^(-D) := by
  obtain ⟨C,hC,H⟩ := actual_periodized_detector_tail hr hρ hρ'
  refine ⟨C,hC,?_⟩
  intro M hM L a x y hL ha hx hy J f
  obtain ⟨S,B⟩ := H J L a x y hL ha hx hy
  exact ⟨S,B.trans (mul_le_mul_of_nonneg_left
    (logarithmic_tail_power (hr.trans hρ) hρ' hD hM) (mul_nonneg ha hC))⟩

#print axioms actual_log_detector_tail_power
end
end LLLCharge
