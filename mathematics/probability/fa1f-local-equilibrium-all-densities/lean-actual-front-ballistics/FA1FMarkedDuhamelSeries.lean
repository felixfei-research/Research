import FA1FMarkedPoissonClockAlgebra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace FA1FFront
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev End (E) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

lemma genericExpCont (A : End E) : Continuous (fun t : ℝ=>NormedSpace.exp ℝ (t • A)) :=
  continuous_iff_continuousAt.mpr (fun s=>(hasDerivAt_exp_smul_const A s).continuousAt)

lemma genericClockExpNorm [Nontrivial E] (A : End E) :
    ‖NormedSpace.exp ℝ A‖≤Real.exp ‖A‖ := by
  rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=End E)),
    Real.exp_eq_exp_ℝ,congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ))]
  have H : ∀ k : ℕ, ‖(k.factorial:ℝ)⁻¹ • A^k‖≤‖A‖^k/(k.factorial:ℝ) := by
    intro k
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),←div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (norm_pow_le _ _) (by positivity)
  have HH : Summable (fun k : ℕ => ‖A‖^k/(k.factorial:ℝ)) := by
    simpa [div_eq_inv_mul,NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable' (𝕂:=ℝ) ‖A‖)
  have Hsum := HH.of_nonneg_of_le (fun _=>norm_nonneg _) H
  exact (norm_tsum_le_tsum_norm Hsum).trans (Hsum.tsum_le_tsum H HH)

/-- Bounded-generator Duhamel formula with the actual boundary operator as
insertion (not as a replacement of the full recursive process). -/
lemma generic_clock_duhamel (A B : End E) (t : ℝ) :
    NormedSpace.exp ℝ (t • (A+B)) = NormedSpace.exp ℝ (t • A) +
      ∫ s in 0..t, NormedSpace.exp ℝ (s • A)*B*NormedSpace.exp ℝ ((t-s) • (A+B)) := by
  let Q : ℝ→End E := fun s=>NormedSpace.exp ℝ (s • A)
  let P : ℝ→End E := fun s=>NormedSpace.exp ℝ (s • (A+B))
  have HA : Continuous Q := genericExpCont A
  have HB : Continuous P := genericExpCont (A+B)
  have Hd (s : ℝ) : HasDerivAt (fun r => Q r*P (t-r)) (-(Q s*B*P (t-s))) s := by
    have Hs : HasDerivAt (fun r : ℝ=>t-r) (-1:ℝ) s := by
      simpa only [zero_sub] using ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have Hp := (hasDerivAt_exp_smul_const' (A+B) (t-s)).scomp s Hs
    have Hq := hasDerivAt_exp_smul_const A s
    have Hk := Hq.mul Hp
    simp only [one_smul,neg_smul] at Hk
    convert Hk using 1
    · change -(Q s*B*P (t-s)) = (Q s*A)*P (t-s) + Q s * -((A+B)*P (t-s))
      noncomm_ring
  have Hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _=>Hd s) ((((HA.mul continuous_const).mul
      (HB.comp (continuous_const.sub continuous_id))).neg).intervalIntegrable (μ:=volume) 0 t)
  change P t = Q t + ∫ s in 0..t, Q s*B*P (t-s)
  rw [intervalIntegral.integral_neg] at Hi
  simp only [sub_self,sub_zero, Q, P, zero_smul, NormedSpace.exp_zero, one_mul,mul_one] at Hi
  change -(∫ s in 0..t, Q s*B*P (t-s))=Q t-P t at Hi
  calc
    P t = Q t - (Q t - P t) := by abel
    _ = Q t + ∫ s in 0..t, Q s*B*P (t-s) := by rw [← Hi]; abel

/-- Time-ordered repeated insertions. The base may be the interior kernel
or the full kernel, yielding the exact residual after finite expansion. -/
def clockConvolve (A B : End E) (F : ℝ→End E) (t : ℝ) : End E :=
  ∫ s in 0..t, NormedSpace.exp ℝ (s • A)*B*F (t-s)

def clockIter (A B : End E) (F : ℝ→End E) : ℕ→ℝ→End E
  | 0 => F
  | k+1 => clockConvolve A B (clockIter A B F k)

lemma clockConvolve_continuous (A B : End E) {F : ℝ→End E} (hF : Continuous F) :
    Continuous (clockConvolve A B F) := by
  unfold clockConvolve
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous ?_ continuous_id
  exact (((genericExpCont A).comp continuous_snd).mul continuous_const).mul
    (hF.comp (continuous_fst.sub continuous_snd))

lemma clockConvolve_add (A B : End E) {F G : ℝ→End E} (hF : Continuous F) (hG : Continuous G)
    (t : ℝ) : clockConvolve A B (F+G) t = clockConvolve A B F t+clockConvolve A B G t := by
  unfold clockConvolve
  simp_rw [Pi.add_apply,mul_add]
  have HC (W : ℝ→End E) (hW : Continuous W) :
      Continuous (fun s : ℝ=>NormedSpace.exp ℝ (s • A)*B*W (t-s)) :=
    ((genericExpCont A).mul (continuous_const (y:=B))).mul
      (hW.comp (continuous_const.sub (continuous_id : Continuous (fun s : ℝ=>s))))
  exact intervalIntegral.integral_add ((HC F hF).intervalIntegrable (μ:=volume) 0 t)
    ((HC G hG).intervalIntegrable (μ:=volume) 0 t)

lemma clockIter_continuous (A B : End E) {F : ℝ→End E} (hF : Continuous F) (k : ℕ) :
    Continuous (clockIter A B F k) := by
  induction k with
  | zero => exact hF
  | succ k ih => exact clockConvolve_continuous A B ih

lemma clockIter_add (A B : End E) {F G : ℝ→End E} (hF : Continuous F) (hG : Continuous G) (k : ℕ) :
    clockIter A B (F+G) k = clockIter A B F k+clockIter A B G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    change clockConvolve A B (clockIter A B (F+G) k) t=_
    rw [ih]
    exact clockConvolve_add A B (clockIter_continuous A B hF k) (clockIter_continuous A B hG k) t

omit [CompleteSpace E] in
lemma clockIter_shift (A B : End E) (F : ℝ→End E) (k : ℕ) :
    clockIter A B (clockConvolve A B F) k = clockIter A B F (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change clockConvolve A B (clockIter A B (clockConvolve A B F) k) =
      clockConvolve A B (clockIter A B F (k+1))
    rw [ih]


lemma clockIter_norm_bound (A B : End E) (F : ℝ→End E) {M T : ℝ}
    (hM : 0≤M) (hA : ∀ (s : ℝ), 0≤s → ‖NormedSpace.exp ℝ (s • A)‖≤1) (hB : ‖B‖≤1)
    (hF : ∀ s∈Set.Icc 0 T, ‖F s‖≤M) (k : ℕ) (t : ℝ) (ht : 0≤t) (htT : t≤T) :
    ‖clockIter A B F k t‖≤ M*t^k/(k.factorial:ℝ) := by
  induction k generalizing t with
  | zero => simpa [clockIter] using hF t ⟨ht,htT⟩
  | succ k ih =>
    change ‖clockConvolve A B (clockIter A B F k) t‖ ≤ _
    unfold clockConvolve
    let g := fun s : ℝ=>M*(t-s)^k/(k.factorial:ℝ)
    have hG : Continuous g := ((continuous_const (y:=M)).mul
      (((continuous_const (y:=t)).sub (continuous_id : Continuous (fun s : ℝ=>s))).pow k)).div_const _
    apply (intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hG.intervalIntegrable (μ:=volume) 0 t)).trans_eq
    · simp only [g,div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ=>x^k), sub_self,sub_zero,integral_pow]
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp
      simp
    · apply Eventually.of_forall
      intro s hs
      have H1 : ‖NormedSpace.exp ℝ (s • A)*B‖≤1 :=
        (norm_mul_le ..).trans (mul_le_one₀ (hA s hs.1.le) (norm_nonneg B) hB)
      apply (norm_mul_le ..).trans
      have K := ih (t-s) (sub_nonneg.mpr hs.2) (by linarith only [hs.1,htT])
      calc
        _ ≤ 1*‖clockIter A B F k (t-s)‖ := mul_le_mul_of_nonneg_right H1 (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul,g] using K

theorem clock_exp_ordered_series [Nontrivial E] (A B : End E) (t : ℝ) (ht : 0≤t)
    (hA : ∀ (s : ℝ), 0≤s → ‖NormedSpace.exp ℝ (s • A)‖≤1) (hB : ‖B‖≤1) :
    NormedSpace.exp ℝ (t • (A+B)) =
      ∑' k, clockIter A B (fun s=>NormedSpace.exp ℝ (s • A)) k t := by
  let P : ℝ→End E := fun s=>NormedSpace.exp ℝ (s • A)
  let Q : ℝ→End E := fun s=>NormedSpace.exp ℝ (s • (A+B))
  have hP : Continuous P := genericExpCont A
  have hQ : Continuous Q := genericExpCont (A+B)
  have H : Q=P+clockConvolve A B Q := funext (generic_clock_duhamel A B)
  let T := fun k=>clockIter A B P k t
  let R := fun k=>clockIter A B Q k t
  have E (k : ℕ) : R k = T k+R (k+1) := by
    have D := congrFun (congrArg (fun f=>clockIter A B f k) H) t
    change R k = clockIter A B (P+clockConvolve A B Q) k t at D
    rw [clockIter_add A B hP (clockConvolve_continuous A B hQ), clockIter_shift] at D
    exact D
  have F (k : ℕ) : Q t=(∑ a ∈ Finset.range k,T a)+R k := by
    induction k with
    | zero => simp [R,clockIter]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rw [ih,E k,add_assoc]
  let M := Real.exp (t*‖A+B‖)
  have hM : 0≤M := Real.exp_nonneg _
  have hQb (s : ℝ) (hs : s∈Set.Icc 0 t) : ‖Q s‖≤M := by
    dsimp [Q,M]
    apply (genericClockExpNorm _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
  have HR (k : ℕ) : ‖R k‖≤M*t^k/(k.factorial:ℝ) :=
    clockIter_norm_bound A B Q hM hA hB hQb k t ht le_rfl
  have HS : Summable (fun k : ℕ=>M*t^k/(k.factorial:ℝ)) := by
    have S := NormedSpace.expSeries_summable' (𝕂:=ℝ) t
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • t^k) at S
    simpa only [smul_eq_mul,inv_mul_eq_div,mul_div_assoc] using S.mul_left M
  have TR : Tendsto R atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using squeeze_zero (fun k=>norm_nonneg (R k)) HR HS.tendsto_atTop_zero)
  have HT (k : ℕ) : ‖T k‖≤1*t^k/(k.factorial:ℝ) :=
    clockIter_norm_bound A B P zero_le_one hA hB (fun s hs=>hA s hs.1) k t ht le_rfl
  have HS' : Summable (fun k : ℕ=>1*t^k/(k.factorial:ℝ)) := by
    have S := NormedSpace.expSeries_summable' (𝕂:=ℝ) t
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • t^k) at S
    simpa only [smul_eq_mul,inv_mul_eq_div, one_mul] using S
  have TS := HS'.of_norm_bounded HT
  have U := (TS.hasSum.tendsto_sum_nat).add TR
  simp only [add_zero] at U
  exact tendsto_nhds_unique tendsto_const_nhds (U.congr (fun k=>(F k).symm))

#print axioms clock_exp_ordered_series

end
end FA1FFront
