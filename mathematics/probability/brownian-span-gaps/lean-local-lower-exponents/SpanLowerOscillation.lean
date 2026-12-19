import SpanPotential
import BrownianSpanActualCount
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

noncomputable def dyadicLength (n : ℕ) := Real.exp (-(n:ℝ)*Real.log 2)
noncomputable def signChoice (pos : Bool) : ℝ := if pos then 1 else -1

theorem dyadicLength_eq_invScale (n : ℕ) : dyadicLength n=invScale n := by
  unfold dyadicLength invScale
  rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem dyadicLength_pos (n : ℕ) : 0<dyadicLength n := Real.exp_pos _

theorem dyadicLength_tendsto_zero : Tendsto dyadicLength atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)*Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  refine (Real.tendsto_exp_atTop.comp h).inv_tendsto_atTop.congr (fun n=>?_ )
  change (Real.exp ((n:ℝ)*Real.log 2))⁻¹=dyadicLength n
  rw [dyadicLength,neg_mul,Real.exp_neg]

def oscillatesAt (F : ℝ→ℝ) (c γ : ℝ) (pos : Bool) (n : ℕ) (z : ℝ) : Prop :=
  ∃ k : ℕ, n≤k ∧ (k:ℝ)≤(1+γ)*n ∧
    c*Real.exp (-(k:ℝ)*Real.log 2/2) < signChoice pos*F (z-dyadicLength k)

lemma oscillatesAt_measurable {F : ℝ→ℝ} (hF : Measurable F) (c γ : ℝ) (pos : Bool) (n : ℕ) :
    MeasurableSet {z | oscillatesAt F c γ pos n z} := by
  classical
  have h : {z | oscillatesAt F c γ pos n z} =
      ⋃ k : ℕ,{z | n≤k ∧ (k:ℝ)≤(1+γ)*n ∧
        c*Real.exp (-(k:ℝ)*Real.log 2/2) < signChoice pos*F (z-dyadicLength k)} := by
    ext z
    simp [oscillatesAt]
  rw [h]; apply MeasurableSet.iUnion
  intro k
  by_cases hk : n≤k ∧ (k:ℝ)≤(1+γ)*n
  · simp only [hk.1,hk.2,true_and]
    exact measurableSet_lt measurable_const (measurable_const.mul (hF.comp (measurable_id.sub measurable_const)))
  · have hb : {z | n≤k ∧ (k:ℝ)≤(1+γ)*n ∧
          c*Real.exp (-(k:ℝ)*Real.log 2/2) < signChoice pos*F (z-dyadicLength k)}=∅ := by
      ext z; constructor
      · intro hz
        exact (hk ⟨hz.1,hz.2.1⟩).elim
      · simp
    rw [hb]
    exact MeasurableSet.empty

lemma actual_oscillation_positive_radius {F : ℝ→ℝ} {c γ α H r : ℝ}
    (hc : 0<c) (ha : 0<α) (hH : 0≤H) (hr : 0<r) (hCr : H*r^α≤c/2)
    (hHolder : ∀ x y,|F x-F y|≤H*|x-y|^α) {pos : Bool} {n : ℕ} {z : ℝ}
    (ho : oscillatesAt F c γ pos n z) :
    ∃ y : ℝ, z-dyadicLength n≤y ∧ y<z ∧
      ∀ w : ℝ, |w-y|≤r*Real.exp (-(1+γ)*(n:ℝ)*Real.log 2/(2*α)) → 0<signChoice pos*F w := by
  obtain ⟨k,hN,hK,hF⟩ := ho
  let y := z-dyadicLength k
  refine ⟨y, ?_, by dsimp [y]; linarith [dyadicLength_pos k],?_⟩
  · apply sub_le_sub_left
    unfold dyadicLength
    apply Real.exp_le_exp.2
    have hn : (n:ℝ)≤k := by exact_mod_cast hN
    exact mul_le_mul_of_nonneg_right (neg_le_neg hn) (Real.log_nonneg (by norm_num))
  · intro w hw
    have hh : r*Real.exp (-(1+γ)*(n:ℝ)*Real.log 2/(2*α)) ≤
        r*Real.exp (-(k:ℝ)*Real.log 2/(2*α)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hr.le
      apply div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hK (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
    have he :
        (r*Real.exp (-(k:ℝ)*Real.log 2/(2*α)))^α =
          r^α * Real.exp (-(k:ℝ)*Real.log 2/2) := by
      rw [Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      field_simp [ha.ne']
    have hE : H*|w-y|^α ≤ (c/2)*Real.exp (-(k:ℝ)*Real.log 2/2) := calc
      _ ≤ H*(r*Real.exp (-(k:ℝ)*Real.log 2/(2*α)))^α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hw.trans hh) ha.le) hH
      _ = (H*r^α)*Real.exp (-(k:ℝ)*Real.log 2/2) := by rw [he,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCr (Real.exp_pos _).le
    have hH' := (hHolder w y).trans hE
    have hfy : c*Real.exp (-(k:ℝ)*Real.log 2/2)<signChoice pos*F y := hF
    cases pos <;> simp only [signChoice,Bool.false_eq_true,if_false,neg_one_mul,if_true,one_mul] at hfy ⊢
    · linarith only [hfy,(abs_le.1 hH').2,mul_pos hc (Real.exp_pos (-(k:ℝ)*Real.log 2/2))]
    · linarith only [hfy,(abs_le.1 hH').1,mul_pos hc (Real.exp_pos (-(k:ℝ)*Real.log 2/2))]

end BrownianSpan
