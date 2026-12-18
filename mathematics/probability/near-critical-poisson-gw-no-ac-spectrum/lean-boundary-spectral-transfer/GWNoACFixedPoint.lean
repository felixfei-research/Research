import GWNoACContraction
import GWNoACPoisson
import Mathlib.Analysis.Normed.Group.InfiniteSum

open scoped BigOperators ENNReal NNReal
open Function Filter Topology
noncomputable section
namespace GWNoAC

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem norm_error_iterate (A : F→ₗ[ℝ] F) (hA : ∀ x,‖A x‖≤‖x‖)
    (f h : F) (fixed : f=A f+h) (n : ℕ) : ‖f-A^[n] f‖≤(n:ℝ)*‖h‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    have hDiff : f-A (A^[n] f)=h+A (f-A^[n] f) := by
      rw [map_sub]
      calc
        f - A (A^[n] f) = (A f + h) - A (A^[n] f) := congrArg (· - A (A^[n] f)) fixed
        _ = _ := by abel
    rw [hDiff]
    calc
      _ ≤ ‖h‖+‖A (f-A^[n] f)‖ := norm_add_le _ _
      _ ≤ ‖h‖+(n:ℝ)*‖h‖ := add_le_add_left ((hA _).trans ih) _
      _ = _ := by push_cast; ring

theorem fixed_point_contradiction (A : F→ₗ[ℝ] F) (hA : ∀ x,‖A x‖≤‖x‖)
    (r D : ℝ) (hR : ∀ x,‖A^[4] x‖≤r*‖x‖) (hSmall : r+4*D<1)
    (f h : F) (fixed : f=A f+h) (hH : ‖h‖≤D*‖f‖) : f=0 := by
  by_contra! hf
  have hpos : 0<‖f‖ := norm_pos_iff.mpr hf
  have hm := norm_error_iterate A hA f h fixed 4
  have h2 : ‖f‖≤‖A^[4] f‖+‖f-A^[4] f‖ := by
    simpa using norm_add_le (A^[4] f) (f-A^[4] f)
  have h3 : ‖f‖≤(r+4*D)*‖f‖ := by
    have he : (4:ℝ)*‖h‖≤4*(D*‖f‖) := mul_le_mul_of_nonneg_left hH (by norm_num)
    have hm' : ‖f - A^[4] f‖ ≤ 4 * ‖h‖ := by simpa only [Nat.cast_ofNat] using hm
    nlinarith [hR f]
  have hlt := mul_lt_mul_of_pos_right hSmall hpos
  linarith

theorem scaled_iterate (P : F→ₗ[ℝ] F) (w : ℝ) (n : ℕ) (x : F) :
    ((w • P : F→ₗ[ℝ] F))^[n] x = w^n • P^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply',LinearMap.smul_apply,map_smul,smul_smul,pow_succ']

theorem actual_smoothed_multichild_norm
    (x : ℝ) (hx : 0<x) (hx1 : x≤1) (C q : ℝ) (hC : 0≤C) (hq : 0≤q)
    (f : F) (S : ℕ→F) (hS : ∀ j≥2,‖S j‖≤C*(j:ℝ)^q*‖f‖) :
    Summable (fun k : ℕ=>(conditionedWeight x (k+2)).toReal • S (k+2)) ∧
    ‖∑' k : ℕ,(conditionedWeight x (k+2)).toReal • S (k+2)‖ ≤
      (C*poissonGrowthConstant q*x)*‖f‖ := by
  let A := fun k : ℕ=>(conditionedWeight x (k+2)).toReal • S (k+2)
  let B := fun j : ℕ=>ENNReal.ofReal (C*(j:ℝ)^q)
  let D := C*poissonGrowthConstant q*x
  have hD : 0≤D := by dsimp [D,poissonGrowthConstant]; positivity
  have hB := conditioned_poisson_multichild_small x hx hx1 B C q hC hq (fun _ _=>le_rfl)
  have he (k : ℕ) : (‖A k‖₊:ℝ≥0∞)≤(conditionedWeight x (k+2)*B (k+2))*ENNReal.ofReal ‖f‖ := by
    have hwfin : conditionedWeight x (k+2) ≠ ⊤ := by simp [conditionedWeight]
    have hw0 : 0≤(conditionedWeight x (k+2)).toReal := ENNReal.toReal_nonneg
    have hh : ENNReal.ofReal ‖A k‖≤
        ENNReal.ofReal ((conditionedWeight x (k+2)).toReal*(C*((k+2:ℕ):ℝ)^q*‖f‖)) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [A]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw0]
      exact mul_le_mul_of_nonneg_left (hS _ (by omega)) hw0
    simp only [←coe_nnnorm] at hh
    rw [ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_mul hw0,ENNReal.ofReal_toReal hwfin,
      ENNReal.ofReal_mul (by positivity)] at hh
    simpa [B,mul_assoc] using hh
  have hTot : (∑' k, (‖A k‖₊:ℝ≥0∞))≤ENNReal.ofReal (D*‖f‖) := by
    refine (ENNReal.tsum_le_tsum he).trans ?_
    rw [ENNReal.tsum_mul_right,ENNReal.ofReal_mul hD]
    exact mul_le_mul_right' hB _
  have hNN : Summable (fun k=>‖A k‖₊) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (hTot.trans_lt ENNReal.ofReal_lt_top).ne
  have hReal : Summable (fun k=>‖A k‖) := NNReal.summable_coe.mpr hNN
  refine ⟨hReal.of_norm,?_⟩
  have hN := norm_tsum_le_tsum_norm hReal
  have hL := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTot
  rw [←ENNReal.coe_tsum hNN,ENNReal.coe_toReal,ENNReal.toReal_ofReal (by positivity)] at hL
  exact hN.trans (by simpa only [NNReal.coe_tsum] using hL)

#print axioms fixed_point_contradiction
#print axioms actual_smoothed_multichild_norm
end GWNoAC
