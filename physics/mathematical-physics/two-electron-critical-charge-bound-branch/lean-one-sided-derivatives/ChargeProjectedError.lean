import ChargeComplexResidual
import ChargeRieszRank
open Finset
namespace CriticalChargeJets
variable {D H : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem complex_quasimode_fixed_norm (J : D→ₗ[ℂ] H) (u : ℕ→D) (n : ℕ) :
    ∃ K≥0, ∀ z : ℂ, ‖z‖≤1 → ‖J (Quasimode.U u z n)-J (u 0)‖≤K*‖z‖ := by
  let K := ∑ j∈range n,‖J (u (j+1))‖
  refine ⟨K,Finset.sum_nonneg fun _ _ => norm_nonneg _,fun z hz => ?_⟩
  rw [mappedQuasimode,Quasimode.U,Finset.sum_range_succ']
  simp only [pow_zero,one_smul,Function.comp_apply,add_sub_cancel_right]
  refine (norm_sum_le ..).trans ?_
  dsimp [K]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_smul,norm_pow,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using pow_le_pow_of_le_one (norm_nonneg z) hz (show 1≤j+1 by omega)

theorem quasimode_projection_overlap
    (J : D→ₗ[ℂ] H) (u : ℕ→D) (n : ℕ) {P P0 : H→L[ℂ] H}
    {z : ℂ} {K : ℝ}
    (hU : ‖J (u 0)‖≤1) (h0 : (1:ℝ)/2≤‖P0 (J (u 0))‖)
    (hnear : ‖P-P0‖≤1/8) (hP : ‖P‖≤2)
    (hQ : ‖J (Quasimode.U u z n)-J (u 0)‖≤K*‖z‖)
    (hsmall : K*‖z‖≤1/16) :
    (1:ℝ)/4≤‖P (J (Quasimode.U u z n))‖ := by
  have hh := (P-P0).le_opNorm (J (u 0))
  rw [ContinuousLinearMap.sub_apply] at hh
  have hd : ‖P (J (u 0))-P0 (J (u 0))‖≤1/8 :=
    hh.trans ((mul_le_mul hnear hU (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hA := norm_le_insert' (P0 (J (u 0))) (P (J (u 0)))
  have hB : ‖P (J (Quasimode.U u z n))-P (J (u 0))‖≤1/8 := by
    rw [← map_sub]
    refine (P.le_opNorm _).trans ?_
    nlinarith only [mul_le_mul hP (hQ.trans hsmall) (norm_nonneg _) (by norm_num : (0:ℝ)≤2)]
  have hC := norm_le_insert' (P (J (u 0))) (P (J (Quasimode.U u z n)))
  rw [norm_sub_rev] at hA hC
  linarith

theorem complex_bound_from_actual_projection
    (J A W : D→ₗ[ℂ] H) (u : ℕ→D) (e : ℕ→ℂ) (n : ℕ)
    (P T : H→L[ℂ] H) (z lam : ℂ) {B : ℝ}
    (ht : ∀ y, T y=lam • P y)
    (hinter : ∀ v, P (A v+z • W v)=T (J v))
    (hP : ‖P‖≤2) (hO : (1:ℝ)/4≤‖P (J (Quasimode.U u z n))‖)
    (hR : ‖A (Quasimode.U u z n)+z • W (Quasimode.U u z n)-
          Quasimode.Λ e z n • J (Quasimode.U u z n)‖ ≤ B*‖z‖^(n+1)) :
    ‖lam-Quasimode.Λ e z n‖≤ (8*B)*‖z‖^(n+1) := by
  let v := Quasimode.U u z n
  let R := A v+z • W v-Quasimode.Λ e z n • J v
  have hI : P R=(lam-Quasimode.Λ e z n) • P (J v) := by
    dsimp only [R]
    rw [map_sub,map_smul,hinter,ht,sub_smul]
  have hh := projected_residual_controls_value P hI (by norm_num : (0:ℝ)<1/4)
    hP hO
  exact hh.trans ((mul_le_mul_of_nonneg_left hR (by norm_num)).trans_eq (by ring))

end CriticalChargeJets
