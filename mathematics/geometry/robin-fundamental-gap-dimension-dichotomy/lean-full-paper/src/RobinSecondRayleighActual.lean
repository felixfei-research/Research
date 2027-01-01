import RobinTwoOrthonormal
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem robin_second_rayleigh_orthogonal (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β)
    (u v : H1 K.region) (hu : WeakRobinEigen K β (robinEigenvalue K β 0) u)
    (hN : ‖H1Mass K.region u‖=1) (hO : ⟪H1Mass K.region u,H1Mass K.region v⟫_ℝ=0) :
    robinEigenvalue K β 1*‖H1Mass K.region v‖^2≤robinActualQ K β v := by
  by_cases hv : ‖H1Mass K.region v‖=0
  · rw [hv,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    exact robin_actual_Q_nonnegative K hβ v
  let F:=robinEigenvalue K β 0
  let q:=robinActualQ K β v/‖H1Mass K.region v‖^2
  let c:=‖H1Mass K.region v‖⁻¹
  let w:=c•v
  have hc : 0<c:=inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
  have hW : ‖H1Mass K.region w‖=1 := by
    dsimp [w]; rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ hv
  have hQw : robinActualQ K β w=q := by
    dsimp [w,q,c]; rw [robin_actual_Q_smul]; ring
  have hQu : robinActualQ K β u=F := by rw [weak_robin_eigen_Q K hu,hN,one_pow,mul_one]
  have hO' : ⟪H1Mass K.region u,H1Mass K.region w⟫_ℝ=0 := by dsimp [w]; rw [map_smul,real_inner_smul_right,hO,mul_zero]
  have hB : robinBilinear K β u w=0 := by rw [hu w,hO',mul_zero]
  let U : Fin 2→H1 K.region:=fun i=>if i=0 then u else w
  have ho : Orthonormal ℝ (H1Mass K.region ∘ U) := by
    have H:=orthonormal_two_vectors (H1Mass K.region u) (H1Mass K.region w) hN hW hO'
    convert H using 1
    ext i
    by_cases hi : i=0 <;> simp [U,hi]
  have hF : 0≤F:=robin_eigenvalue_nonnegative K hβ 0
  have hq : 0≤q:=div_nonneg (robin_actual_Q_nonnegative K hβ v) (sq_nonneg _)
  let R:=max F q
  have hR : 0≤R:=hF.trans (le_max_left _ _)
  have hTrial : RobinPhysicalTrial K β R 2 := by
    refine ⟨U,ho,fun a=>?_⟩
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    simp only [U,if_true,show (1:Fin 2)≠0 by decide,if_false]
    rw [robin_Q_polarization,robin_actual_Q_smul,robin_actual_Q_smul,robin_bilinear_smul,hB,mul_zero,mul_zero,add_zero,hQu,hQw]
    have H1:=mul_le_mul_of_nonneg_left (le_max_left F q) (sq_nonneg (a 0))
    have H2:=mul_le_mul_of_nonneg_left (le_max_right F q) (sq_nonneg (a 1))
    nlinarith only [H1,H2]
  have hM : robinEigenvalue K β 1≤R := (robin_physical_trial_iff K hβ 1 hR).1 hTrial
  have hL : F≤q := (le_div_iff₀ (sq_pos_of_ne_zero hv)).2 (robin_first_rayleigh_lower K hβ v)
  exact (le_div_iff₀ (sq_pos_of_ne_zero hv)).1 (hM.trans_eq (max_eq_right hL))
#print axioms robin_second_rayleigh_orthogonal
end RobinFull
