import RobinCapsuleIntervalEigenLower
import RobinCapsuleIntervalBilinear
import RobinSecondRayleighActual
import RobinCapsuleIntervalContinuity
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 2200000
theorem cap_interval_mode_mass_pos {p:ℝ→ℝ} (hp:Continuous p) (hpos:∀ x∈Ioo (0:ℝ) 1,0<p x):
    0<capScalarMass 1 p := by
  unfold capScalarMass
  have hI:IntegrableOn (fun x=>p x^2) (Ioo (-1:ℝ) 1):=(hp.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply (integral_pos_iff_support_of_nonneg (fun _=>sq_nonneg _) hI).2
  have H:0<(volume.restrict (Ioo (-1:ℝ) 1)) (Ioo (0:ℝ) 1):=by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr (Ioo_subset_Ioo_left (by norm_num:(-1:ℝ)≤0)),Real.volume_Ioo]
    simp
  exact H.trans_le (measure_mono (fun x hx=>pow_ne_zero 2 (hpos x hx).ne'))
theorem cap_interval_unit_roots {β:ℝ} (hβ:0<β):
    robinEigenvalue (capIntervalBody 1 zero_lt_one) β 0=(evenRoot β)^2 ∧
    robinEigenvalue (capIntervalBody 1 zero_lt_one) β 1=(oddRoot β)^2 := by
  let K:=capIntervalBody 1 zero_lt_one
  let f:=capEvenMode β
  let g:=capOddMode β
  have hf2:=cap_even_mode_smooth β
  have hg2:=cap_odd_mode_smooth β
  have hf:ContDiff ℝ 1 f:=hf2.of_le (by norm_num)
  have hg:ContDiff ℝ 1 g:=hg2.of_le (by norm_num)
  let u:=H1SmoothValue K.region (f∘capIntervalCoord) (hf.comp capIntervalCoord.toContinuousLinearEquiv.contDiff)
  let v:=H1SmoothValue K.region (g∘capIntervalCoord) (hg.comp capIntervalCoord.toContinuousLinearEquiv.contDiff)
  have hu:WeakRobinEigen K β ((evenRoot β)^2) u:=
    cap_classical_mode_weak zero_lt_one hf2 (fun x _=>cap_even_mode_ode β x) (cap_even_mode_boundary hβ).1 (cap_even_mode_boundary hβ).2
  have hv:WeakRobinEigen K β ((oddRoot β)^2) v:=
    cap_classical_mode_weak zero_lt_one hg2 (fun x _=>cap_odd_mode_ode β x) (cap_odd_mode_boundary hβ).1 (cap_odd_mode_boundary hβ).2
  have hm:0<‖H1Mass K.region u‖^2:=by
    unfold u
    rw [cap_interval_lift_mass 1 zero_lt_one hf]
    exact cap_interval_mode_mass_pos hf.continuous (fun x hx=>cap_even_mode_positive hβ ⟨by linarith [hx.1],hx.2.le⟩)
  have hm':0<‖H1Mass K.region v‖^2:=by
    unfold v
    rw [cap_interval_lift_mass 1 zero_lt_one hg]
    exact cap_interval_mode_mass_pos hg.continuous (fun x hx=>cap_odd_mode_positive hβ ⟨hx.1,hx.2.le⟩)
  have huM:‖H1Mass K.region u‖≠0:=fun h=>by rw [h,zero_pow (by norm_num:2≠0)] at hm;exact lt_irrefl _ hm
  have h0:robinEigenvalue K β 0=(evenRoot β)^2:=by
    apply le_antisymm _ (cap_interval_ground_lower hβ)
    have H:=robin_first_rayleigh_upper K hβ.le u huM
    rw [weak_robin_eigen_Q K hu,mul_div_cancel_right₀ _ (ne_of_gt hm)] at H
    exact H
  have hB:robinBilinear K β u v=robinBilinear K β v u:=by
    unfold robinBilinear
    congr 1
    · apply Finset.sum_congr rfl;intro i hi;exact real_inner_comm _ _
    · rw [real_inner_comm]
  have hO:⟪H1Mass K.region u,H1Mass K.region v⟫_ℝ=0:=by
    have H:=hu v
    have H':=hv u
    rw [←real_inner_comm (H1Mass K.region v) (H1Mass K.region u)] at H'
    have hDiff:0<(oddRoot β)^2-(evenRoot β)^2:=sub_pos.mpr (root_sq_order hβ.le)
    have E:((oddRoot β)^2-(evenRoot β)^2)*⟪H1Mass K.region u,H1Mass K.region v⟫_ℝ=0:=by linarith
    exact (mul_eq_zero.mp E).resolve_left hDiff.ne'
  let c:=‖H1Mass K.region u‖⁻¹
  let w:=c•u
  have hw:WeakRobinEigen K β (robinEigenvalue K β 0) w:=by rw [h0];exact weak_robin_eigen_smul K hu c
  have hN:‖H1Mass K.region w‖=1:=by
    unfold w c
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm huM))),inv_mul_cancel₀ huM]
  have hO':⟪H1Mass K.region w,H1Mass K.region v⟫_ℝ=0:=by unfold w;rw [map_smul,real_inner_smul_left,hO,mul_zero]
  have H:=robin_second_rayleigh_orthogonal K hβ.le w v hw hN hO'
  rw [weak_robin_eigen_Q K hv] at H
  exact ⟨h0,le_antisymm (le_of_mul_le_mul_right H hm') (cap_interval_second_lower hβ)⟩
theorem cap_interval_physical_roots {a β:ℝ} (ha:0<a) (hβ:0<β):
    robinEigenvalue (capIntervalBody a ha) β 0=intervalGround (2*a) β ∧
      robinEigenvalue (capIntervalBody a ha) β 1=intervalFirstExcited (2*a) β := by
  have H:=cap_interval_unit_roots (mul_pos ha hβ)
  rw [←cap_interval_scaled a ha,robin_eigenvalue_scale _ a ha (by decide) hβ.le 0,robin_eigenvalue_scale _ a ha (by decide) hβ.le 1,H.1,H.2]
  unfold intervalGround intervalFirstExcited
  rw [show 2*a/2=a by ring,inv_pow,←div_eq_inv_mul,←div_eq_inv_mul]
  exact ⟨rfl,rfl⟩
#print axioms cap_interval_mode_mass_pos
#print axioms cap_interval_unit_roots
#print axioms cap_interval_physical_roots
end RobinFull
