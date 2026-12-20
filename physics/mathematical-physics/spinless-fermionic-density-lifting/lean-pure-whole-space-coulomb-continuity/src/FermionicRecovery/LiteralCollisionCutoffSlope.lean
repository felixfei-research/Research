import FermionicRecovery.RationalCollisionCutoff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quantitative true slopes and support of the literal collision cutoffs
A global 1/δ Lipschitz bound follows by truncating the collision distance
before squaring. The truncation changes no gate value, while the gate
itself remains smooth via the untruncated squared distance. Derivatives
are identically zero where the gate is locally constant outside 2δ.
-/
open MeasureTheory Set Filter Function
open scoped Topology ContDiff NNReal
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 1000000

private theorem smoothTransition_deriv_off {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  by_cases h0 : x < 0
  · have hEq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds h0] with t ht
      exact Real.smoothTransition.zero_of_nonpos ht.le
    rw [hEq.deriv_eq,deriv_const]
  · have h1 : 1 < x := by
      exact lt_of_not_ge (fun h => hx ⟨le_of_not_gt h0,h⟩)
    have hEq : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1:ℝ)) := by
      filter_upwards [lt_mem_nhds h1] with t ht
      exact Real.smoothTransition.one_of_one_le ht.le
    rw [hEq.deriv_eq,deriv_const]

theorem actual_smoothTransition_has_finite_Lipschitz :
    ∃ C : ℝ≥0, LipschitzWith C Real.smoothTransition := by
  have hC1 : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hC : Continuous (fun x => ‖deriv Real.smoothTransition x‖) :=
    (hC1.continuous_deriv le_rfl).norm
  obtain ⟨y,hy,hM⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,zero_le_one⟩) hC.continuousOn
  refine ⟨‖deriv Real.smoothTransition y‖₊,
    lipschitzWith_of_nnnorm_deriv_le (hC1.differentiable le_rfl) ?_⟩
  intro x
  by_cases hx : x∈Icc (0:ℝ) 1
  · exact_mod_cast hM hx
  · rw [smoothTransition_deriv_off hx,nnnorm_zero]
    exact zero_le _

variable {d N : ℕ}

private theorem actual_collisionDistance_LipschitzWith :
    LipschitzWith (2*(N:ℝ≥0)) (fun X : Fin N → PhysicalPoint d => collisionDistance X) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simpa only [Real.dist_eq,dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast]
    using actual_collisionDistance_lipschitz X Y

private theorem smooth_parameter_equals_clipped {δ : ℝ} (hδ : 0 < δ)
    (X : Fin N → PhysicalPoint d) :
    collisionGateParameter δ X =
      Real.smoothTransition (((min (collisionDistance X) (2*δ))^2-δ^2)/(3*δ^2)) := by
  unfold collisionGateParameter
  rw [collisionSq_eq_collisionDistance_sq]
  by_cases hx : collisionDistance X ≤ 2*δ
  · rw [min_eq_left hx]
  · have hx' : 2*δ ≤ collisionDistance X := (lt_of_not_ge hx).le
    have hs := (sq_le_sq₀ (by positivity : 0 ≤ 2*δ) (Real.sqrt_nonneg _)).mpr hx'
    have hDen : 0 < 3*δ^2 := by positivity
    change (2*δ)^2 ≤ (collisionDistance X)^2 at hs
    have hUn : 1 ≤ ((collisionDistance X)^2-δ^2)/(3*δ^2) := by
      apply (le_div_iff₀ hDen).mpr
      nlinarith only [hs]
    have hCl : 1 ≤ ((2*δ)^2-δ^2)/(3*δ^2) := by
      apply (le_div_iff₀ hDen).mpr
      nlinarith
    rw [min_eq_right hx', Real.smoothTransition.one_of_one_le hUn,
      Real.smoothTransition.one_of_one_le hCl]

private theorem clipped_collision_parameter_lipschitz {δ : ℝ} (hδ : 0 < δ)
    (X Y : Fin N → PhysicalPoint d) :
    |((min (collisionDistance X) (2*δ))^2-δ^2)/(3*δ^2)-
      ((min (collisionDistance Y) (2*δ))^2-δ^2)/(3*δ^2)| ≤
       (8*(N:ℝ)/δ)*‖X-Y‖ := by
  let s := min (collisionDistance X) (2*δ)
  let t := min (collisionDistance Y) (2*δ)
  have hs : 0 ≤ s := le_min (Real.sqrt_nonneg _) (by positivity)
  have ht : 0 ≤ t := le_min (Real.sqrt_nonneg _) (by positivity)
  have hsU : s ≤ 2*δ := min_le_right _ _
  have htU : t ≤ 2*δ := min_le_right _ _
  have hLip : |s-t| ≤ (2*(N:ℝ))*‖X-Y‖ := by
    have hBound := (actual_collisionDistance_LipschitzWith (d := d) (N := N)).min_const (2*δ)
    simpa only [s,t,Real.dist_eq,dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_natCast] using
      hBound.dist_le_mul X Y
  have hDen : 0 < 3*δ^2 := by positivity
  change |(s^2-δ^2)/(3*δ^2)-(t^2-δ^2)/(3*δ^2)| ≤ _
  rw [← sub_div]
  have hDiff : s^2-δ^2-(t^2-δ^2) = (s-t)*(s+t) := by ring
  rw [hDiff,abs_div,abs_mul,abs_of_nonneg (add_nonneg hs ht),abs_of_nonneg hDen.le]
  apply (div_le_iff₀ hDen).mpr
  calc
    _ ≤ ((2*(N:ℝ))*‖X-Y‖)*(4*δ) :=
      mul_le_mul hLip (by linarith only [hsU,htU]) (add_nonneg hs ht) (by positivity)
    _ = (8*(N:ℝ)*δ)*‖X-Y‖ := by ring
    _ ≤ ((8*(N:ℝ)/δ)*‖X-Y‖)*(3*δ^2) := by
      have hId : ((8*(N:ℝ)/δ)*‖X-Y‖)*(3*δ^2) = 3*((8*(N:ℝ)*δ)*‖X-Y‖) := by
        field_simp [hδ.ne'] <;> ring
      rw [hId]
      nlinarith only [show 0 ≤ (8*(N:ℝ)*δ)*‖X-Y‖ by positivity]

theorem actual_collision_gates_have_scale_Lipschitz :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ X Y : Fin N → PhysicalPoint d,
        |rationalCollisionKeep δ X-rationalCollisionKeep δ Y| ≤ (C/δ)*‖X-Y‖ ∧
        |rationalCollisionLost δ X-rationalCollisionLost δ Y| ≤ (C/δ)*‖X-Y‖ := by
  obtain ⟨A,hA⟩ := actual_smoothTransition_has_finite_Lipschitz
  refine ⟨32*(N:ℝ)*(A:ℝ),by positivity,fun δ hδ X Y => ?_⟩
  let u := collisionGateParameter δ X
  let v := collisionGateParameter δ Y
  have hu : u ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hv : v ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hUV : |u-v| ≤ (A:ℝ)*((8*(N:ℝ)/δ)*‖X-Y‖) := by
    dsimp [u,v]
    rw [smooth_parameter_equals_clipped hδ,smooth_parameter_equals_clipped hδ]
    have hV := hA.dist_le_mul
      (((min (collisionDistance X) (2*δ))^2-δ^2)/(3*δ^2))
      (((min (collisionDistance Y) (2*δ))^2-δ^2)/(3*δ^2))
    simp only [Real.dist_eq] at hV
    exact hV.trans (mul_le_mul_of_nonneg_left (clipped_collision_parameter_lipschitz hδ X Y)
      (NNReal.coe_nonneg A))
  have hKeep := (rationalKeepGate_lipschitz_unit hu hv).trans
    (mul_le_mul_of_nonneg_left hUV (by norm_num : (0:ℝ) ≤ 2))
  have hLost := (rationalLostGate_lipschitz_unit hu hv).trans
    (mul_le_mul_of_nonneg_left hUV (by norm_num : (0:ℝ) ≤ 4))
  have hNonneg : 0 ≤ (A:ℝ)*((8*(N:ℝ)/δ)*‖X-Y‖) := by positivity
  have hKeep' := hKeep.trans (show 2*((A:ℝ)*((8*(N:ℝ)/δ)*‖X-Y‖)) ≤
    4*((A:ℝ)*((8*(N:ℝ)/δ)*‖X-Y‖)) by linarith)
  have hMul : 4*((A:ℝ)*((8*(N:ℝ)/δ)*‖X-Y‖)) =
      (32*(N:ℝ)*(A:ℝ)/δ)*‖X-Y‖ := by ring
  exact ⟨hKeep'.trans_eq hMul,hLost.trans_eq hMul⟩

theorem literal_collision_cutoff_fderiv_support_and_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ X : Fin N → PhysicalPoint d, ∀ v : Fin N → PhysicalPoint d,
        (|fderiv ℝ (rationalCollisionKeep δ) X v| ≤ C/δ * ‖v‖ ∧
          |fderiv ℝ (rationalCollisionLost δ) X v| ≤ C/δ * ‖v‖) ∧
        (2*δ < collisionDistance X →
          (rationalCollisionKeep δ X = 1 ∧ fderiv ℝ (rationalCollisionKeep δ) X v = 0) ∧
          (rationalCollisionLost δ X = 0 ∧ fderiv ℝ (rationalCollisionLost δ) X v = 0)) := by
  obtain ⟨C,hC,hLip⟩ := actual_collision_gates_have_scale_Lipschitz (d := d) (N := N)
  refine ⟨C,hC,fun δ hδ X v => ?_⟩
  let K : ℝ≥0 := ⟨C/δ,div_nonneg hC hδ.le⟩
  have hQ : LipschitzWith K (rationalCollisionKeep (d := d) (N := N) δ) :=
    LipschitzWith.of_dist_le_mul (fun A B => by
      simpa only [Real.dist_eq,dist_eq_norm] using (hLip δ hδ A B).1)
  have hS : LipschitzWith K (rationalCollisionLost (d := d) (N := N) δ) :=
    LipschitzWith.of_dist_le_mul (fun A B => by
      simpa only [Real.dist_eq,dist_eq_norm] using (hLip δ hδ A B).2)
  constructor
  · constructor
    · rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (rationalCollisionKeep δ) X).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hQ) (norm_nonneg _))
    · rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (rationalCollisionLost δ) X).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hS) (norm_nonneg _))
  intro hO
  have hD : ∀ᶠ Y in 𝓝 X, 2*δ < collisionDistance Y :=
    actual_collisionDistance_LipschitzWith.continuous.continuousAt.eventually (lt_mem_nhds hO)
  have hQE : rationalCollisionKeep δ =ᶠ[𝓝 X] (fun _ => (1:ℝ)) := by
    filter_upwards [hD] with Y hY
    exact (rationalCollision_gates_outer hδ Y hY.le).1
  have hSE : rationalCollisionLost δ =ᶠ[𝓝 X] (fun _ => (0:ℝ)) := by
    filter_upwards [hD] with Y hY
    exact (rationalCollision_gates_outer hδ Y hY.le).2
  obtain ⟨hVQ,hVS⟩ := rationalCollision_gates_outer hδ X hO.le
  exact ⟨⟨hVQ,by simp only [hQE.fderiv_eq,fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply]⟩,
    ⟨hVS,by simp only [hSE.fderiv_eq,fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply]⟩⟩

end FermionicRecovery
