import FermionicRecovery.CollisionDistanceGeometry
import FermionicReservoir.Providers.SmoothTransition

/-!
# Exact normalized rational collision gates, without trigonometric imports
At a smooth transition t∈[0,1], q=2t/(1+t²) and s=(1−t²)/(1+t²)
form one exact real square partition. Thus the actual kept / discarded
wavefunctions have exact pointwise probability identities. The parameter
is a smooth function of the squared physical common-collision distance.
-/
open Set Filter
open scoped ContDiff Topology
namespace FermionicRecovery
open FermionicCompactness FermionicReservoir
set_option maxHeartbeats 900000

noncomputable def rationalKeepGate (t : ℝ) : ℝ := 2*t/(1+t^2)
noncomputable def rationalLostGate (t : ℝ) : ℝ := (1-t^2)/(1+t^2)

private theorem denom_pos (t : ℝ) : 0 < 1+t^2 := by positivity

theorem rational_collision_gates_sq_partition (t : ℝ) :
    rationalKeepGate t ^2+rationalLostGate t ^2 = 1 := by
  unfold rationalKeepGate rationalLostGate
  field_simp [(denom_pos t).ne'] <;> ring

theorem rational_gates_abs_le_one (t : ℝ) : |rationalKeepGate t| ≤ 1 ∧ |rationalLostGate t| ≤ 1 := by
  have h := rational_collision_gates_sq_partition t
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,one_pow]
    linarith only [h,sq_nonneg (rationalLostGate t)]
  · apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,one_pow]
    linarith only [h,sq_nonneg (rationalKeepGate t)]

theorem rationalKeepGate_contDiff : ContDiff ℝ ∞ rationalKeepGate := by
  unfold rationalKeepGate
  exact (contDiff_const.mul contDiff_id).div (contDiff_const.add (contDiff_id.pow 2))
    (fun t => (denom_pos t).ne')

theorem rationalLostGate_contDiff : ContDiff ℝ ∞ rationalLostGate := by
  unfold rationalLostGate
  exact (contDiff_const.sub (contDiff_id.pow 2)).div (contDiff_const.add (contDiff_id.pow 2))
    (fun t => (denom_pos t).ne')

theorem rationalKeepGate_lipschitz_unit {x y : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    |rationalKeepGate x-rationalKeepGate y| ≤ 2*|x-y| := by
  have hEq : rationalKeepGate x-rationalKeepGate y =
      2*(x-y)*(1-x*y)/((1+x^2)*(1+y^2)) := by
    unfold rationalKeepGate
    field_simp [(denom_pos x).ne',(denom_pos y).ne'] <;> ring
  have hXY : x*y ≤ 1 := mul_le_one₀ hx.2 hy.1 hy.2
  have hXY₀ : 0 ≤ x*y := mul_nonneg hx.1 hy.1
  have hDen : 1 ≤ (1+x^2)*(1+y^2) := by
    nlinarith only [sq_nonneg x,sq_nonneg y,mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  rw [hEq,abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (sub_nonneg.mpr hXY),abs_of_nonneg (zero_le_one.trans hDen)]
  have hA : 0 ≤ 2*|x-y| := mul_nonneg (by norm_num) (abs_nonneg _)
  have hNum := mul_nonneg hA (sub_nonneg.mpr hXY)
  exact (div_le_self hNum hDen).trans
    (mul_le_of_le_one_right hA (by linarith only [hXY₀]))

theorem rationalLostGate_lipschitz_unit {x y : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    |rationalLostGate x-rationalLostGate y| ≤ 4*|x-y| := by
  have hEq : rationalLostGate x-rationalLostGate y =
      2*(y-x)*(x+y)/((1+x^2)*(1+y^2)) := by
    unfold rationalLostGate
    field_simp [(denom_pos x).ne',(denom_pos y).ne'] <;> ring
  have hDen : 1 ≤ (1+x^2)*(1+y^2) := by
    nlinarith only [sq_nonneg x,sq_nonneg y,mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  rw [hEq,abs_div,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (add_nonneg hx.1 hy.1),abs_sub_comm y x,abs_of_nonneg (zero_le_one.trans hDen)]
  have hA : 0 ≤ 2*|x-y| := mul_nonneg (by norm_num) (abs_nonneg _)
  calc
    _ ≤ (2*|x-y|)*(x+y) := div_le_self (mul_nonneg hA (add_nonneg hx.1 hy.1)) hDen
    _ ≤ (2*|x-y|)*2 := mul_le_mul_of_nonneg_left (by linarith only [hx.2,hy.2]) hA
    _ = _ := by ring

variable {d N : ℕ}

noncomputable def collisionGateParameter (δ : ℝ) (X : Fin N → PhysicalPoint d) :=
  Real.smoothTransition ((collisionSq X-δ^2)/(3*δ^2))

noncomputable def rationalCollisionKeep (δ : ℝ) (X : Fin N → PhysicalPoint d) :=
  rationalKeepGate (collisionGateParameter δ X)

noncomputable def rationalCollisionLost (δ : ℝ) (X : Fin N → PhysicalPoint d) :=
  rationalLostGate (collisionGateParameter δ X)

theorem rationalCollision_exact_partition (δ : ℝ) (X : Fin N → PhysicalPoint d) :
    rationalCollisionKeep δ X^2+rationalCollisionLost δ X^2 = 1 :=
  rational_collision_gates_sq_partition _

theorem rationalCollision_gate_bounds (δ : ℝ) (X : Fin N → PhysicalPoint d) :
    |rationalCollisionKeep δ X| ≤ 1 ∧ |rationalCollisionLost δ X| ≤ 1 :=
  rational_gates_abs_le_one _

theorem collisionGateParameter_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (collisionGateParameter (d := d) (N := N) δ) := by
  unfold collisionGateParameter
  exact Real.smoothTransition.contDiff.comp
    ((actual_collisionSq_contDiff.sub contDiff_const).div_const (3*δ^2))

theorem rationalCollision_gates_smooth (δ : ℝ) :
    ContDiff ℝ ∞ (rationalCollisionKeep (d := d) (N := N) δ) ∧
    ContDiff ℝ ∞ (rationalCollisionLost (d := d) (N := N) δ) :=
  ⟨rationalKeepGate_contDiff.comp (collisionGateParameter_smooth δ),
   rationalLostGate_contDiff.comp (collisionGateParameter_smooth δ)⟩

theorem rationalCollision_permutation (δ : ℝ) (X : Fin N → PhysicalPoint d)
    (σ : Equiv.Perm (Fin N)) :
    rationalCollisionKeep δ (X ∘ σ) = rationalCollisionKeep δ X ∧
    rationalCollisionLost δ (X ∘ σ) = rationalCollisionLost δ X := by
  simp only [rationalCollisionKeep,rationalCollisionLost,collisionGateParameter,
    actual_collisionSq_permutation,and_self]

theorem collisionSq_eq_collisionDistance_sq (X : Fin N → PhysicalPoint d) :
    collisionSq X = collisionDistance X ^2 := by
  rw [collisionDistance_eq_collisionLengthVector_norm,collisionLengthVector_norm_sq]

theorem rationalCollision_gates_inner {δ : ℝ} (hδ : 0 < δ) (X : Fin N → PhysicalPoint d)
    (hD : collisionDistance X ≤ δ) :
    rationalCollisionKeep δ X = 0 ∧ rationalCollisionLost δ X = 1 := by
  have hD₀ : 0 ≤ collisionDistance X := Real.sqrt_nonneg _
  have hSq : collisionSq X ≤ δ^2 := by
    rw [collisionSq_eq_collisionDistance_sq]
    exact (sq_le_sq₀ hD₀ hδ.le).mpr hD
  have hA : collisionGateParameter δ X = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hSq)
      (by positivity))
  simp [rationalCollisionKeep,rationalCollisionLost,hA,rationalKeepGate,rationalLostGate]

theorem rationalCollision_gates_outer {δ : ℝ} (hδ : 0 < δ) (X : Fin N → PhysicalPoint d)
    (hD : 2*δ ≤ collisionDistance X) :
    rationalCollisionKeep δ X = 1 ∧ rationalCollisionLost δ X = 0 := by
  have hd2 : 0 < 3*δ^2 := by positivity
  have hD₀ : 0 ≤ collisionDistance X := Real.sqrt_nonneg _
  have hSq := (sq_le_sq₀ (by positivity : 0 ≤ 2*δ) hD₀).mpr hD
  have hS : 3*δ^2 ≤ collisionSq X-δ^2 := by
    rw [collisionSq_eq_collisionDistance_sq]
    nlinarith only [hSq]
  have hA : collisionGateParameter δ X = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd2).mpr (by simpa only [one_mul] using hS))
  norm_num [rationalCollisionKeep,rationalCollisionLost,hA,rationalKeepGate,rationalLostGate]

end FermionicRecovery
