import CircumradiusDirichletExhaustionDraft
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def inwardCoordinate (n x₀ x : E) := inner ℝ n (x-x₀)
def tangentialProjection (n v : E) := v-inner ℝ n v • n

theorem inward_coordinate_support {Ω : Set E} (hΩ : IsOpen Ω) (hC : Convex ℝ Ω)
    {c x₀ : E} (hc : c∈Ω) (hx₀ : x₀∉Ω) :
    ∃ n : E, ‖n‖=1 ∧ (∀ x∈Ω,0 < inwardCoordinate n x₀ x) ∧
      ∀ x∈closure Ω,0 ≤ inwardCoordinate n x₀ x := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open hC hΩ hx₀
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (z : E) : inner ℝ w z=f z := InnerProductSpace.toDual_symm_apply
  have hw0 : w≠0 := by
    intro h
    have h0 (z : E) : f z=0 := by rw [←hw,h,inner_zero_left]
    have hh := hf c hc
    rw [h0,h0] at hh
    exact lt_irrefl _ hh
  let n := ‖w‖⁻¹ • w
  have hn : ‖n‖=1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hp (x : E) (hx : x∈Ω) : 0 < inwardCoordinate n x₀ x := by
    unfold inwardCoordinate
    rw [real_inner_smul_left,inner_sub_right,hw,hw]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw0)) (sub_pos.mpr (hf x hx))
  refine ⟨n,hn,hp,?_⟩
  have hCl : IsClosed {x : E | 0 ≤ inwardCoordinate n x₀ x} := by
    apply isClosed_le continuous_const
    unfold inwardCoordinate
    fun_prop
  exact closure_minimal (fun x hx=>(hp x hx).le) hCl

theorem tangentialProjection_orthogonal (n v : E) (hn : ‖n‖=1) :
    inner ℝ n (tangentialProjection n v)=0 := by
  simp [tangentialProjection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]

theorem tangentialProjection_norm_square (n v : E) (hn : ‖n‖=1) :
    ‖tangentialProjection n v‖^2 = ‖v‖^2-(inner ℝ n v)^2 := by
  unfold tangentialProjection
  rw [norm_sub_sq_real,real_inner_smul_right,show inner ℝ v n=inner ℝ n v from real_inner_comm _ _,
    norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem cap_tangential_radius_bound {R s₀ : ℝ} {n c x₀ x : E} (hn : ‖n‖=1)
    (hR : ‖x-c‖≤R) (hs₀ : s₀ ≤ inwardCoordinate n x₀ c)
    (hs : inwardCoordinate n x₀ x≤s₀) :
    ‖tangentialProjection n (x-c)‖^2 ≤ R^2-(inwardCoordinate n x₀ c-s₀)^2 := by
  have he : inner ℝ n (x-c) = inwardCoordinate n x₀ x-inwardCoordinate n x₀ c := by
    unfold inwardCoordinate
    rw [show x-c=(x-x₀)-(c-x₀) by abel,inner_sub_right]
  rw [tangentialProjection_norm_square n _ hn,he]
  have h₁ := pow_le_pow_left₀ (norm_nonneg (x-c)) hR 2
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hs₀)
    (show inwardCoordinate n x₀ c-s₀ ≤ inwardCoordinate n x₀ c-inwardCoordinate n x₀ x by linarith) 2
  nlinarith only [h₁,h₂]

theorem projection_direction_sum_sq (n e : E) (hn : ‖n‖=1) (he : ‖e‖=1) :
    (inner ℝ n e)^2+‖tangentialProjection n e‖^2=1 := by
  rw [tangentialProjection_norm_square n e hn,he]
  ring

theorem plus_normal_shift_norm_square (n v : E) (hn : ‖n‖=1) (s : ℝ) :
    ‖tangentialProjection n v+s • n‖^2=‖tangentialProjection n v‖^2+s^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,
    show inner ℝ (tangentialProjection n v) n = inner ℝ n (tangentialProjection n v) from real_inner_comm _ _,
    tangentialProjection_orthogonal n v hn,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem tangentialProjection_axis (n v e : E) (t : ℝ) :
    tangentialProjection n (v+t • e)=tangentialProjection n v+t • tangentialProjection n e := by
  unfold tangentialProjection
  rw [inner_add_right,real_inner_smul_right,add_smul,smul_sub,smul_smul]
  abel

#print axioms inward_coordinate_support
#print axioms cap_tangential_radius_bound
end
end Circumradius
