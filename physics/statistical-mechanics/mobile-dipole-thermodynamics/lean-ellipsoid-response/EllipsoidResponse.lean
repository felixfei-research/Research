import InternalField
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

noncomputable section
namespace DipoleResponse
open scoped RealInnerProductSpace
open Set Metric
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem opposing_fields_monotone {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (c : ℝ) (E F m n : V)
    (hm : Minimizes S (appliedCost g N c E) m)
    (hn : Minimizes S (appliedCost g N c F) n) :
    2*energy N c (m-n) ≤ ⟪E-F,m-n⟫ := by
  have h₁ := minimizer_gap hg N hN c E m n hm hn.1
  have h₂ := minimizer_gap hg N hN c F n m hn hm.1
  have hQ : energy N c (n-m) = energy N c (m-n) := by
    rw [show n-m = -(m-n) by abel]
    simp only [energy,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  rw [hQ] at h₁
  unfold appliedCost fieldCost at h₁ h₂
  simp only [inner_sub_left,inner_sub_right]
  linarith

theorem opposing_fields_lipschitz {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (c κ : ℝ) (hκ : 0 < κ) (hP : ∀ x, κ*‖x‖^2 ≤ energy N c x)
    (E F m n : V) (hm : Minimizes S (appliedCost g N c E) m)
    (hn : Minimizes S (appliedCost g N c F) n) :
    ‖m-n‖ ≤ (2*κ)⁻¹*‖E-F‖ := by
  by_cases h : m = n
  · rw [h,sub_self,norm_zero]
    positivity
  have hnpos : 0 < ‖m-n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have H := opposing_fields_monotone hg N hN c E F m n hm hn
  have HC := real_inner_le_norm (E-F) (m-n)
  have HD : (2*κ*‖m-n‖)*‖m-n‖ ≤ ‖E-F‖*‖m-n‖ := by
    nlinarith only [hP (m-n),H,HC]
  have he := (mul_le_mul_iff_of_pos_right hnpos).mp HD
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀' (show 0 < 2*κ by positivity)).mpr he

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem attained_inf_eq {S : Set V} {f : V → ℝ} {m : V} (hm : Minimizes S f m) :
    sInf (f '' S) = f m := by
  have hmem : f m ∈ f '' S := mem_image_of_mem _ hm.1
  have hb : ∀ z ∈ f '' S, f m ≤ z := by
    rintro _ ⟨z,hz,rfl⟩
    exact hm.2 z hz
  exact le_antisymm (csInf_le ⟨f m,hb⟩ hmem) (le_csInf ⟨_,hmem⟩ hb)

def ellipsoidFreeEnergy (S : Set V) (g : V → ℝ) (N : V →ₗ[ℝ] V) (E : V) : ℝ :=
  sInf (appliedCost g N (2*Real.pi) E '' S)

def intrinsicFreeEnergy (S : Set V) (g : V → ℝ) (H : V) : ℝ :=
  sInf (fieldCost g H '' S)

theorem exact_ellipsoid_internal_field_eq4 [ProperSpace V] {S : Set V} {g : V → ℝ}
    (hS : S.Nonempty) (hg : ConvexOn ℝ S g) (hcl : IsClosed (closedEpigraphSet S g))
    (L R : ℝ) (hb : S ⊆ closedBall 0 R) (hL : ∀ x ∈ S, L ≤ g x)
    (N : V →L[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (hP : ∀ x ≠ 0, 0 < ⟪N x,x⟫) (E : V) :
    ∃! m, Minimizes S (appliedCost g N.toLinearMap (2*Real.pi) E) m ∧
      Minimizes S (fieldCost g (E - (4*Real.pi) • N m)) m ∧
      ellipsoidFreeEnergy S g N.toLinearMap E =
        intrinsicFreeEnergy S g (E-(4*Real.pi) • N m) - 2*Real.pi*⟪N m,m⟫ := by
  have hP' (x : V) : 0 ≤ energy N.toLinearMap (2*Real.pi) x := by
    by_cases h : x = 0
    · simp [h,energy]
    · exact mul_nonneg (by positivity) (hP x h).le
  obtain ⟨m,hm⟩ := ellipsoid_minimizer_exists hS hcl L R hb hL N (2*Real.pi) hP' E
  have hIF := internal_field_subtraction hg N.toLinearMap hN (2*Real.pi) E m hm
  have hfield : internalField N.toLinearMap (2*Real.pi) E m = E-(4*Real.pi) • N m := by
    unfold internalField
    congr 2 <;> ring
  rw [hfield] at hIF
  refine ⟨m,⟨hm,hIF.1,?_⟩,?_⟩
  · unfold ellipsoidFreeEnergy intrinsicFreeEnergy
    rw [attained_inf_eq hm,attained_inf_eq hIF.1]
    exact hIF.2
  · intro n hn
    exact minimizer_unique hg N.toLinearMap hN _ (fun d hd => mul_pos (by positivity) (hP d hd)) E n m hn.1 hm
#print axioms exact_ellipsoid_internal_field_eq4
end DipoleResponse
end

noncomputable section
namespace DipoleResponse
open scoped RealInnerProductSpace Topology
open Asymptotics Filter
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem exact_response_remainder {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (κ : ℝ) (hκ : 0 < κ) (hP : ∀ x, κ*‖x‖^2 ≤ energy N (2*Real.pi) x)
    (m : V → V) (hm : ∀ E, Minimizes S (appliedCost g N (2*Real.pi) E) (m E))
    (E d : V) :
    |ellipsoidFreeEnergy S g N (E+d) - ellipsoidFreeEnergy S g N E + ⟪m E,d⟫| ≤
      (2*κ)⁻¹*‖d‖^2 := by
  unfold ellipsoidFreeEnergy
  rw [attained_inf_eq (hm (E+d)), attained_inf_eq (hm E)]
  have hUpper := (hm (E+d)).2 (m E) (hm E).1
  have hLower := (hm E).2 (m (E+d)) (hm (E+d)).1
  have hlip := opposing_fields_lipschitz hg N hN (2*Real.pi) κ hκ hP (E+d) E
    (m (E+d)) (m E) (hm (E+d)) (hm E)
  rw [add_sub_cancel_left] at hlip
  have hC := real_inner_le_norm d (m (E+d)-m E)
  have hD := mul_le_mul_of_nonneg_left hlip (norm_nonneg d)
  rw [abs_le]
  simp only [appliedCost,fieldCost,inner_add_left,inner_sub_right] at *
  rw [real_inner_comm d (m E)]
  constructor
  · nlinarith only [hLower,hC,hD]
  · nlinarith only [hUpper,show 0 ≤ (2*κ)⁻¹*‖d‖^2 by positivity]

theorem ellipsoid_response_hasFDerivAt {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (κ : ℝ) (hκ : 0 < κ) (hP : ∀ x, κ*‖x‖^2 ≤ energy N (2*Real.pi) x)
    (m : V → V) (hm : ∀ E, Minimizes S (appliedCost g N (2*Real.pi) E) (m E)) (E : V) :
    HasFDerivAt (ellipsoidFreeEnergy S g N) (-innerSL ℝ (m E)) E := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hBig : (fun d : V =>
      ellipsoidFreeEnergy S g N (E+d)-ellipsoidFreeEnergy S g N E -
        (-innerSL ℝ (m E)) d) =O[𝓝 0] (fun d => ‖d‖^2) := by
    apply IsBigO.of_bound (2*κ)⁻¹
    filter_upwards with d
    simpa only [ContinuousLinearMap.neg_apply,innerSL_apply,sub_neg_eq_add,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖d‖)] using
      exact_response_remainder hg N hN κ hκ hP m hm E d
  exact hBig.trans_isLittleO (isLittleO_norm_pow_id (by decide : 1 < 2))
#print axioms ellipsoid_response_hasFDerivAt
end DipoleResponse
end

noncomputable section
namespace DipoleResponse
open scoped RealInnerProductSpace
open Set Metric
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem uniform_ellipsoid_coercivity [ProperSpace V] (N : V →L[ℝ] V)
    (hP : ∀ x ≠ 0, 0 < ⟪N x,x⟫) :
    ∃ κ > 0, ∀ x, κ*‖x‖^2 ≤ energy N.toLinearMap (2*Real.pi) x := by
  have hEn : Continuous (energy N.toLinearMap (2*Real.pi)) :=
    continuous_const.mul (N.continuous.inner continuous_id)
  have hs (x : V) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0:V) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  by_cases H : (sphere (0:V) 1).Nonempty
  · obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn H hEn.continuousOn
    have hu' : u ≠ 0 := by intro h; subst u; simp at hu
    refine ⟨energy N.toLinearMap (2*Real.pi) u, mul_pos (by positivity) (hP _ hu'), fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx,energy]
    have hL : energy N.toLinearMap (2*Real.pi) u ≤
        energy N.toLinearMap (2*Real.pi) (‖x‖⁻¹ • x) := hm (hs x hx)
    have hn := norm_ne_zero_iff.mpr hx
    have hQ : energy N.toLinearMap (2*Real.pi) (‖x‖⁻¹ • x) * ‖x‖^2 =
        energy N.toLinearMap (2*Real.pi) x := by
      unfold energy
      simp only [ContinuousLinearMap.coe_coe,map_smul,real_inner_smul_left,real_inner_smul_right]
      field_simp
      <;> ring
    rw [← hQ]
    exact mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  · refine ⟨1,one_pos,fun x => ?_⟩
    have hx : x = 0 := by by_contra h; exact H ⟨_,hs x h⟩
    simp [hx,energy]

theorem actual_ellipsoid_response [ProperSpace V] {S : Set V} {g : V → ℝ}
    (hS : S.Nonempty) (hg : ConvexOn ℝ S g) (hcl : IsClosed (closedEpigraphSet S g))
    (L R : ℝ) (hb : S ⊆ closedBall 0 R) (hL : ∀ x ∈ S, L ≤ g x)
    (N : V →L[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (hP : ∀ x ≠ 0, 0 < ⟪N x,x⟫) :
    ∃ κ > 0, ∃ m : V → V, ∀ E,
      Minimizes S (appliedCost g N.toLinearMap (2*Real.pi) E) (m E) ∧
      HasFDerivAt (ellipsoidFreeEnergy S g N.toLinearMap) (-innerSL ℝ (m E)) E ∧
      ∀ F, ‖m E-m F‖ ≤ (2*κ)⁻¹*‖E-F‖ := by
  obtain ⟨κ,hκ,hK⟩ := uniform_ellipsoid_coercivity N hP
  have hx (E : V) : ∃ x, Minimizes S (appliedCost g N.toLinearMap (2*Real.pi) E) x := by
    obtain ⟨x,hx,_⟩ := exact_ellipsoid_internal_field_eq4 hS hg hcl L R hb hL N hN hP E
    exact ⟨x,hx.1⟩
  choose m hm using hx
  exact ⟨κ,hκ,m,fun E => ⟨hm E,
    ellipsoid_response_hasFDerivAt hg N.toLinearMap hN κ hκ hK m hm E,
    fun F => opposing_fields_lipschitz hg N.toLinearMap hN _ κ hκ hK E F _ _ (hm E) (hm F)⟩⟩
#print axioms actual_ellipsoid_response
end DipoleResponse
end
