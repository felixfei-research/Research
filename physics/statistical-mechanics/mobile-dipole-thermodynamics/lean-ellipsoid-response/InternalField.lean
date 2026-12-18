import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

noncomputable section
namespace DipoleResponse
open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def fieldCost (g : V → ℝ) (H m : V) : ℝ := g m - ⟪H,m⟫
def energy (N : V →ₗ[ℝ] V) (c : ℝ) (m : V) : ℝ := c * ⟪N m,m⟫
def appliedCost (g : V → ℝ) (N : V →ₗ[ℝ] V) (c : ℝ) (E m : V) : ℝ :=
  fieldCost g E m + energy N c m
def internalField (N : V →ₗ[ℝ] V) (c : ℝ) (E m : V) : V := E - (2*c) • N m
def Minimizes (S : Set V) (f : V → ℝ) (m : V) : Prop :=
  m ∈ S ∧ ∀ x ∈ S, f m ≤ f x

theorem energy_segment (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (c t : ℝ) (m d : V) :
    energy N c (m+t • d) = energy N c m + t*((2*c)*⟪N m,d⟫) + t^2*energy N c d := by
  unfold energy
  simp only [map_add, map_smul, inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  rw [hN d m]
  ring

theorem applied_internal_gap (g : V → ℝ) (N : V →ₗ[ℝ] V)
    (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫) (c : ℝ) (E m x : V) :
    appliedCost g N c E x - appliedCost g N c E m =
      fieldCost g (internalField N c E m) x - fieldCost g (internalField N c E m) m +
        energy N c (x-m) := by
  have H := energy_segment N hN c 1 m (x-m)
  simp only [one_smul, add_sub_cancel, one_mul, one_pow] at H
  simp only [appliedCost,fieldCost,internalField,inner_sub_left,inner_sub_right,
    real_inner_smul_left] at H ⊢
  linear_combination H

theorem minimize_internal_of_applied {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (c : ℝ) (E m : V) (hm : Minimizes S (appliedCost g N c E) m) :
    Minimizes S (fieldCost g (internalField N c E m)) m := by
  refine ⟨hm.1,fun x hx => ?_⟩
  let H := internalField N c E m
  apply le_of_forall_pos_le_add
  intro ε hε
  let K := max 0 (energy N c (x-m))
  let t := min 1 (ε/(K+1))
  have hK : 0 ≤ K := le_max_left _ _
  have ht : 0 < t := lt_min one_pos (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hb : t*energy N c (x-m) ≤ ε := by
    have hA : t ≤ ε/(K+1) := min_le_right _ _
    have hB := (le_div_iff₀ (show 0 < K+1 by linarith)).mp hA
    have hC := mul_le_mul_of_nonneg_left (le_max_right 0 (energy N c (x-m))) ht.le
    linarith
  let y := (1-t) • m + t • x
  have hy : y ∈ S := hg.1 hm.1 hx (sub_nonneg.mpr ht1) ht.le (by ring)
  have hconv : g y ≤ (1-t)*g m + t*g x := hg.2 hm.1 hx (sub_nonneg.mpr ht1) ht.le (by ring)
  have hfield : fieldCost g H y ≤ (1-t)*fieldCost g H m+t*fieldCost g H x := by
    unfold y fieldCost at *
    simp only [inner_add_right,real_inner_smul_right]
    linarith
  have hdist : y-m = t • (x-m) := by unfold y; module
  have hE : energy N c (y-m) = t^2*energy N c (x-m) := by
    rw [hdist]
    unfold energy
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  have hgap := applied_internal_gap g N hN c E m y
  change _ = fieldCost g H y - fieldCost g H m + energy N c (y-m) at hgap
  have hmin := hm.2 y hy
  have hT : 0 ≤ t*(fieldCost g H x - fieldCost g H m + t*energy N c (x-m)) := by
    nlinarith only [hfield,hE,hgap,hmin]
  have h := nonneg_of_mul_nonneg_right hT ht
  change fieldCost g H m ≤ fieldCost g H x + ε
  linarith

theorem internal_field_subtraction {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (c : ℝ) (E m : V) (hm : Minimizes S (appliedCost g N c E) m) :
    Minimizes S (fieldCost g (internalField N c E m)) m ∧
      appliedCost g N c E m = fieldCost g (internalField N c E m) m - energy N c m := by
  refine ⟨minimize_internal_of_applied hg N hN c E m hm,?_⟩
  simp only [appliedCost, fieldCost, internalField,energy,inner_sub_left,real_inner_smul_left]
  ring
#print axioms internal_field_subtraction
end DipoleResponse
end

noncomputable section
namespace DipoleResponse
open scoped RealInnerProductSpace
open Set Metric
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def closedEpigraphSet (S : Set V) (g : V → ℝ) : Set (V × ℝ) :=
  {z | z.1 ∈ S ∧ g z.1 ≤ z.2}

theorem ellipsoid_minimizer_exists [ProperSpace V] {S : Set V} {g : V → ℝ}
    (hS : S.Nonempty) (hcl : IsClosed (closedEpigraphSet S g))
    (L R : ℝ) (hb : S ⊆ closedBall 0 R) (hL : ∀ x ∈ S, L ≤ g x)
    (N : V →L[ℝ] V) (c : ℝ) (hP : ∀ x, 0 ≤ energy N.toLinearMap c x)
    (E : V) : ∃ m, Minimizes S (appliedCost g N.toLinearMap c E) m := by
  obtain ⟨x₀,hx₀⟩ := hS
  let B := appliedCost g N.toLinearMap c E x₀ + ‖E‖*R
  let T := (closedBall (0:V) R) ×ˢ Icc L B
  let A := T ∩ closedEpigraphSet S g
  let Ψ : V × ℝ → ℝ := fun z => z.2 - ⟪E,z.1⟫ + energy N.toLinearMap c z.1
  have hbound (x : V) (hx : x ∈ S) : ⟪E,x⟫ ≤ ‖E‖*R :=
    (real_inner_le_norm E x).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_zero_right] using hb hx) (norm_nonneg _))
  have hB₀ : g x₀ ≤ B := by
    unfold B appliedCost fieldCost
    linarith [hbound x₀ hx₀,hP x₀]
  have hxA : (x₀,g x₀) ∈ A := ⟨⟨hb hx₀, hL x₀ hx₀,hB₀⟩,hx₀,le_rfl⟩
  have hK : IsCompact A := ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right hcl
  have hC : Continuous Ψ := by
    unfold Ψ energy
    exact ((continuous_snd.sub (continuous_const.inner continuous_fst)).add
      (continuous_const.mul ((N.continuous.comp continuous_fst).inner continuous_fst)))
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn ⟨_,hxA⟩ hC.continuousOn
  have hzS : z.1 ∈ S := hz.2.1
  have hzG : g z.1 ≤ z.2 := hz.2.2
  have hΨ (x : V) : Ψ (x,g x) = appliedCost g N.toLinearMap c E x := rfl
  have hsmall : appliedCost g N.toLinearMap c E z.1 ≤ Ψ z := by
    unfold Ψ appliedCost fieldCost
    linarith
  refine ⟨z.1,hzS,fun y hy => ?_⟩
  by_cases hGy : g y ≤ B
  · exact hsmall.trans ((show Ψ z ≤ Ψ (y,g y) from hmin
      ⟨⟨hb hy,hL y hy,hGy⟩,hy,le_rfl⟩).trans_eq (hΨ y))
  · have hh : appliedCost g N.toLinearMap c E x₀ < appliedCost g N.toLinearMap c E y := by
      unfold B at hGy
      unfold appliedCost fieldCost at hGy ⊢
      linarith [hP y,hbound y hy]
    exact hsmall.trans (((show Ψ z ≤ Ψ (x₀,g x₀) from hmin hxA).trans_eq (hΨ x₀)).trans hh.le)

theorem minimizer_gap {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (c : ℝ) (E m x : V) (hm : Minimizes S (appliedCost g N c E) m) (hx : x ∈ S) :
    energy N c (x-m) ≤ appliedCost g N c E x - appliedCost g N c E m := by
  have H := (minimize_internal_of_applied hg N hN c E m hm).2 x hx
  rw [applied_internal_gap g N hN c E m x]
  linarith

theorem minimizer_unique {S : Set V} {g : V → ℝ} (hg : ConvexOn ℝ S g)
    (N : V →ₗ[ℝ] V) (hN : ∀ x y, ⟪N x,y⟫ = ⟪N y,x⟫)
    (c : ℝ) (hpos : ∀ d ≠ 0, 0 < energy N c d) (E m n : V)
    (hm : Minimizes S (appliedCost g N c E) m)
    (hn : Minimizes S (appliedCost g N c E) n) : m = n := by
  by_contra H
  have hD := hpos (n-m) (sub_ne_zero.mpr (Ne.symm H))
  have hgap := minimizer_gap hg N hN c E m n hm hn.1
  have hrev := hn.2 m hm.1
  linarith
#print axioms ellipsoid_minimizer_exists
#print axioms minimizer_unique
end DipoleResponse
end
