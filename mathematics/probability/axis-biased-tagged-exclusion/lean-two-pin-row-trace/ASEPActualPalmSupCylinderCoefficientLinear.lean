import ASEPActualPalmSupCylinderCoefficientMap
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmSupCylinderCoefficientLinear (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):actualPalmCylinderSubmodule→ₗ[ℂ]GlobalCloudL2 where
  toFun:=actualPalmSupCylinderCoeffLp ρ hρ hρ1
  map_add':=by
    intro F G
    obtain ⟨V,g,hg,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
    obtain ⟨W,h,hh,hf⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 G
    let s:=Real.sqrt (ρ*(1-ρ))
    have hsup:∀B,¬B⊆V∪W→(g+h) B=0:=by
      intro B hB
      change g B+h B=0
      rw [hg B (fun h=>hB (h.trans Finset.subset_union_left)),hh B (fun h=>hB (h.trans Finset.subset_union_right)),zero_add]
    have hsum:(((F+G:actualPalmCylinderSubmodule):ActualPalmBoundedObservable):ActualPalmObservable)=
      actualCylinderEval ρ s (V∪W) (g+h):=by
      funext η
      change (F:ActualPalmBoundedObservable) η+(G:ActualPalmBoundedObservable) η=actualCylinderEval ρ s (V∪W) (fun B=>g B+h B) η
      rw [congrFun he η,congrFun hf η,actualCylinderEvalAdd,
        ←actualCylinderEvalEnlarge ρ s V _ Finset.subset_union_left g hg,
        ←actualCylinderEvalEnlarge ρ s W _ Finset.subset_union_right h hh]
    rw [actualPalmSupCylinderCoeffLpExact ρ hρ hρ1 _ _ _ hsup hsum,
      actualPalmSupCylinderCoeffLpExact ρ hρ hρ1 F V g hg he,actualPalmSupCylinderCoeffLpExact ρ hρ hρ1 G W h hh hf]
    apply lp.ext
    rfl
  map_smul':=by
    intro c F
    obtain ⟨V,g,hg,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
    let s:=Real.sqrt (ρ*(1-ρ))
    have hsup:∀B,¬B⊆V→(c • g) B=0:=by
      intro B hB
      simp [Pi.smul_apply,hg B hB]
    have hsum:(((c • F:actualPalmCylinderSubmodule):ActualPalmBoundedObservable):ActualPalmObservable)=
      actualCylinderEval ρ s V (c • g):=by
      funext η
      change c*(F:ActualPalmBoundedObservable) η=_
      rw [congrFun he η]
      exact (actualCylinderEvalScale ρ s V g η c).symm
    rw [actualPalmSupCylinderCoeffLpExact ρ hρ hρ1 _ _ _ hsup hsum,
      actualPalmSupCylinderCoeffLpExact ρ hρ hρ1 F V g hg he]
    apply lp.ext
    rfl

theorem actualPalmBernoulliWeightNonneg {ι:Type*} [Fintype ι] (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (a:ι→Bool):
    0≤actualBernoulliProductWeight ρ a:=by
  unfold actualBernoulliProductWeight
  apply Finset.prod_nonneg
  intro i _
  cases a i <;> simp [actualBulkBernoulliWeight,hρ,hρ1]

theorem actualPalmBernoulliWeightSum {ι:Type*} [Fintype ι] (ρ:ℝ):
    ∑a:ι→Bool,actualBernoulliProductWeight ρ a=1:=by
  unfold actualBernoulliProductWeight
  rw [←Fintype.prod_sum (f:=fun _:ι=>actualBulkBernoulliWeight ρ)]
  simp [actualBulkBernoulliWeight]

theorem actualPalmSupCylinderCoeffNormBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:actualPalmCylinderSubmodule):
    ‖actualPalmSupCylinderCoeffLp ρ hρ hρ1 F‖≤‖F‖:=by
  obtain ⟨V,g,hg,he⟩:=actualPalmCylinderFiniteRepresentation ρ hρ hρ1 F
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  rw [actualPalmSupCylinderCoeffLpExact ρ hρ hρ1 F V g hg he]
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  have h:=actualCylinderPhysicalInnerExact ρ s hs hχ V g g hg
  have h2:=congrArg Complex.re h
  rw [←actualPalmCylinderLpInner V V g g hg hg,inner_self_eq_norm_sq_to_K] at h2
  rw [←RCLike.ofReal_pow] at h2
  change _=(‖actualPalmCylinderLp V g hg‖^2:ℝ) at h2
  rw [←pow_two,←pow_two,←h2]
  unfold actualCylinderPhysicalInner
  rw [Complex.re_sum]
  have ht:∀a:({z:Site//z∈V}→Bool),((actualBernoulliProductWeight ρ a:ℂ)*
      star (actualCylinderEval ρ s V g (actualCylinderMaskExtend V a))*
      actualCylinderEval ρ s V g (actualCylinderMaskExtend V a)).re
     =actualBernoulliProductWeight ρ a*‖actualCylinderEval ρ s V g (actualCylinderMaskExtend V a)‖^2:=by
    intro a
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  simp_rw [ht]
  calc
    _≤∑a:({z:Site//z∈V}→Bool),actualBernoulliProductWeight ρ a*‖F‖^2:=by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (actualPalmBernoulliWeightNonneg ρ hρ.le hρ1.le a)
      rw [←congrFun he]
      exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by simp) (F:ActualPalmBoundedObservable) _) 2
    _=_:=by
      rw [←Finset.sum_mul]
      have hs:∑a:({z:Site//z∈V}→Bool),actualBernoulliProductWeight ρ a=1:=by
        convert @actualPalmBernoulliWeightSum {z:Site//z∈V} (Finset.Subtype.fintype V) ρ using 1
        apply Finset.sum_congr
        · ext a;simp
        · intros;rfl
      rw [hs,one_mul]

#print axioms actualPalmSupCylinderCoefficientLinear
#print axioms actualPalmSupCylinderCoeffNormBound
end
end ASEPTwoPin
