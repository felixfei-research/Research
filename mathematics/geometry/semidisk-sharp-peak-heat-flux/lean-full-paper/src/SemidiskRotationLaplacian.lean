import SemidiskRotatedTangentSource
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal Topology ContDiff
namespace SemidiskPhysical

def localRotation (n:Point):Point→L[ℝ]Point:=
  ({toFun:=spatialToLocal 0 n
    map_add':=by intro x y;ext <;> simp [spatialToLocal] <;> ring
    map_smul':=by intro r x;ext <;> simp [spatialToLocal,smul_eq_mul] <;> ring}:Point→ₗ[ℝ]Point).mkContinuous
  (|n.1|+|n.2|) (by
    intro z
    change ‖spatialToLocal 0 n z‖≤_
    rw [Prod.norm_def]
    have h1:|z.1|≤‖z‖:=le_max_left _ _
    have h2:|z.2|≤‖z‖:=le_max_right _ _
    apply max_le
    · simp only [spatialToLocal,Prod.fst_zero,Prod.snd_zero,sub_zero,Real.norm_eq_abs]
      calc _≤|n.2*z.1|+|n.1*z.2|:=by
             simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (n.2*z.1) (-(n.1*z.2))
           _≤_:=by rw [abs_mul,abs_mul,add_mul];nlinarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg n.2),mul_le_mul_of_nonneg_left h2 (abs_nonneg n.1)]
    · simp only [spatialToLocal,Prod.fst_zero,Prod.snd_zero,sub_zero,Real.norm_eq_abs]
      calc _≤|n.1*z.1|+|n.2*z.2|:=abs_add_le _ _
           _≤_:=by rw [abs_mul,abs_mul,add_mul];exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))

theorem localRotation_apply (n z:Point) : localRotation n z=spatialToLocal 0 n z:=rfl

theorem rotationTest_partial {φ:Point→ℝ} (hφ:ContDiff ℝ ∞ φ) (o n z v:Point) :
    fderiv ℝ (φ ∘ spatialToLocal o n) z v=fderiv ℝ φ (spatialToLocal o n z) (localRotation n v) := by
  let L:=localRotation n
  have hA:HasFDerivAt (spatialToLocal o n) L z:=by
    have H:=L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const o z))
    convert H using 1
    · funext p
      change spatialToLocal o n p=localRotation n (p-o)
      rw [localRotation_apply,spatialToLocal_center]
    · simp
  have H:=((hφ.differentiable (by simp) _).hasFDerivAt.comp z hA).fderiv
  rw [H]
  rfl

theorem rotationTest_secondJet {φ:Point→ℝ} (hφ:ContDiff ℝ ∞ φ) (o n z v w:Point) :
    secondJet (φ ∘ spatialToLocal o n) z v w=
      secondJet φ (spatialToLocal o n z) (localRotation n v) (localRotation n w) := by
  have hC:ContDiff ℝ ∞ (φ ∘ spatialToLocal o n):=hφ.comp (by unfold spatialToLocal;fun_prop)
  rw [←secondJet_partial hC,←secondJet_partial hφ]
  have H:(fun p=>fderiv ℝ (φ ∘ spatialToLocal o n) p w)=
    (fun p=>fderiv ℝ φ p (localRotation n w)) ∘ spatialToLocal o n:=funext (fun p=>rotationTest_partial hφ o n p w)
  rw [H]
  have hF:ContDiff ℝ ∞ (fun p=>fderiv ℝ φ p (localRotation n w)):=
    (firstJet_smooth hφ).clm_apply contDiff_const
  exact rotationTest_partial hF o n z v

theorem rotationTest_lap {φ:Point→ℝ} (hφ:ContDiff ℝ ∞ φ) (o n z:Point)
    (hn:n∈UnitNormals) :
    planarLaplacian (φ ∘ spatialToLocal o n) z=planarLaplacian φ (spatialToLocal o n z) := by
  have hC:ContDiff ℝ ∞ (φ ∘ spatialToLocal o n):=hφ.comp (by unfold spatialToLocal;fun_prop)
  rw [lap_secondJet hC,lap_secondJet hφ,rotationTest_secondJet hφ,rotationTest_secondJet hφ]
  have hE:localRotation n (1,0)=n.2•((1,0):Point)+n.1•((0,1):Point):=by ext <;> simp [localRotation_apply,spatialToLocal]
  have hF:localRotation n (0,1)=(-n.1)•((1,0):Point)+n.2•((0,1):Point):=by ext <;> simp [localRotation_apply,spatialToLocal]
  rw [hE,hF]
  simp only [secondJet,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hn':n.1^2+n.2^2=1:=hn
  linear_combination (((fderiv ℝ (fderiv ℝ φ) (spatialToLocal o n z)) (1,0)) (1,0)+
    ((fderiv ℝ (fderiv ℝ φ) (spatialToLocal o n z)) (0,1)) (0,1))*hn'

#print axioms rotationTest_partial
#print axioms rotationTest_secondJet
#print axioms rotationTest_lap
end SemidiskPhysical
