import ASEPActualPalmCylinderPermutation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCylinderEvalSupportCongr (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η ξ:Site→Bool)
    (h:∀x∈V,η x=ξ x):
    actualCylinderEval ρ s V g η=actualCylinderEval ρ s V g ξ:=by
  unfold actualCylinderEval
  apply Finset.sum_congr rfl;intro B hB
  congr 1
  apply Finset.prod_congr rfl;intro x hx
  rw [h x ((Finset.mem_powerset.mp hB) hx)]

def actualCylinderMaskExtend (V:Finset Site) (m:({z:Site//z∈V})→Bool) (x:Site):Bool:=
  if h:x∈V then m ⟨x,h⟩ else false

def actualCylinderSquaredCoefficient (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  actualCylinderCoefficientOfObservable ρ s V (fun m=>(‖actualCylinderEval ρ s V g (actualCylinderMaskExtend V m)‖^2:ℝ))

theorem actualCylinderSquaredSupport (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    ∀B,¬B⊆V→actualCylinderSquaredCoefficient ρ s V g B=0:=
  actualCylinderCoefficientSupport ρ s V _

theorem actualCylinderSquaredEval (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s V (actualCylinderSquaredCoefficient ρ s V g) η=(‖actualCylinderEval ρ s V g η‖^2:ℝ):=by
  unfold actualCylinderSquaredCoefficient
  rw [actualCylinderObservableReconstruct ρ s hs hχ]
  rw [actualCylinderEvalSupportCongr ρ s V g (actualCylinderMaskExtend V (fun x=>η x.val)) η (by intro x hx;simp [actualCylinderMaskExtend,hx])]

theorem actualJumpNormSquaredIdentity (x y:ℂ):
    2*(star x*(y-x)).re=‖y‖^2-‖x‖^2-‖y-x‖^2:=by
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.star_def]
  ring

#print axioms actualCylinderSquaredSupport
#print axioms actualCylinderSquaredEval
#print axioms actualJumpNormSquaredIdentity
end
end ASEPTwoPin
