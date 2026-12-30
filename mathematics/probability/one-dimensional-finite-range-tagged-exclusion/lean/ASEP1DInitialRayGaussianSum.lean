import ASEP1DInitialBernoulliGaussianSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
def initialRayIndex (positive:Bool):ℕ↪ℤ:=
  ⟨fun j=>if positive then (j:ℤ) else -(j:ℤ)-1,by intro a b h;cases positive <;> simp_all <;> omega⟩
theorem initialRayGaussianSum_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (V:Finset ℕ) (w:ℕ→ℝ) (hw:∀x∈V,|w x|≤1):
    ‖(∫η,asepCharacteristicPhase (∑j∈V,w j*labCenteredOcc ρ η (initialRayIndex positive j))∂palmMeasure ρ hρ hρ1)-
       (Real.exp (-(ρ*(1-ρ)/2)*(∑j∈V,(w j)^2)):ℂ)‖≤5*(∑j∈V,|w j|^3):=by
  let e:=initialRayIndex positive
  let W:=fun x:ℤ=>if h:∃j:ℕ,e j=x then w h.choose else 0
  have hW:∀j:ℕ,W (e j)=w j:=by
    intro j
    unfold W
    rw [dif_pos (show ∃k:ℕ,e k=e j from ⟨j,rfl⟩)]
    congr 1
    exact e.injective (Exists.choose_spec (show ∃k:ℕ,e k=e j from ⟨j,rfl⟩))
  have H:=initialBernoulliGaussianSum_bound ρ hρ hρ1 (V.map e) W (fun x hx=>by obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hx;rw [hW];exact hw j hj)
  simp_rw [Finset.sum_map,hW] at H
  exact H
def initialRaySum (ρ:ℝ) (η:ℤ→Bool) (positive:Bool) (m:ℕ):ℝ:=
  (if positive then -1 else 1)*(∑j∈Finset.range m,labCenteredOcc ρ η (initialRayIndex positive j))
theorem initialHeightRay_eq_positive (ρ:ℝ) (η:ℤ→Bool) (x:ℤ) (hx:0≤x):
    initialHeightRay ρ η x=initialRaySum ρ η true x.natAbs:=by
  unfold initialHeightRay initialRaySum initialRayIndex
  rw [if_pos hx,show x.natAbs=x.toNat by omega]
  simp
theorem initialHeightRay_eq_negative (ρ:ℝ) (η:ℤ→Bool) (x:ℤ) (hx:x≤0):
    initialHeightRay ρ η x=initialRaySum ρ η false x.natAbs:=by
  by_cases h:x=0
  · subst x; simp [initialHeightRay,initialRaySum]
  · unfold initialHeightRay initialRaySum initialRayIndex
    rw [if_neg (by omega:¬0≤x)]
    simp
#print axioms initialRayGaussianSum_bound
#print axioms initialHeightRay_eq_positive
#print axioms initialHeightRay_eq_negative
end
end ASEP1D
