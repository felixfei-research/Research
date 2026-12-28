import ASEPActualPalmExchangeInvariantZeros
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmSupLocalObservable (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M):actualPalmCylinderSupClosure:=
  actualPalmCylinderSupInclusion ⟨actualPalmBoundedOf F M hM,⟨V,hF⟩⟩

theorem actualPalmSupLocalObservableEval (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (η:Site→Bool):
    (actualPalmSupLocalObservable V F hF M hM:ActualPalmBoundedObservable) η=F η:=rfl

def actualPalmSupLocalPair (V W:Finset Site) (F G:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F) (hG:actualPalmObservableSupport W G)
    (M N:ℝ) (hM:∀η,‖F η‖≤M) (hN:∀η,‖G η‖≤N):actualPalmCylinderSupClosure:=
  actualPalmSupLocalObservable (V∪W) (fun η=>star (F η)*G η)
    (fun η ξ h=>by change star (F η)*G η=star (F ξ)*G ξ;rw [hF η ξ (fun x hx=>h x (Finset.mem_union_left _ hx)),hG η ξ (fun x hx=>h x (Finset.mem_union_right _ hx))])
    (M*N) (fun η=>by rw [norm_mul,norm_star];exact mul_le_mul (hM η) (hN η) (norm_nonneg _) ((norm_nonneg _).trans (hM η)))

theorem actualPalmSupLocalMeanWeight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M):
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupLocalObservable V F hF M hM)=
      ∑a:({z:Site//z∈V}→Bool),(actualBernoulliProductWeight ρ a:ℂ)*F (actualCylinderMaskExtend V a):=by
  let f:actualPalmCylinderSubmodule:=⟨actualPalmBoundedOf F M hM,⟨V,hF⟩⟩
  obtain ⟨g,hg,hd,he⟩:=actualPalmBoundedCylinderRepresentation ρ hρ hρ1 (f:ActualPalmBoundedObservable) V hF
  have hh:actualPalmSupLocalObservable V F hF M hM=
      actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g:=by
    apply Subtype.ext;apply lp.ext;exact he
  rw [hh,actualPalmSupMeanCylinder ρ hρ hρ1 V g hg,←actualPalmCylinderMeanWeight ρ hρ hρ1 V g hg]
  apply Finset.sum_congr rfl
  intro a _
  rw [←congrFun he]
  rfl

theorem actualPalmSupLocalPairInner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualPalmSupMean ρ hρ hρ1 (actualPalmSupLocalPair V W (actualCylinderEval ρ s V g) (actualCylinderEval ρ s W h)
      (actualPalmCylinderEvalObservableSupport ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s W h)
      _ _ (actualPalmCylinderUniformBoundEval ρ s V g) (actualPalmCylinderUniformBoundEval ρ s W h))=
    inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderLp W h hh):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  unfold actualPalmSupLocalPair
  rw [actualPalmSupLocalMeanWeight,actualPalmCylinderLpInner]
  rw [←actualCylinderPhysicalInnerExact ρ s hs hχ (V∪W) g h (fun B hB=>hh B (fun h=>hB (h.trans Finset.subset_union_right)))]
  unfold actualCylinderPhysicalInner
  apply Finset.sum_congr rfl
  intro a _
  change (actualBernoulliProductWeight ρ a:ℂ)*(star (actualCylinderEval ρ s V g (actualCylinderMaskExtend (V∪W) a))*actualCylinderEval ρ s W h (actualCylinderMaskExtend (V∪W) a))=_
  rw [actualCylinderEvalEnlarge ρ s V (V∪W) Finset.subset_union_left g hg,
    actualCylinderEvalEnlarge ρ s W (V∪W) Finset.subset_union_right h hh]
  ring

#print axioms actualPalmSupLocalMeanWeight
#print axioms actualPalmSupLocalPairInner
end
end ASEPTwoPin
