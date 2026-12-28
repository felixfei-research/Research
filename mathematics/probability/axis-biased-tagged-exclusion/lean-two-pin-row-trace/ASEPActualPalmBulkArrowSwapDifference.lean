import ASEPActualPalmPhysicalArrowEnergyBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmBulkArrowSwapDifference (F:ActualPalmObservable) (i:Fin 4) (x:Site)
    (hx:x≠0) (hy:x+actualPalmDirection (actualNearestTagKind i)≠0) (η:Site→Bool):
    let a:=squeezeSite x
    let b:=squeezeSite (x+actualPalmDirection (actualNearestTagKind i))
    let e:=Equiv.swap a b
    let D:=fun ζ=>F (actualPalmArrowUpdate (i,some x) ζ)-F ζ
    F (η∘e)-F η=D η-D (η∘e):=by
  dsimp only
  let z:=actualPalmDirection (actualNearestTagKind i)
  let a:=squeezeSite x
  let b:=squeezeSite (x+z)
  let e:=Equiv.swap a b
  have hab:a≠b:=by
    intro h
    have he:=congrArg unSqueezeSite h
    have he':x=x+z:=by simpa [a,b,unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] using he
    exact actualPalmDirection_nonzero (actualNearestTagKind i) (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
  have hneq:x≠-z:=fun h=>hy (by change x+z=0;rw [h,neg_add_cancel])
  have hep:(η∘e)∘e=η:=by
    funext y
    change η (e (e y))=η y
    rw [Equiv.swap_apply_self]
  unfold actualPalmArrowUpdate
  change F (η∘e)-F η=
    (F (if x=0∨x= -z then η else if η a && !(η b) then η∘e else η)-F η)-
    (F (if x=0∨x= -z then η∘e else if (η∘e) a && !((η∘e) b) then (η∘e)∘e else η∘e)-F (η∘e))
  simp only [hx,hneq,or_self,if_false,Function.comp_apply,hep]
  change _=(F (if η a && !(η b) then η∘e else η)-F η)-
    (F (if η (e a) && !(η (e b)) then η else η∘e)-F (η∘e))
  rw [show e a=b from Equiv.swap_apply_left _ _,show e b=a from Equiv.swap_apply_right _ _]
  have hsame (h:η a=η b):η∘e=η:=by
    funext y
    change η (Equiv.swap a b y)=η y
    by_cases hy:y=a
    · subst y;rw [Equiv.swap_apply_left];exact h.symm
    · by_cases hy':y=b
      · subst y;rw [Equiv.swap_apply_right];exact h
      · rw [Equiv.swap_apply_of_ne_of_ne hy hy']
  cases ha:η a <;> cases hb:η b
  · rw [hsame (by rw [ha,hb])];simp [ha,hb]
  · simp [ha,hb]
  · simp [ha,hb]
  · rw [hsame (by rw [ha,hb])];simp [ha,hb]

theorem actualPalmCylinderLpPermutationNorm (e:Site≃Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ‖actualPalmCylinderLp (V.map e.toEmbedding) (actualCloudPermutation e g) (actualCylinderPermutationSupport V e g hG)‖=
      ‖actualPalmCylinderLp V g hG‖:=by
  have h:=actualPalmCylinderLpNormSq (V.map e.toEmbedding) (actualCloudPermutation e g) (actualCylinderPermutationSupport V e g hG)
  have h' := actualPalmCylinderLpNormSq V g hG
  unfold actualCylinderCoefficientNormSq at h h'
  unfold actualCloudPermutation at h
  have ht: (∑'B:Finset Site,‖g (B.map e.symm.toEmbedding)‖^2)=∑'B:Finset Site,‖g B‖^2:=(actualCylinderCloudEquiv e.symm).tsum_eq (fun B=>‖g B‖^2)
  rw [ht] at h
  change ‖actualPalmCylinderLp (V.map e.toEmbedding) (actualCloudPermutation e g) (actualCylinderPermutationSupport V e g hG)‖^2=∑'B:Finset Site,‖g B‖^2 at h
  nlinarith only [h,h',norm_nonneg (actualPalmCylinderLp (V.map e.toEmbedding) (actualCloudPermutation e g) (actualCylinderPermutationSupport V e g hG)),norm_nonneg (actualPalmCylinderLp V g hG)]

#print axioms actualPalmBulkArrowSwapDifference
#print axioms actualPalmCylinderLpPermutationNorm
end
end ASEPTwoPin
