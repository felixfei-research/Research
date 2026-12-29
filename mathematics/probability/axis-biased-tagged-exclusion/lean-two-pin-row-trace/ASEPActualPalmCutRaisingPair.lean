import ASEPActualPalmMeanConveyorGlobalStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualCutRaisingCoeff (a b:Site) (f:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPinCreation b (actualPinNumberCoeff a f) B-actualPinCreation a (actualPinNumberCoeff b f) B

theorem actualCutRaisingCoeffExact (a b:Site) (hab:a≠b) (f:Finset Site→ℂ) (B:Finset Site):
    actualCutRaisingCoeff a b f B=if a∈B∧b∈B then f (B.erase b)-f (swapSet a b (B.erase b)) else 0:=by
  unfold actualCutRaisingCoeff actualPinCreation actualPinNumberCoeff
  by_cases ha:a∈B <;> by_cases hb:b∈B
  · have hs:swapSet a b (B.erase b)=B.erase a:=by
      rw [swapSet_symm];exact actualSwapEraseBoth b a hab.symm B hb ha
    simp [ha,hb,hab,hab.symm,hs]
  · simp [ha,hb]
  · simp [ha,hb]
  · simp [ha,hb]

def ActualCutChildPair (n:ℕ) (a b:Site):= {B:Finset Site//B.card=n+1∧a∈B∧b∈B}

theorem actualCutRaisingPairExact (n:ℕ) (a b:Site) (hab:a≠b) (f g:Finset Site→ℂ) (hg:∀B,B.card≠n+1→g B=0):
    actualCylinderCoefficientInner g (actualCutRaisingCoeff a b f)=
      ∑'B:ActualCutChildPair n a b,star (g B.val)*(f (B.val.erase b)-f (swapSet a b (B.val.erase b))):=by
  unfold actualCylinderCoefficientInner
  let F:Finset Site→ℂ:=fun B=>star (g B)*actualCutRaisingCoeff a b f B
  have hs:Function.support F⊆{B|B.card=n+1∧a∈B∧b∈B}:=by
    intro B hB;by_contra h
    by_cases hc:B.card=n+1
    · have hne:¬(a∈B∧b∈B):=fun hh=>h ⟨hc,hh⟩
      exact hB (by simp [F,actualCutRaisingCoeffExact a b hab,hne])
    · exact hB (by simp [F,hg B hc])
  change (∑'B,F B)=_
  rw [←tsum_subtype_eq_of_support_subset hs]
  apply tsum_congr
  intro B
  change star (g B.val)*actualCutRaisingCoeff a b f B.val=_
  rw [actualCutRaisingCoeffExact a b hab,if_pos B.property.2]

theorem actualCutRaisingPairBound (n:ℕ) (a b:Site) (hab:a≠b) (f g:Finset Site→ℂ)
    (hg:∀B,B.card≠n+1→g B=0) (hfE:actualBondEnergy n f a b≠⊤) (hgM:complexPinMass (n+1) g a b≠⊤):
    ENNReal.ofReal (‖actualCylinderCoefficientInner g (actualCutRaisingCoeff a b f)‖^2)≤
      complexPinMass (n+1) g a b*actualBondEnergy n f a b:=by
  let U:=fun B:ActualCutChildPair n a b=>f (B.val.erase b)-f (swapSet a b (B.val.erase b))
  let V:=fun B:ActualCutChildPair n a b=>g B.val
  let e:ActualCutChildPair n a b→Finset Site:=fun B=>B.val.erase b
  have hi:Function.Injective e:=by
    intro X Y h;apply Subtype.ext
    have he:=congrArg (insert b) h
    simpa [e,Finset.insert_erase X.property.2.2,Finset.insert_erase Y.property.2.2] using he
  have hU:(∑' B:ActualCutChildPair n a b,ENNReal.ofReal (‖U B‖^2))≤actualBondEnergy n f a b:=by
    unfold actualBondEnergy
    have h:=ENNReal.tsum_comp_le_tsum_of_injective hi (fun B=>if B.card=n then ENNReal.ofReal (‖f B-f (swapSet a b B)‖^2) else 0)
    convert h using 1
    apply tsum_congr;intro B
    have hc:(B.val.erase b).card=n:=by rw [Finset.card_erase_of_mem B.property.2.2,B.property.1,Nat.add_sub_cancel]
    simp [e,U,hc]
  have hV:(∑' B:ActualCutChildPair n a b,ENNReal.ofReal (‖V B‖^2))≤complexPinMass (n+1) g a b:=by
    unfold complexPinMass
    have h:=ENNReal.tsum_comp_le_tsum_of_injective (f:=fun B:ActualCutChildPair n a b=>B.val) Subtype.val_injective (fun B:Finset Site=>if B.card=n+1∧a∈B∧b∈B then ENNReal.ofReal (‖g B‖^2) else 0)
    convert h using 1
    apply tsum_congr;intro B
    simp [V,B.property]
  have hUs:Summable fun B=>‖U B‖^2:=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal (ne_top_of_le_ne_top hfE hU)
  have hVs:Summable fun B=>‖V B‖^2:=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal (ne_top_of_le_ne_top hgM hV)
  rw [actualCutRaisingPairExact n a b hab f g hg]
  have hh:=ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy U V hUs hVs).2
  rw [ENNReal.ofReal_mul (tsum_nonneg fun _=>sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hVs,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hUs] at hh
  exact hh.trans (mul_le_mul' hV hU)

#print axioms actualCutRaisingPairExact
#print axioms actualCutRaisingPairBound
end
end ASEPTwoPin
