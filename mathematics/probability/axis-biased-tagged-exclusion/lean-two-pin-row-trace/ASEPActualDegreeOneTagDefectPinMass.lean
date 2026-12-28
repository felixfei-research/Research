import ASEPActualDegreeOneTagDefectSupport
import ASEPActualAffectedRowsTrace
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualOnePinMaskedLine (a:Site) (D:Finset ℤ) (g:Finset Site→ℂ) (q:Fin 2→ℤ):ℂ:=
  if q 1∈D then pinSlice a g {(q 0,q 1)} else 0

theorem actualOnePinMaskedLineMass (a:Site) (D:Finset ℤ) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2) (hcard:∀ B,B.card≠2→g B=0):
    (∑' q:Fin 2→ℤ,ENNReal.ofReal (‖actualOnePinMaskedLine a D g q‖^2))≤
      (D.card:ℝ≥0∞)*4*complexExchangeEnergy 2 g:=by
  let F:=fun q:Fin 2→ℤ=>ENNReal.ofReal (‖actualOnePinMaskedLine a D g q‖^2)
  let S:Set (Fin 2→ℤ):={q|q 1∈D ∧ (q 0,q 1)≠a}
  have hs:Function.support F⊆S:=by
    intro q hq
    by_contra h
    apply hq
    by_cases h1:q 1∈D
    · have he:(q 0,q 1)=a:=by by_contra hh;exact h ⟨h1,hh⟩
      simp [F,actualOnePinMaskedLine,h1,pinSlice,he]
    · simp [F,actualOnePinMaskedLine,h1]
  change ∑' q,F q≤_
  rw [←tsum_subtype_eq_of_support_subset hs]
  let H:S→Finset Site:=fun q=>{a,(q.val 0,q.val 1)}
  have hi:Function.Injective H:=by
    intro q r h
    have hq:(q.val 0,q.val 1)≠a:=q.property.2
    have hr:(r.val 0,r.val 1)≠a:=r.property.2
    have he:(q.val 0,q.val 1)=(r.val 0,r.val 1):=by
      change ({a,(q.val 0,q.val 1)}:Finset Site)={a,(r.val 0,r.val 1)} at h
      have hm:(q.val 0,q.val 1)∈({a,(r.val 0,r.val 1)}:Finset Site):=h ▸ (by simp:(q.val 0,q.val 1)∈({a,(q.val 0,q.val 1)}:Finset Site))
      simpa [hq] using hm
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  let E:=fun B:Finset Site=>if B.card=2 ∧ a∈B ∧ ∃ y∈B,y≠a∧y.2∈D then ENNReal.ofReal (‖g B‖^2) else 0
  have hh (q:S):F q.val=E (H q):=by
    have hq:(q.val 0,q.val 1)≠a:=q.property.2
    have hD:q.val 1∈D:=q.property.1
    unfold F E H actualOnePinMaskedLine pinSlice
    rw [if_pos hD,if_neg (by simpa using Ne.symm hq)]
    have hc:({a,(q.val 0,q.val 1)}:Finset Site).card=2:=by rw [Finset.card_insert_of_notMem (by simpa using Ne.symm hq)];simp
    have hh:({a,(q.val 0,q.val 1)}:Finset Site).card=2 ∧ a∈({a,(q.val 0,q.val 1)}:Finset Site)∧∃y∈({a,(q.val 0,q.val 1)}:Finset Site),y≠a∧y.2∈D:=⟨hc,by simp,⟨(q.val 0,q.val 1),by simp,hq,hD⟩⟩
    rw [if_pos hh]
  simp_rw [hh]
  apply (ENNReal.tsum_comp_le_tsum_of_injective hi E).trans
  change rowHitMass 2 g a D≤_
  simpa using actualAffectedRowsTrace 2 g hcard hg a D

theorem actualDegreeOneTagDefectPinDual (j:TaggedShiftKind) (u:JointOrbitSeq) (a:Site)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hcard:∀B,B.card≠2→g B=0)
    (huE:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hgE:complexExchangeEnergy 2 g≠⊤):
    ENNReal.ofReal (‖∑' q:Fin 2→ℤ,star (pinSlice a g {(q 0,q 1)})*actualDegreeOneTagDefect j u q‖^2)≤
      120*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)*complexExchangeEnergy 2 g:=by
  let D:Finset ℤ:={-1,0,1}
  let F:=actualDegreeOneTagDefect j u
  let G:=actualOnePinMaskedLine a D g
  have hF:Summable fun q=>‖F q‖^2:=by
    have hfin: (∑' q,ENNReal.ofReal (‖F q‖^2))≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) huE) (actualDegreeOneTagDefectMass j u)
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin
  have hGm:(∑' q,ENNReal.ofReal (‖G q‖^2))≤12*complexExchangeEnergy 2 g:=by
    have h:=actualOnePinMaskedLineMass a D g hg hcard
    norm_num [D] at h
    simpa [G,D] using h
  have hG:Summable fun q=>‖G q‖^2:=by
    have hfin: (∑' q,ENNReal.ofReal (‖G q‖^2))≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hgE) hGm
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin
  have he:∀q,star (pinSlice a g {(q 0,q 1)})*actualDegreeOneTagDefect j u q=star (G q)*F q:=by
    intro q
    by_cases hh:q 1∈D
    · simp [G,F,actualOnePinMaskedLine,hh]
    · rw [actualDegreeOneTagDefectOutside j u q hh]
      simp [G,F,actualOnePinMaskedLine,hh,actualDegreeOneTagDefectOutside j u q hh]
  simp_rw [he]
  apply (ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy F G hF hG).2).trans
  rw [ENNReal.ofReal_mul (tsum_nonneg fun _=>sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hF,ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hG]
  apply (mul_le_mul' hGm (actualDegreeOneTagDefectMass j u)).trans_eq
  ring

#print axioms actualOnePinMaskedLineMass
#print axioms actualDegreeOneTagDefectPinDual
end
end ASEPTwoPin
