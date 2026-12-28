import ASEPActualDegreeOneTagDefectPinMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualOnePinPairEquiv (a:Site):{q:Fin 2→ℤ//(q 0,q 1)≠a}≃{B:Finset Site//B.card=2∧a∈B}:=
  Equiv.ofBijective (fun q=>⟨{a,(q.val 0,q.val 1)},by
    constructor
    · rw [Finset.card_insert_of_notMem (by simpa using Ne.symm q.property)];simp
    · simp⟩) (by
    constructor
    · intro q r h
      have hq:(q.val 0,q.val 1)≠a:=q.property
      have he:({a,(q.val 0,q.val 1)}:Finset Site)={a,(r.val 0,r.val 1)}:=congrArg Subtype.val h
      have hm:(q.val 0,q.val 1)∈({a,(r.val 0,r.val 1)}:Finset Site):=he ▸ (by simp:(q.val 0,q.val 1)∈({a,(q.val 0,q.val 1)}:Finset Site))
      have hh:(q.val 0,q.val 1)=(r.val 0,r.val 1):=by simpa [hq] using hm
      apply Subtype.ext
      funext i;fin_cases i
      · exact congrArg Prod.fst hh
      · exact congrArg Prod.snd hh
    · intro B
      have hc:(B.val.erase a).card=1:=by rw [Finset.card_erase_of_mem B.property.2,B.property.1]
      obtain ⟨x,hx⟩:=Finset.card_eq_one.mp hc
      have hxa:x≠a:=by intro he;subst x;exact Finset.notMem_erase a B.val (hx ▸ (by simp:a∈({a}:Finset Site)))
      refine ⟨⟨actualPalmSiteIndex x,hxa⟩,Subtype.ext ?_⟩
      change insert a {x}=B.val
      rw [←hx,Finset.insert_erase B.property.2])

def actualDegreeOneTagRaisingPair (ρ:ℝ) (j:TaggedShiftKind) (u:JointOrbitSeq) (g:Finset Site→ℂ):ℂ:=
  ∑' B:Finset Site,star (g B)*actualPalmTaggedMarkOperator ρ j (actualDegreeOneCloudCoeff u) B

theorem actualDegreeOneTagRaisingPairExact (ρ:ℝ) (j:TaggedShiftKind) (u:JointOrbitSeq)
    (g:Finset Site→ℂ) (hcard:∀B,B.card≠2→g B=0):
    let a:=squeezeSite (actualPalmDirection j)
    actualDegreeOneTagRaisingPair ρ j u g=
      -(Real.sqrt (ρ*(1-ρ)):ℂ)*(∑' q:Fin 2→ℤ,star (pinSlice a g {(q 0,q 1)})*
        (u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm (q 0,q 1)))-u q)):=by
  intro a
  unfold actualDegreeOneTagRaisingPair
  let F:=fun B:Finset Site=>star (g B)*actualPalmTaggedMarkOperator ρ j (actualDegreeOneCloudCoeff u) B
  let S:Set (Finset Site):={B|B.card=2∧a∈B}
  have hs:Function.support F⊆S:=by
    intro B hB
    by_contra hh
    apply hB
    by_cases hc:B.card=2
    · have ha:a∉B:=fun ha=>hh ⟨hc,ha⟩
      obtain ⟨x,y,hxy,rfl⟩:=Finset.card_eq_two.mp hc
      have hx:x≠a:=fun h=>ha (by simp [h])
      have hy:y≠a:=fun h=>ha (by simp [h])
      unfold F
      rw [actualDegreeOneTaggedMarkPair ρ j u x y hxy]
      change x≠squeezeSite (actualPalmDirection j) at hx
      change y≠squeezeSite (actualPalmDirection j) at hy
      simp only [hx,hy,if_false,mul_zero]
    · simp [F,hcard B hc]
  change ∑' B,F B=_
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' B:{B:Finset Site// B.card=2∧a∈B},F B.val)=_
  rw [←(actualOnePinPairEquiv a).tsum_eq (fun B:{B:Finset Site// B.card=2∧a∈B}=>F B.val)]
  let T:Set (Fin 2→ℤ):={q|(q 0,q 1)≠a}
  let H:=fun q:Fin 2→ℤ=>star (pinSlice a g {(q 0,q 1)})*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm (q 0,q 1)))-u q)
  have ht:Function.support H⊆T:=by
    intro q hq
    by_contra hh
    have he:(q 0,q 1)=a:=not_not.mp hh
    exact hq (by simp [H,pinSlice,he])
  change (∑' q:T,F (actualOnePinPairEquiv a q).val)=-(Real.sqrt (ρ*(1-ρ)):ℂ)*(∑' q,H q)
  rw [←tsum_subtype_eq_of_support_subset ht,←tsum_mul_left]
  apply tsum_congr
  intro q
  have hq:(q.val 0,q.val 1)≠a:=q.property
  change star (g {a,(q.val 0,q.val 1)})*actualPalmTaggedMarkOperator ρ j (actualDegreeOneCloudCoeff u) {a,(q.val 0,q.val 1)}=_
  rw [actualDegreeOneTaggedMarkPair ρ j u a (q.val 0,q.val 1) (Ne.symm hq)]
  have hidx:actualPalmSiteIndex (q.val 0,q.val 1)=q.val:=by funext i;fin_cases i <;> rfl
  change star (g {a,(q.val 0,q.val 1)})*(if a=a then -(Real.sqrt (ρ*(1-ρ)):ℂ)*(u (actualPalmSiteIndex ((actualPalmSiteEquiv j).symm (q.val 0,q.val 1)))-u (actualPalmSiteIndex (q.val 0,q.val 1))) else _)=_
  simp only [if_true,hidx]
  unfold H pinSlice
  rw [if_neg (by simpa using Ne.symm hq)]
  ring

#print axioms actualOnePinPairEquiv
#print axioms actualDegreeOneTagRaisingPairExact
end
end ASEPTwoPin
