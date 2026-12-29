import ASEPActualPalmMarkedGeneratorFactorialSup
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedSupportStep (V:Finset Site):Finset Site:=
  (actualPalmArrowCylinderSet V).biUnion (fun a=>actualPalmArrowBranchSupport V a true∪actualPalmArrowBranchSupport V a false)

theorem actualPalmMarkedSupportStepContains (V:Finset Site) (i:Fin 4) (x:Option Site) (b:Bool)
    (h:∀y,x=some y→y∈actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))):
    actualPalmArrowBranchSupport V (i,x) b⊆actualPalmMarkedSupportStep V:=by
  have hx:(i,x)∈actualPalmArrowCylinderSet V:=by
    unfold actualPalmArrowCylinderSet
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,?_⟩
    cases x with
    | none=>exact Finset.mem_insert_self _ _
    | some y=>exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,h y rfl,rfl⟩)
  intro y hy
  unfold actualPalmMarkedSupportStep
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,x),hx,?_⟩
  cases b
  · exact Finset.mem_union_right _ hy
  · exact Finset.mem_union_left _ hy

theorem actualPalmMarkedGeneratorSupport (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (V:Finset Site)
    (F:ActualPalmMarkedObservable) (hF:actualPalmMarkedSupport V F):
    actualPalmMarkedSupport (actualPalmMarkedSupportStep V) (actualPalmMarkedGeneratorLinear p S F):=by
  intro η ξ c h
  have hb:∀i (x:Option Site) (b:Bool),(∀y,x=some y→y∈actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)))→
      actualPalmMarkedBranch (i,x) b F (η,c)=actualPalmMarkedBranch (i,x) b F (ξ,c):=by
    intro i x b hx
    exact actualPalmMarkedBranchSupport V (i,x) F hF b η ξ c (fun y hy=>h y (actualPalmMarkedSupportStepContains V i x b hx hy))
  rw [actualPalmMarkedGeneratorLinearBranches p S V F hF]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hb i none true (by simp),hb i none false (by simp)]
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  have hxa:∀y,(some x:Option Site)=some y→y∈actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)):=by
    intro y he
    have he':x=y:=Option.some.inj he
    subst y;exact (Finset.mem_inter.mp hx).2
  rw [hb i (some x) true hxa,hb i (some x) false hxa]

theorem actualPalmMarkedGeneratorCutoffExact (p:Fin 4→ℝ) (S T:Fin 4→Finset Site) (V:Finset Site)
    (F:ActualPalmMarkedObservable) (hF:actualPalmMarkedSupport V F)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i)
    (hT:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆T i):
    actualPalmMarkedGeneratorLinear p S F=actualPalmMarkedGeneratorLinear p T F:=by
  rw [actualPalmMarkedGeneratorLinearBranches p S V F hF,actualPalmMarkedGeneratorLinearBranches p T V F hF]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.inter_eq_right.mpr (hS i),Finset.inter_eq_right.mpr (hT i)]

theorem actualPalmMarkedCutoffPowerEventually (p:Fin 4→ℝ) (V:Finset Site)
    (F:ActualPalmMarkedObservable) (hF:actualPalmMarkedSupport V F) (k:ℕ):
    ∃W:Finset Site,∃G:ActualPalmMarkedObservable,actualPalmMarkedSupport W G∧
      ∀ᶠn:ℕ in atTop,(actualPalmMarkedGeneratorLinear p (actualPalmArrowSquareCutoff n)^k) F=G:=by
  induction k with
  | zero=>exact ⟨V,F,hF,Eventually.of_forall (fun _=>by simp)⟩
  | succ k ih=>
    obtain ⟨W,G,hG,hE⟩:=ih
    let T:=fun i:Fin 4=>actualPalmBulkAffectedSites W (actualPalmDirection (actualNearestTagKind i))
    refine ⟨actualPalmMarkedSupportStep W,actualPalmMarkedGeneratorLinear p T G,actualPalmMarkedGeneratorSupport p T W G hG,?_⟩
    let U:Finset Site:=(Finset.univ:Finset (Fin 4)).biUnion T
    filter_upwards [hE,actualPalmArrowSquareExhausts U] with n hn hU
    rw [pow_succ',Module.End.mul_apply,hn]
    apply actualPalmMarkedGeneratorCutoffExact p _ T W G hG
    · intro i x hx;exact hU i (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)
    · intro i;exact fun _ h=>h

#print axioms actualPalmMarkedSupportStepContains
#print axioms actualPalmMarkedGeneratorSupport
#print axioms actualPalmMarkedGeneratorCutoffExact
#print axioms actualPalmMarkedCutoffPowerEventually
end
end ASEPTwoPin
