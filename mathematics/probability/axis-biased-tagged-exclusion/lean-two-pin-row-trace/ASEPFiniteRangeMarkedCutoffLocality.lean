import ASEPFiniteRangeMarkedArrowPoissonLocalTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedArrowCylinderSet (D V:Finset Site):Finset ASEPFiniteRangeArrowMark:=
  D.biUnion (fun i=>insert (i,none) ((actualPalmBulkAffectedSites V i).image (fun x=>(i,some x))))

def asepFiniteRangeMarkedSupportStep (D V:Finset Site):Finset Site:=
  (asepFiniteRangeMarkedArrowCylinderSet D V).biUnion (fun a=>asepFiniteRangeArrowBranchSupport V a true∪asepFiniteRangeArrowBranchSupport V a false)

theorem asepFiniteRangeMarkedSupportStepContains (D V:Finset Site) (i:Site) (hi:i∈D) (x:Option Site) (b:Bool)
    (h:∀y,x=some y→y∈actualPalmBulkAffectedSites V i):
    asepFiniteRangeArrowBranchSupport V (i,x) b⊆asepFiniteRangeMarkedSupportStep D V:=by
  have hx:(i,x)∈asepFiniteRangeMarkedArrowCylinderSet D V:=by
    unfold asepFiniteRangeMarkedArrowCylinderSet
    apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,?_⟩
    cases x with
    | none=>exact Finset.mem_insert_self _ _
    | some y=>exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,h y rfl,rfl⟩)
  intro y hy
  unfold asepFiniteRangeMarkedSupportStep
  apply Finset.mem_biUnion.mpr
  refine ⟨(i,x),hx,?_⟩
  cases b
  · exact Finset.mem_union_right _ hy
  · exact Finset.mem_union_left _ hy

theorem asepFiniteRangeMarkedGeneratorSupport (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (V:Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F):
    asepFiniteRangeMarkedSupport D (asepFiniteRangeMarkedSupportStep D V) (asepFiniteRangeMarkedLocalGeneratorLinear D p S F):=by
  intro η ξ c h
  have hb:∀i∈D,∀(x:Option Site) (b:Bool),(∀y,x=some y→y∈actualPalmBulkAffectedSites V i)→
      asepFiniteRangeMarkedBranch D (i,x) b F (η,c)=asepFiniteRangeMarkedBranch D (i,x) b F (ξ,c):=by
    intro i hi x b hx
    exact asepFiniteRangeMarkedBranchSupport D V (i,x) F hF b η ξ c (fun y hy=>h y (asepFiniteRangeMarkedSupportStepContains D V i hi x b hx hy))
  rw [asepFiniteRangeMarkedLocalGeneratorLinearBranches D p S V F hF]
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hb i hi none true (by simp),hb i hi none false (by simp)]
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  have hxa:∀y,(some x:Option Site)=some y→y∈actualPalmBulkAffectedSites V i:=by
    intro y he
    have he':x=y:=Option.some.inj he
    subst y;exact (Finset.mem_inter.mp hx).2
  rw [hb i hi (some x) true hxa,hb i hi (some x) false hxa]

theorem asepFiniteRangeMarkedGeneratorCutoffExact (D:Finset Site) (p:Site→ℝ) (S T:Site→Finset Site) (V:Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F)
    (hS:∀i∈D,actualPalmBulkAffectedSites V i⊆S i)
    (hT:∀i∈D,actualPalmBulkAffectedSites V i⊆T i):
    asepFiniteRangeMarkedLocalGeneratorLinear D p S F=asepFiniteRangeMarkedLocalGeneratorLinear D p T F:=by
  rw [asepFiniteRangeMarkedLocalGeneratorLinearBranches D p S V F hF,asepFiniteRangeMarkedLocalGeneratorLinearBranches D p T V F hF]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.inter_eq_right.mpr (hS i hi),Finset.inter_eq_right.mpr (hT i hi)]

theorem asepFiniteRangeMarkedCutoffPowerEventually (D:Finset Site) (p:Site→ℝ) (V:Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F) (k:ℕ):
    ∃W:Finset Site,∃G:ASEPFiniteRangeMarkedObservable D,asepFiniteRangeMarkedSupport D W G∧
      ∀ᶠn:ℕ in atTop,(asepFiniteRangeMarkedLocalGeneratorLinear D p (asepFiniteRangeArrowSquareCutoff n)^k) F=G:=by
  induction k with
  | zero=>exact ⟨V,F,hF,Eventually.of_forall (fun _=>by simp)⟩
  | succ k ih=>
    obtain ⟨W,G,hG,hE⟩:=ih
    let T:=fun i:Site=>actualPalmBulkAffectedSites W i
    refine ⟨asepFiniteRangeMarkedSupportStep D W,asepFiniteRangeMarkedLocalGeneratorLinear D p T G,asepFiniteRangeMarkedGeneratorSupport D p T W G hG,?_⟩
    let U:Finset Site:=D.biUnion T
    filter_upwards [hE,asepFiniteRangeArrowSquareExhausts U] with n hn hU
    rw [pow_succ',Module.End.mul_apply,hn]
    apply asepFiniteRangeMarkedGeneratorCutoffExact D p _ T W G hG
    · intro i hi x hx;exact hU i (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
    · intro i hi;exact fun _ h=>h

#print axioms asepFiniteRangeMarkedSupportStepContains
#print axioms asepFiniteRangeMarkedGeneratorSupport
#print axioms asepFiniteRangeMarkedGeneratorCutoffExact
#print axioms asepFiniteRangeMarkedCutoffPowerEventually
end
end ASEPTwoPin
