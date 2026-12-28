import ASEPActualDegreeOneUniformSymbol
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualDegreeOneNeighborAtExact (x:Site) (i:Fin 4):
    neighbor x (neighborAt x i) ∧ x≠neighborAt x i:=by
  fin_cases i <;> simp [neighbor,neighborAt,Prod.ext_iff] <;> omega

theorem actualDegreeOneActiveEdgesExact (x:Site):actualReferenceActiveEdges ({x}:Finset Site)=incidentEdges x:=by
  ext e
  constructor
  · intro h
    unfold actualReferenceActiveEdges at h
    simpa using (Finset.mem_filter.mp h).1
  · intro h
    unfold incidentEdges at h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨hn,hne⟩:=actualDegreeOneNeighborAtExact x i
      exact (actualReferenceActiveEdges_mem _ _).mpr ⟨hn,by simp [Ne.symm hne]⟩
    · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨hn,hne⟩:=actualDegreeOneNeighborAtExact x i
      exact (actualReferenceActiveEdges_mem _ _).mpr ⟨(neighbor_symm _ _).mp hn,by simp [hne,Ne.symm hne]⟩

theorem actualDegreeOneIncidentDisjoint (x:Site):
    Disjoint ((neighborSites x).image (fun y=>(x,y))) ((neighborSites x).image (fun y=>(y,x))):=by
  apply Finset.disjoint_left.mpr
  intro e h h'
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
  obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h'
  have hyx:y=x:=(congrArg Prod.snd he).symm
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hy
  exact (actualDegreeOneNeighborAtExact x i).2 (hi.trans hyx).symm

theorem actualDegreeOneCloudNeighborEnergyExact (u:JointOrbitSeq) (x:Site):
  (∑e∈actualReferenceActiveEdges ({x}:Finset Site),
    ENNReal.ofReal (‖actualDegreeOneCloudCoeff u {x}-actualDegreeOneCloudCoeff u (swapSet e.1 e.2 {x})‖^2))=
   2*∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex (neighborAt x i))‖^2):=by
  rw [actualDegreeOneActiveEdgesExact]
  let F:Site×Site→ℝ≥0∞:=fun e=>ENNReal.ofReal (‖actualDegreeOneCloudCoeff u {x}-actualDegreeOneCloudCoeff u (swapSet e.1 e.2 {x})‖^2)
  change (∑e∈incidentEdges x,F e)=_
  unfold incidentEdges
  rw [Finset.sum_union (actualDegreeOneIncidentDisjoint x)]
  have hh (y:Site):F (x,y)=ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex y)‖^2):=by
    dsimp [F]
    rw [show swapSet x y ({x}:Finset Site)={y} by simp [swapSet],actualDegreeOneCloudCoeff_singleton,actualDegreeOneCloudCoeff_singleton]
  have hh' (y:Site):F (y,x)=F (x,y):=by simp [F,swapSet_symm]
  rw [Finset.sum_image (by intro a _ b _ h;exact congrArg Prod.snd h),
      Finset.sum_image (by intro a _ b _ h;exact congrArg Prod.fst h)]
  simp_rw [hh',hh]
  rw [←two_mul]
  unfold neighborSites
  rw [Finset.sum_image]
  intro a _ b _ h
  fin_cases a <;> fin_cases b <;> simp [neighborAt,Prod.ext_iff] at h ⊢ <;> omega

theorem actualDegreeOneCloudReferenceExact (u:JointOrbitSeq):
    complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)=
    2*∑' x:Site,∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex (neighborAt x i))‖^2):=by
  rw [actualReferenceFiniteEnergy]
  let S:Set (Finset Site):={B|B.card=1}
  let F:Finset Site→ℝ≥0∞:=fun B=>if B.card=1 then ∑e∈actualReferenceActiveEdges B,ENNReal.ofReal (‖actualDegreeOneCloudCoeff u B-actualDegreeOneCloudCoeff u (swapSet e.1 e.2 B)‖^2) else 0
  have hs:Function.support F⊆S:=by
    intro B h
    by_contra hh
    exact h (if_neg hh)
  change ∑' B,F B=_
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' B:{B:Finset Site // B.card=1},F B.val)=_
  rw [←actualDegreeOneCloudEquiv.tsum_eq (fun B:{B:Finset Site // B.card=1}=>F B.val)]
  have h (k:Fin 2→ℤ):F (actualDegreeOneCloudEquiv k).val=
      2*∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex (k 0,k 1))-u (actualPalmSiteIndex (neighborAt (k 0,k 1) i))‖^2):=by
    change F {(k 0,k 1)}=_
    unfold F
    rw [if_pos (by simp)]
    exact actualDegreeOneCloudNeighborEnergyExact u _
  simp_rw [h]
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact jointIndexEquiv.tsum_eq (fun x:Site=>∑i:Fin 4,ENNReal.ofReal (‖u (actualPalmSiteIndex x)-u (actualPalmSiteIndex (neighborAt x i))‖^2))

#print axioms actualDegreeOneActiveEdgesExact
#print axioms actualDegreeOneCloudReferenceExact
end
end ASEPTwoPin
