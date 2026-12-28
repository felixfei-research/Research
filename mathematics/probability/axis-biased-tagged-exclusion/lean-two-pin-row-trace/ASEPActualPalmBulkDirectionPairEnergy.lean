import ASEPActualPalmSpectatorPairEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmBulkDirectedSitePair (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (z x:Site):ℝ:=
  if x=0 ∨ x= -z then 0 else
    actualBulkSpectatorDirectedPair ρ s (actualSiteSpectatorCoefficients
      ((V.erase (squeezeSite x)).erase (squeezeSite (x+z))) (squeezeSite x) (squeezeSite (x+z)) g)

def actualPalmBulkDirectedSiteSquare (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (z x:Site):ℝ:=
  if x=0 ∨ x= -z then 0 else
    actualBulkSpectatorDirectedSquare ρ s (actualSiteSpectatorCoefficients
      ((V.erase (squeezeSite x)).erase (squeezeSite (x+z))) (squeezeSite x) (squeezeSite (x+z)) g)

theorem actualPalmBulkSitePairExact (ρ s:ℝ) (hs:0<s) (hχ:s^2=ρ*(1-ρ)) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z≠0) (x:Site):
    2*actualPalmBulkDirectedSitePair ρ s V g z x=
      (actualPalmBulkDirectedSiteMean ρ s V (actualCylinderSquaredCoefficient ρ s V g) z x).re-
      actualPalmBulkDirectedSiteSquare ρ s V g z x:=by
  unfold actualPalmBulkDirectedSitePair actualPalmBulkDirectedSiteSquare actualPalmBulkDirectedSiteMean
  split_ifs with h
  · simp
  · have hx:x≠0:=fun h'=>h (Or.inl h')
    have hy:x+z≠0:=fun h'=>h (Or.inr (eq_neg_of_add_eq_zero_left h'))
    have hab:squeezeSite x≠squeezeSite (x+z):=by
      intro he
      have he':x=x+z:=by
        simpa [unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] using congrArg unSqueezeSite he
      exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
    exact actualBulkSpectatorDirectedPairExact ρ s hs hχ V _ _ hab g hG

def actualPalmBulkAffectedSites (V:Finset Site) (z:Site):Finset Site:=
  V.image unSqueezeSite ∪ (V.image unSqueezeSite).map (Equiv.subRight z).toEmbedding

theorem actualPalmBulkOutsideAffected (V:Finset Site) (z x:Site) (hx:x≠0) (hy:x+z≠0)
    (h:x∉actualPalmBulkAffectedSites V z):squeezeSite x∉V∧squeezeSite (x+z)∉V:=by
  constructor
  · intro he
    apply h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨squeezeSite x,he,unSqueeze_squeeze x hx⟩)
  · intro he
    apply h
    apply Finset.mem_union_right
    refine Finset.mem_map.mpr ⟨x+z,Finset.mem_image.mpr ⟨squeezeSite (x+z),he,unSqueeze_squeeze (x+z) hy⟩,?_⟩
    simp

theorem actualBulkSpectatorOutsideValue (ρ s:ℝ) (V:Finset Site) (a b:Site) (hab:a≠b) (ha:a∉V) (hb:b∉V)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (m:({z:Site//z∈(V.erase a).erase b})→Bool) (v w:Bool):
    actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients ((V.erase a).erase b) a b g) m) v w=
      actualBulkComplexBasisExpansion ρ s (actualSpectatorSlice ρ s (actualSiteSpectatorCoefficients ((V.erase a).erase b) a b g) m) w v:=by
  rw [←actualBulkSpectatorPhysicalEval ρ s V a b hab g hG m v w,←actualBulkSpectatorPhysicalEval ρ s V a b hab g hG m w v]
  apply actualCylinderEvalSupportCongr
  intro x hx
  have hax:x≠a:=fun h=>ha (h ▸ hx)
  have hbx:x≠b:=fun h=>hb (h ▸ hx)
  simp [actualBulkSpectatorConfig,hax,hbx]

theorem actualPalmBulkSiteSupport (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (z:Site) (hz:z≠0) (x:Site) (hx:x∉actualPalmBulkAffectedSites V z):
    actualPalmBulkDirectedSitePair ρ s V g z x=0∧actualPalmBulkDirectedSiteSquare ρ s V g z x=0∧
      actualPalmBulkDirectedSiteMean ρ s V g z x=0:=by
  unfold actualPalmBulkDirectedSitePair actualPalmBulkDirectedSiteSquare actualPalmBulkDirectedSiteMean
  split_ifs with h
  · simp
  · have hx0:x≠0:=fun h'=>h (Or.inl h')
    have hy:x+z≠0:=fun h'=>h (Or.inr (eq_neg_of_add_eq_zero_left h'))
    have hab:squeezeSite x≠squeezeSite (x+z):=by
      intro he
      have he':x=x+z:=by simpa [unSqueeze_squeeze x hx0,unSqueeze_squeeze (x+z) hy] using congrArg unSqueezeSite he
      exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
    obtain ⟨ha,hb⟩:=actualPalmBulkOutsideAffected V z x hx0 hy hx
    unfold actualBulkSpectatorDirectedPair actualBulkSpectatorDirectedSquare actualBulkSpectatorDirectedMean
      actualBulkLocalDirectedPair actualBulkLocalDirectedSquare actualBulkLocalDirectedMean
    simp_rw [actualBulkSpectatorOutsideValue ρ s V _ _ hab ha hb g hG]
    simp

#print axioms actualPalmBulkSitePairExact
#print axioms actualPalmBulkSiteSupport
end
end ASEPTwoPin
