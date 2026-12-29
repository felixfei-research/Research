import ASEPFiniteRangeBulkSwapPhysicalEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCylinderBulkArrowLeSwapMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site):
    ENNReal.ofReal (∑x∈actualPalmBulkAffectedSites V z,asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x)≤
      asepFiniteRangeBulkSwapDirectionMass (actualPalmCylinderLp V g hG) z:=by
  rw [ENNReal.ofReal_sum_of_nonneg (f:=asepFiniteRangeCylinderBulkArrowMass ρ V g hG z) (fun x _=>sq_nonneg _)]
  have H:(∑'x:Site,ENNReal.ofReal (asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x))=∑x∈actualPalmBulkAffectedSites V z,ENNReal.ofReal (asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x):=by
    apply tsum_eq_sum
    intro x hx
    rw [asepFiniteRangeCylinderBulkArrowOutside ρ V g hG z x hx,ENNReal.ofReal_zero]
  rw [←H]
  unfold asepFiniteRangeBulkSwapDirectionMass
  apply ENNReal.tsum_le_tsum
  intro x
  unfold asepFiniteRangeBulkSwapMassTerm
  by_cases h:x≠0∧x+z≠0
  · rw [if_pos h]
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (norm_nonneg _) (asepFiniteRangePhysicalArrowSwapContraction ρ hρ hρ1 V g hG z x) 2
  · rw [if_neg h]
    have hx:x=0∨x=-z:=by
      by_cases hx:x=0
      · exact Or.inl hx
      · exact Or.inr (eq_neg_of_add_eq_zero_left (by exact not_not.mp (fun h'=>h ⟨hx,h'⟩)))
    have h0:actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V z x g hG)=0:=by
      apply lp.ext
      funext B
      change actualPalmBulkSiteOperator ρ z x g B=0
      simp [actualPalmBulkSiteOperator,hx]
    unfold asepFiniteRangeCylinderBulkArrowMass
    rw [h0,norm_zero,zero_pow (by decide),ENNReal.ofReal_zero]

theorem asepFiniteRangeGlobalBulkPhysicalFormComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S D:Finset Site) (hS:∀z∈S,z≠0) (p q:Site→ℝ) (hp:∀z,0≤p z) (hq:∀z,0≤q z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      ∑z∈D,q z*(∑x∈actualPalmBulkAffectedSites V z,asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x)≤
        C*(-2*(inner ℂ (actualPalmCylinderLp V g hG) (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re):=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeBulkSwapSupportPhysicalEnergy ρ hρ hρ1 S hS p hp
  choose K hK HK using fun z=>asepFiniteRangeGeneratingBulkSwapDirectionComparison S hS p hp hpos hgen z
  refine ⟨∑z∈D,q z*(K z*C),Finset.sum_nonneg (fun z _=>mul_nonneg (hq z) (mul_nonneg (hK z) hC)),fun V g hG=>?_⟩
  let f:=actualPalmCylinderLp V g hG
  let E:ℝ:=-2*(inner ℂ f (asepFiniteRangeCylinderGeneratorLp ρ S p V g hG)).re
  have hE:0≤E:=by
    have H0:=asepFiniteRangeActualPhysicalArrowEnergyExact ρ hρ hρ1 S hS p hp V g hG (fun i=>actualPalmBulkAffectedSites V i) (fun _ _=>Finset.Subset.refl _)
    change _=E at H0
    rw [←H0]
    exact Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun x _=>sq_nonneg _) (sq_nonneg _))
  have HD(z:Site):∑x∈actualPalmBulkAffectedSites V z,asepFiniteRangeCylinderBulkArrowMass ρ V g hG z x≤K z*C*E:=by
    have H0:=asepFiniteRangeCylinderBulkArrowLeSwapMass ρ hρ hρ1 V g hG z
    have H1:asepFiniteRangeBulkSwapDirectionMass f z≤ENNReal.ofReal (K z)*asepFiniteRangeBulkSwapSupportMass (asepFiniteRangeSymPositiveSupport S p) f:=HK z f
    have H2:asepFiniteRangeBulkSwapSupportMass (asepFiniteRangeSymPositiveSupport S p) f≤ENNReal.ofReal C*ENNReal.ofReal E:=H V g hG
    have H3:=H0.trans (H1.trans (mul_le_mul_left' H2 _))
    rw [←mul_assoc,←ENNReal.ofReal_mul (hK z),←ENNReal.ofReal_mul (mul_nonneg (hK z) hC)] at H3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (hK z) hC) hE)).mp H3
  change _≤(∑z∈D,q z*(K z*C))*E
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun z _=>by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (HD z) (hq z)

#print axioms asepFiniteRangeCylinderBulkArrowLeSwapMass
#print axioms asepFiniteRangeGlobalBulkPhysicalFormComparison
end
end ASEPTwoPin
