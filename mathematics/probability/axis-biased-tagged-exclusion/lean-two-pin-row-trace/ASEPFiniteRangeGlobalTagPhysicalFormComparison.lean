import ASEPFiniteRangePalmPhysicalEnergyLocalNorms
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeTagSymSupportLocalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (z:Site)
    (hz:z∈asepFiniteRangeSymPositiveSupport S p):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      asepFiniteRangeCylinderTagNorm ρ V g hG z≤C*Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG):=by
  rcases hz with ⟨hz,hzp⟩|⟨hz,hzp⟩
  · exact ⟨Real.sqrt (1/p z),Real.sqrt_nonneg _,asepFiniteRangeTagPositiveLocalEnergy ρ hρ hρ1 S hS p hp z hz hzp⟩
  · refine ⟨Real.sqrt (1/p (-z)),Real.sqrt_nonneg _,fun V g hG=>?_⟩
    rw [←asepFiniteRangeTagReverseEnergy ρ hρ hρ1 V g hG z (by simpa using hS (-z) hz)]
    exact asepFiniteRangeTagPositiveLocalEnergy ρ hρ hρ1 S hS p hp (-z) hz hzp V g hG

theorem asepFiniteRangeTagAnyDirectionLocalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤) (z:Site):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      asepFiniteRangeCylinderTagNorm ρ V g hG z≤C*Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG):=by
  let A:=asepFiniteRangeSymPositiveSupport S p
  have hA:∀z:Site,-z∈A↔z∈A:=by intro z;simp [A,asepFiniteRangeSymPositiveSupport,or_comm]
  have hgen':AddSubgroup.closure A=⊤:=by
    apply top_unique
    rw [←hgen]
    exact AddSubgroup.closure_mono (fun x hx=>Or.inl hx)
  have h0:0∉A:=by
    intro H
    have H':(0:Site)∈S∧0<p 0:=by simpa [A,asepFiniteRangeSymPositiveSupport] using H
    exact hS 0 H'.1 rfl
  have H:=asepFiniteRangeCayleyConnected A hA hgen' 0 z
  induction H with
  | refl=>
    refine ⟨0,le_rfl,fun V g hG=>?_⟩
    rw [asepFiniteRangeTagZeroEnergy,zero_mul]
  | @tail b c _ hb ih=>
    let t:=c-b
    have ht:t∈A:=hb
    have ht0:t≠0:=fun h=>h0 (h ▸ ht)
    have hc:b+t=c:=by dsimp [t];abel
    obtain ⟨K,hK,HK⟩:=asepFiniteRangeTagSymSupportLocalEnergy ρ hρ hρ1 S hS p hp t ht
    by_cases hb0:b=0
    · have he:t=c:=by simp [t,hb0]
      rw [he] at HK
      exact ⟨K,hK,HK⟩
    by_cases hc0:c=0
    · exact ⟨0,le_rfl,fun V g hG=>by simp [hc0,asepFiniteRangeTagZeroEnergy]⟩
    obtain ⟨C,hC,HC⟩:=ih
    obtain ⟨J1,hJ1,H1⟩:=asepFiniteRangePuncturedLocalSwapEnergy ρ hρ hρ1 S hS p hp hpos hgen b c hb0 hc0
    obtain ⟨J2,hJ2,H2⟩:=asepFiniteRangePuncturedLocalSwapEnergy ρ hρ hρ1 S hS p hp hpos hgen (-b) t (neg_ne_zero.mpr hb0) ht0
    obtain ⟨J3,hJ3,H3⟩:=asepFiniteRangePuncturedLocalSwapEnergy ρ hρ hρ1 S hS p hp hpos hgen (-c) (-t) (neg_ne_zero.mpr hc0) (neg_ne_zero.mpr ht0)
    refine ⟨J1+C+J2+K+J3,by positivity,fun V g hG=>?_⟩
    let E:=Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG)
    have Hhop:=asepFiniteRangeTagTwoHopEnergy ρ hρ hρ1 V g hG b t hb0 ht0 (by rw [hc];exact hc0)
    dsimp only at Hhop
    rw [hc] at Hhop
    change asepFiniteRangeCylinderTagNorm ρ V g hG c≤(J1+C+J2+K+J3)*E
    apply Hhop.trans
    calc
      _≤J1*E+C*E+J2*E+K*E+J3*E:=
        add_le_add (add_le_add (add_le_add (add_le_add (H1 V g hG) (HC V g hG)) (H2 V g hG)) (HK V g hG)) (H3 V g hG)
      _=_:=by ring

theorem asepFiniteRangeGlobalTagPhysicalFormComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S D:Finset Site) (hS:∀z∈S,z≠0) (p q:Site→ℝ) (hp:∀z,0≤p z) (hq:∀z,0≤q z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    ∃C:ℝ,0≤C∧∀(V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0),
      ∑z∈D,q z*asepFiniteRangeCylinderTagNorm ρ V g hG z^2≤C*asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p V g hG:=by
  choose K hK HK using fun z=>asepFiniteRangeTagAnyDirectionLocalEnergy ρ hρ hρ1 S hS p hp hpos hgen z
  refine ⟨∑z∈D,q z*(K z)^2,Finset.sum_nonneg (fun z _=>mul_nonneg (hq z) (sq_nonneg _)),fun V g hG=>?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hq z)
  have H:=pow_le_pow_left₀ (norm_nonneg _) (HK z V g hG) 2
  rwa [mul_pow,Real.sq_sqrt (asepFiniteRangeTrueCylinderPhysicalEnergyNonneg ρ hρ hρ1 S hS p hp V g hG)] at H

#print axioms asepFiniteRangeTagSymSupportLocalEnergy
#print axioms asepFiniteRangeTagAnyDirectionLocalEnergy
#print axioms asepFiniteRangeGlobalTagPhysicalFormComparison
end
end ASEPTwoPin
