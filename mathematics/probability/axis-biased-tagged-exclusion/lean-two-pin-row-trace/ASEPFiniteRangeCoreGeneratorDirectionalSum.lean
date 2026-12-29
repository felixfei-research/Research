import ASEPFiniteRangeCoreNeutralSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCylinderDirectionalLpSum (ρ:ℝ) (D:Finset Site) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    asepFiniteRangeCylinderGeneratorLp ρ D p V g hg=
      ∑z∈D,(p z:ℂ) • asepFiniteRangeCylinderGeneratorLp ρ {z} (fun _=>1) V g hg:=by
  apply lp.ext
  funext B
  change asepFiniteRangeCylinderGenerator ρ D p V g B=_
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  unfold asepFiniteRangeCylinderGenerator
  apply Finset.sum_congr rfl
  intro z hz
  change _=(p z:ℂ)*asepFiniteRangeCylinderGenerator ρ {z} (fun _=>1) V g B
  simp [asepFiniteRangeCylinderGenerator]

theorem asepFiniteRangeCoreGeneratorDirectionalPairSum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:ASEPFiniteRangePositiveRate D) (u v:asepFiniteRangeCommonCylinderCore):
    inner ℂ v.1 (asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD p u)=
      ∑z∈D,(p.rate z:ℂ)*asepFiniteRangeCoreDirectionalPair ρ hρ hρ1 z u v:=by
  obtain ⟨U,hU⟩:=u.property
  obtain ⟨V,hV⟩:=v.property
  let W:=U∪V
  have hu:∀B,¬B⊆W→u.1 B=0:=fun B h=>hU B (fun H=>h (H.trans Finset.subset_union_left))
  have hv:∀B,¬B⊆W→v.1 B=0:=fun B h=>hV B (fun H=>h (H.trans Finset.subset_union_right))
  unfold asepFiniteRangeRateCoreGenerator
  rw [asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD p.rate p.nonneg p.positive u W hu,
    asepFiniteRangeCylinderDirectionalLpSum,inner_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [inner_smul_right,asepFiniteRangeCoreDirectionalPairExact ρ hρ hρ1 z (hD z hz) u v W hu hv]
  rfl

theorem asepFiniteRangeActualNeutralGeneratorDifferenceSector (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D S:Finset Site) (hD:∀z∈D,z≠0) (hS:∀z∈S,z≠0) (p:ASEPFiniteRangePositiveRate S) (q r:ASEPFiniteRangePositiveRate D)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p.rate z}:Set Site)=⊤)
    (hx:∑a∈D,(q.rate a-r.rate a)*(a.1:ℝ)=0) (hy:∑a∈D,(q.rate a-r.rate a)*(a.2:ℝ)=0):
    ∃C:ℝ,0≤C∧∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD q-
        asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
      C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p v‖:=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeCoreNeutralSector ρ hρ hρ1 S hS p hgen D (fun z=>q.rate z-r.rate z) hx hy
  refine ⟨C,hC,fun u v=>?_⟩
  have H0:=H u v
  rw [←inner_conj_symm]
  change ‖star (inner ℂ v.1 ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD q-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u))‖≤_
  rw [norm_star]
  change ‖inner ℂ v.1 ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD q) u-
    (asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u)‖≤_
  rw [inner_sub_right,asepFiniteRangeCoreGeneratorDirectionalPairSum,asepFiniteRangeCoreGeneratorDirectionalPairSum,
    ←Finset.sum_sub_distrib]
  simpa only [Complex.ofReal_sub,sub_mul] using H0

#print axioms asepFiniteRangeCylinderDirectionalLpSum
#print axioms asepFiniteRangeCoreGeneratorDirectionalPairSum
#print axioms asepFiniteRangeActualNeutralGeneratorDifferenceSector
end
end ASEPTwoPin
