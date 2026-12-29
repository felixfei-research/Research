import ASEPFiniteRangeCycleTrueSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCoreDirectionalPair (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:Site):
    asepFiniteRangeCommonCylinderCore→asepFiniteRangeCommonCylinderCore→ℂ:=
  if hz:z≠0 then fun u v=>inner ℂ v.1
    (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 {z} (by simpa using hz) (fun _=>1)
      (fun _=>zero_le_one) (by simp) u) else 0

theorem asepFiniteRangeCoreDirectionalPairZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    asepFiniteRangeCoreDirectionalPair ρ hρ hρ1 0=0:=by simp [asepFiniteRangeCoreDirectionalPair]

theorem asepFiniteRangeCoreDirectionalPairExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (z:Site) (hz:z≠0)
    (u v:asepFiniteRangeCommonCylinderCore) (V:Finset Site)
    (hu:∀B,¬B⊆V→u.1 B=0) (hv:∀B,¬B⊆V→v.1 B=0):
    asepFiniteRangeCoreDirectionalPair ρ hρ hρ1 z u v=
      inner ℂ (actualPalmCylinderLp V v.1 hv) (asepFiniteRangeCylinderGeneratorLp ρ {z} (fun _=>1) V u.1 hu):=by
  unfold asepFiniteRangeCoreDirectionalPair
  rw [dif_pos hz,asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 {z} _ _ _ _ u V hu]
  congr 1

theorem asepFiniteRangeCoreEnergySqrtGradient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0)
    (p:ASEPFiniteRangePositiveRate S) (u:asepFiniteRangeCommonCylinderCore) (V:Finset Site) (hu:∀B,¬B⊆V→u.1 B=0):
    Real.sqrt (asepFiniteRangeTrueCylinderPhysicalEnergy ρ S p.rate V u.1 hu)=‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p u‖:=by
  rw [←asepFiniteRangeRateCoreEnergyCylinderExact ρ hρ hρ1 S hS p u V hu,←asepFiniteRangeRateCoreGradientEnergy,Real.sqrt_sq (norm_nonneg _)]

theorem asepFiniteRangeCoreCycleSector {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι) (hne:∀i,v i≠v (e i))
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset Site) (hS:∀z∈S,z≠0) (p:ASEPFiniteRangePositiveRate S)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p.rate z}:Set Site)=⊤):
    ∃C:ℝ,0≤C∧∀u v':asepFiniteRangeCommonCylinderCore,
    ‖∑i,asepFiniteRangeCoreDirectionalPair ρ hρ hρ1 (v (e i)-v i) u v'‖≤
      C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 S hS p v'‖:=by
  obtain ⟨C,hC,H⟩:=asepFiniteRangeCycleTrueCylinderSector v e hne ρ hρ hρ1 S hS p.rate p.nonneg p.positive hgen
  refine ⟨C,hC,fun u v'=>?_⟩
  obtain ⟨U,hU⟩:=u.property
  obtain ⟨V,hV⟩:=v'.property
  let W:=U∪V
  have hu:∀B,¬B⊆W→u.1 B=0:=fun B h=>hU B (fun H=>h (H.trans Finset.subset_union_left))
  have hv:∀B,¬B⊆W→v'.1 B=0:=fun B h=>hV B (fun H=>h (H.trans Finset.subset_union_right))
  have H0:=H W v'.1 u.1 hv hu
  rw [asepFiniteRangeCoreEnergySqrtGradient ρ hρ hρ1 S hS p v' W hv,
    asepFiniteRangeCoreEnergySqrtGradient ρ hρ hρ1 S hS p u W hu] at H0
  rw [Finset.sum_congr rfl (fun i _=>asepFiniteRangeCoreDirectionalPairExact ρ hρ hρ1 _ (sub_ne_zero.mpr (hne i).symm) u v' W hu hv)]
  simpa [mul_comm,mul_left_comm,mul_assoc] using H0

#print axioms asepFiniteRangeCoreDirectionalPairExact
#print axioms asepFiniteRangeCoreEnergySqrtGradient
#print axioms asepFiniteRangeCoreCycleSector
end
end ASEPTwoPin
