import ASEP1DLeftReadyStratumBounds
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem finiteOccupiedMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ):
    palmMeasure ρ hρ hρ1 {η|∀x∈S,η x=true}=ENNReal.ofReal (ρ^S.card):=by
  rw [show {η:ℤ→Bool|∀x∈S,η x=true}=finiteRestriction S ⁻¹' {fun _=>true} from by
    ext η;simp only [Set.mem_setOf_eq,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro h;funext x;exact h x x.2
    · intro h x hx;exact congrFun h ⟨x,hx⟩]
  rw [←Measure.map_apply (finiteRestriction_measurable S) (measurableSet_singleton _),finiteMarginal]
  simp [actualBernoulliProductWeight,actualBulkBernoulliWeight]
theorem rightFrontStratum_mass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (Q N R:ℕ):
    palmMeasure ρ hρ hρ1 (rightFrontStratum Q N R)≤ENNReal.ofReal (ρ^N):=by
  have H:(rightBlock 0 N).card=N:=by simp [rightBlock]
  have HH:=finiteOccupiedMass ρ hρ hρ1 (rightBlock 0 N)
  rw [H] at HH
  rw [←HH]
  apply measure_mono
  intro η hη x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hi':i<N:=Finset.mem_range.mp hi
  have E:=vacancyFrontNat_occupied R η ((i:ℤ)+1) (by positivity) (by have H:=hη.2;change vacancyFrontNat R η=N at H;rw [H];omega)
  have hX:(i:ℤ)+1≠0:=by omega
  rw [palmOccupation,if_neg hX,squeeze,if_pos (by omega),show (i:ℤ)+1-1=i by ring] at E
  change η (0+(i:ℤ))=true;simpa using E
theorem leftFrontStratum_mass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (Q N R:ℕ):
    palmMeasure ρ hρ hρ1 (leftFrontStratum Q N R)≤ENNReal.ofReal (ρ^N):=by
  have H:(leftBlock (-1) N).card=N:=by simp [leftBlock]
  have HH:=finiteOccupiedMass ρ hρ hρ1 (leftBlock (-1) N)
  rw [H] at HH
  rw [←HH]
  apply measure_mono
  intro η hη x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hi':i<N:=Finset.mem_range.mp hi
  have E:=vacancyFrontNat_occupied R (reflectConfig η) ((i:ℤ)+1) (by positivity) (by have H:=hη.2;change vacancyFrontNat R (reflectConfig η)=N at H;rw [H];omega)
  rw [reflectConfig_palm] at E
  have hE: -((i:ℤ)+1)≠0:=by omega
  rw [palmOccupation,if_neg hE,squeeze,if_neg (by omega)] at E
  change η (-1-(i:ℤ))=true
  convert E using 1 <;> ring
theorem largeGapStratum_mass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N:ℕ):
    palmMeasure ρ hρ hρ1 (largeGapStratum N)≤ENNReal.ofReal ((1-ρ)^N):=by
  have H:(rightBlock 0 N).card=N:=by simp [rightBlock]
  have HH:=finiteVacancyMass ρ hρ hρ1 (rightBlock 0 N)
  rw [H] at HH
  rw [←HH]
  apply measure_mono
  intro η hη x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  -- On exceptional configurations without any next particle, gapSequence defaults to 0.
  by_cases hN:N=0
  · have hi0:=Finset.mem_range.mp hi;omega
  · have hG:nextGap η 0=N:=hη
    have hn:hasNext η 0:=by by_contra! h;unfold nextGap at hG;rw [dif_neg h] at hG;omega
    have hi':i<nextGap η 0:=by rw [hG];exact Finset.mem_range.mp hi
    exact nextGap_min η 0 hn i hi'
#print axioms finiteOccupiedMass
#print axioms rightFrontStratum_mass
#print axioms leftFrontStratum_mass
#print axioms largeGapStratum_mass
end
end ASEP1D
