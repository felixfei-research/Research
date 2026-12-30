import ASEP1DRelativeBulkWeightedExpectation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRelativeBulkWeightedPartition_expectation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→NNReal→ℝ)
    (hg:∀v,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) v) (fun a=>g a v))
    (C:ℝ) (hgC:∀a v,|g a v|≤C) (n:ℕ):
    (∫a in B,actualRelativeBulkWeightedPartition S b w a s t (g a) n ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,weightedRatePartition s t n (g a) (actualRelativeBulkRateAt S p b w a) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let D:=embeddedSupport S
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  have hI1:∀i,Integrable (fun a=>g a (τ i)*actualRelativeBulkCount S b w a (τ i) (τ (i+1))) μ:=by
    intro i
    exact (actualRelativeBulkCount_integrable S hS ρ hρ hρ1 p hp hpos b w hb hw _ _ (hτ (Nat.le_succ i))).bdd_mul'
      ((hg (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE D (τ i))).aestronglyMeasurable
      (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a (τ i))
  have hI2:∀i,Integrable (fun a=>g a (τ i)*actualRelativeBulkRateIntegral S p b w a (τ i) (τ (i+1))) μ:=by
    intro i
    exact (actualRelativeBulkRateIntegral_integrable S ρ hρ hρ1 p hp b w _ _ (hτ (Nat.le_succ i))).bdd_mul'
      ((hg (τ i)).mono (asepFiniteRangeMarkedNaturalPastLE D (τ i))).aestronglyMeasurable
      (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using hgC a (τ i))
  unfold actualRelativeBulkWeightedPartition weightedRatePartition
  change (∫a in B,∑i∈Finset.range (n+1),g a (τ i)*actualRelativeBulkCount S b w a (τ i) (τ (i+1)) ∂μ)=
    ∫a in B,∑i∈Finset.range (n+1),g a (τ i)*actualRelativeBulkRateIntegral S p b w a (τ i) (τ (i+1)) ∂μ
  rw [integral_finset_sum _ (fun i hi=>(hI1 i).integrableOn),integral_finset_sum _ (fun i hi=>(hI2 i).integrableOn)]
  apply Finset.sum_congr rfl;intro i hi
  have hs:s≤τ i:=h0 ▸ hτ (Nat.zero_le i)
  exact actualRelativeBulkWeightedStep_expectation S hS ρ hρ hρ1 p hp hpos b w hb hw _ _ (hτ (Nat.le_succ i)) B
    ((asepFiniteRangeMarkedNaturalPastMono D hs) B hB) (fun a=>g a (τ i)) (hg (τ i)) C (fun a=>hgC a (τ i))
#print axioms actualRelativeBulkWeightedPartition_expectation
end
end ASEP1D
