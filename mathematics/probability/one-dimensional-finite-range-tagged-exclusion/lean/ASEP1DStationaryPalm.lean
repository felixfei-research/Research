import ASEP1DPhysicalBulk
import ASEPFiniteRangeMarkedEnvironmentKernel
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def lineEmbedding : ℤ ↪ Site := ⟨lineSite,lineSite_injective⟩
def embeddedSupport (S:Finset ℤ):Finset Site:=S.map lineEmbedding
def embeddedRate (p:ℤ→ℝ) (z:Site):ℝ:=if z.2=0 then p z.1 else 0
theorem embeddedRate_nonneg (p:ℤ→ℝ) (hp:∀z,0≤p z):∀z,0≤embeddedRate p z:=by
  intro z;unfold embeddedRate;split_ifs <;> simp [hp]
theorem embeddedRate_line (p:ℤ→ℝ) (z:ℤ):embeddedRate p (lineSite z)=p z:=by simp [embeddedRate,lineSite]
theorem embeddedSupport_nonzero (S:Finset ℤ) (hS:0∉S):∀z∈embeddedSupport S,z≠0:=by
  intro z hz
  obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hz
  intro he
  apply hS
  have hx0:x=0:=congrArg Prod.fst he
  simpa [hx0] using hx
theorem embeddedSupport_total (S:Finset ℤ) (p:ℤ→ℝ):
    ∑z∈embeddedSupport S,embeddedRate p z=∑z∈S,p z:=by
  rw [embeddedSupport,Finset.sum_map]
  exact Finset.sum_congr rfl (fun x _=>embeddedRate_line p x)
def palmMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure (ℤ→Bool):=
  Measure.map lineConfig (actualPalmBernoulliMeasure ρ hρ hρ1)
instance palmMeasure_probability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):IsProbabilityMeasure (palmMeasure ρ hρ hρ1):=by
  letI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  unfold palmMeasure
  exact Measure.isProbabilityMeasure_map lineConfig_measurable.aemeasurable
def pathLaw (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):Measure (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=
  asepFiniteRangeMarkedRealTimeMeasure (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)
def envAt (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s:NNReal):ℤ→Bool:=
  lineConfig (asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a s)
theorem envAt_measurable (S:Finset ℤ) (s:NNReal):Measurable (fun a=>envAt S a s):=
  lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationMeasurable (embeddedSupport S) s)
theorem envAt_stationary (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (s:NNReal):
    Measure.map (fun a=>envAt S a s) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
  unfold pathLaw palmMeasure
  change Measure.map (lineConfig ∘ fun a=>asepFiniteRangeMarkedEnvRegularization (embeddedSupport S) a s) _=_
  rw [←Measure.map_map lineConfig_measurable (asepFiniteRangeMarkedEnvRegularizationMeasurable (embeddedSupport S) s)]
  rw [asepFiniteRangeMarkedEnvRegularizedStationary ρ hρ hρ1 (embeddedSupport S) (embeddedSupport_nonzero S hS) (embeddedRate p) (embeddedRate_nonneg p hp) s]
#print axioms embeddedRate_nonneg
#print axioms embeddedRate_line
#print axioms embeddedSupport_nonzero
#print axioms embeddedSupport_total
#print axioms palmMeasure_probability
#print axioms envAt_measurable
#print axioms envAt_stationary
end
end ASEP1D
