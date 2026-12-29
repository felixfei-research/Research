import ASEPFiniteRangeActualSectorNormBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

structure ASEPFiniteRangePositiveRate (D:Finset Site) where
  rate:Site→ℝ
  nonneg:∀i,0≤rate i
  positive:0<∑i∈D,rate i
  reflectedPositive:0<∑i∈D.image (fun z=>-z),rate (-i)

abbrev asepFiniteRangeRateEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D):=
  asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p.rate p.nonneg p.positive

def asepFiniteRangeRateDualResolvent (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p:ASEPFiniteRangePositiveRate D) (lam:ℝ) (hlam:0<lam):
    asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p→L[ℂ] (GlobalCloudL2×asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p):=
  asepFiniteRangeActualFullEnergyDualResolvent ρ hρ hρ1 D hD p.rate p.nonneg p.positive hD' p.reflectedPositive lam hlam

def ASEPFiniteRangeActualKVSeqData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p:ASEPFiniteRangePositiveRate D) (lam:ℕ→ℝ) (hlam:∀n,0<lam n):Prop:=
  ∃A₀:asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p→L[ℂ] (GlobalCloudL2×asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p),
    ‖A₀‖≤2∧(∀b,(A₀ b).1=0)∧
    ∀b,Tendsto (fun n=>asepFiniteRangeRateDualResolvent ρ hρ hρ1 D hD hD' p (lam n) (hlam n) b) atTop (𝓝 (A₀ b))

theorem asepFiniteRangeActualKVSeqDataOfPointwise (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p:ASEPFiniteRangePositiveRate D) (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (H:∀b:asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p,∃v:asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p,
      Tendsto (fun n=>asepFiniteRangeRateDualResolvent ρ hρ hρ1 D hD hD' p (lam n) (hlam n) b) atTop (𝓝 (0,v))):
    ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' p lam hlam:=by
  choose v hv using H
  obtain ⟨A₀,hA₀,hbound⟩:=asepStrongOperatorLimitCLM atTop
    (fun n=>asepFiniteRangeRateDualResolvent ρ hρ hρ1 D hD hD' p (lam n) (hlam n)) 2 (by norm_num)
    (Eventually.of_forall fun n=>asepFiniteRangeActualFullEnergyDualResolventBound ρ hρ hρ1 D hD p.rate p.nonneg p.positive hD' p.reflectedPositive (lam n) (hlam n))
    (fun b=>(0,v b)) hv
  exact ⟨A₀,hbound,fun b=>by rw [hA₀],fun b=>by rw [hA₀];exact hv b⟩

theorem asepFiniteRangeActualNearestKVSeqData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p:ASEPFiniteRangePositiveRate D)
    (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i) (hx:0<q 0+q 1) (hy:0<q 2+q 3)
    (hEq:(actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D p.rate).topologicalClosure)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (h0:Tendsto lam atTop (𝓝 0)):
    ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' p lam hlam:=
  asepFiniteRangeActualKVSeqDataOfPointwise ρ hρ hρ1 D hD hD' p lam hlam
    (asepFiniteRangeNearestBaseFullDualKV ρ hρ hρ1 p.rate q D p.nonneg hq hD p.positive hqpos hx hy hEq hD' p.reflectedPositive lam hlam h0)

#print axioms asepFiniteRangeActualKVSeqDataOfPointwise
#print axioms asepFiniteRangeActualNearestKVSeqData
end
end ASEPTwoPin
