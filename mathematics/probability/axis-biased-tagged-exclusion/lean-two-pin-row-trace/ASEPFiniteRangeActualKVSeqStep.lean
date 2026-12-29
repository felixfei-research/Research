import ASEPFiniteRangeActualKVSeqData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

def asepFiniteRangeRateCoreEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D) (f:asepFiniteRangeCommonCylinderCore):ℝ:=
  actualPalmGraphEnergy (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p.rate p.nonneg p.positive f).1

def asepFiniteRangeRateCoreGradient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D):asepFiniteRangeCommonCylinderCore→ₗ[ℂ] ASEPFiniteRangeArrowL2 D:=
  asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p.rate p.nonneg p.positive

def asepFiniteRangeRateCoreGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:ASEPFiniteRangePositiveRate D):asepFiniteRangeCommonCylinderCore→ₗ[ℂ] GlobalCloudL2:=
  asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p.rate p.nonneg p.positive

theorem asepFiniteRangeActualKVSeqStep (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (hD':∀z∈D.image (fun z=>-z),z≠0) (p q r t:ASEPFiniteRangePositiveRate D)
    (δ C K L:ℝ) (hC:0≤C) (hK:0≤K) (hL:0≤L) (hδ:‖(δ:ℂ)‖*2*L<1)
    (hRate:t.rate=fun z=>p.rate z+δ*(q.rate z-r.rate z))
    (hcomp:∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤C^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD t f)
    (hcomp':∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD t f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD q-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        L*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD p v‖)
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (H:ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' p lam hlam):
    ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD hD' t lam hlam:=by
  obtain ⟨A₀,hA₀,hmass,hlim⟩:=H
  obtain ⟨S,hS⟩:=asepFiniteRangeTrueEnergyEquiv ρ hρ hρ1 D D hD hD t.rate p.rate t.nonneg p.nonneg t.positive p.positive C K hC hK hcomp hcomp'
  obtain ⟨B,hB⟩:=asepFiniteRangeActualSectorDifferenceFactor ρ hρ hρ1 D hD p.rate q.rate r.rate p.nonneg q.nonneg r.nonneg
    p.positive q.positive r.positive L hL hsector
  have hbound:=asepFiniteRangeActualSectorNormBound ρ hρ hρ1 D hD p.rate q.rate r.rate p.nonneg q.nonneg r.nonneg
    p.positive q.positive r.positive L hL hsector B hB
  have hδ':‖(δ:ℂ)‖*2*‖B‖<1:=(mul_le_mul_of_nonneg_left hbound (by positivity)).trans_lt hδ
  apply asepFiniteRangeActualKVSeqDataOfPointwise ρ hρ hρ1 D hD hD' t lam hlam
  exact asepFiniteRangeActualFullDualKVStep ρ hρ hρ1 D hD p.rate q.rate r.rate t.rate p.nonneg q.nonneg r.nonneg t.nonneg
    p.positive q.positive r.positive t.positive hD' q.reflectedPositive r.reflectedPositive S hS B hB p.reflectedPositive
    t.reflectedPositive δ hRate hδ' lam hlam A₀ hA₀ hmass hlim

#print axioms asepFiniteRangeActualKVSeqStep
end
end ASEPTwoPin
