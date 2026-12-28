import ASEPActualPalmSymmetricCoefficientComparison
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1800000

def actualCloudDegreeRestriction (g:Finset Site→ℂ) (n:ℕ) (B:Finset Site):ℂ:=if B.card=n then g B else 0

theorem actualBondDegreeRestriction (g:Finset Site→ℂ) (n:ℕ) (a b:Site):
    actualBondEnergy n (actualCloudDegreeRestriction g n) a b=actualBondEnergy n g a b:=by
  unfold actualBondEnergy
  apply tsum_congr
  intro B
  split_ifs with h
  · simp [actualCloudDegreeRestriction,h,swapSet_card]
  · rfl

def actualPalmBulkRates (p:Fin 4→ℝ) (a b:Site):ℝ×ℝ:=
  if (unSqueezeSite a).1=(unSqueezeSite b).1 then (p 2,p 3) else (p 0,p 1)

def actualPalmBulkCylinderEnergy (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ≥0∞:=
  ∑' e:Site×Site,if squeezedNeighbor e.1 e.2 then
    ENNReal.ofReal ((1/2:ℝ)*actualBulkSpectatorForm ρ (Real.sqrt (ρ*(1-ρ)))
      (actualPalmBulkRates p e.1 e.2).1 (actualPalmBulkRates p e.1 e.2).2
      (actualSiteSpectatorCoefficients ((V.erase e.1).erase e.2) e.1 e.2 g)) else 0

theorem actualPalmBulkRateExact (p:Fin 4→ℝ) (a b:Site):
    ENNReal.ofReal (((actualPalmBulkRates p a b).1+(actualPalmBulkRates p a b).2)/8)=
      actualNearestSymmetricRate (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8)) a b:=by
  unfold actualPalmBulkRates actualNearestSymmetricRate
  split_ifs <;> rfl

theorem squeezedNeighbor_ne (a b:Site) (h:squeezedNeighbor a b):a≠b:=by
  intro he;subst b
  unfold squeezedNeighbor neighbor at h
  simp at h

theorem actualPalmBulkCylinderEnergyExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    actualPalmBulkCylinderEnergy ρ p V g=
      ∑'n:ℕ,actualWeightedSqueezedEnergy
        (actualNearestSymmetricRate (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8)))
        n (actualCloudDegreeRestriction g n):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le))
  let r:=actualNearestSymmetricRate (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))
  unfold actualPalmBulkCylinderEnergy actualWeightedSqueezedEnergy
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro e
  by_cases he:squeezedNeighbor e.1 e.2
  · simp only [he,if_true]
    let a:=e.1;let b:=e.2
    let S:=(V.erase a).erase b
    have hab:=squeezedNeighbor_ne a b he
    have ha:a∉S:=by unfold S; simp
    have hb:b∉S:=Finset.notMem_erase _ _
    have hV:V⊆insert a (insert b S):=by
      intro z hz
      by_cases za:z=a
      · simp [za]
      · by_cases zb:z=b
        · simp [zb]
        · simp [S,za,zb,hz]
    have hG':∀B,¬B⊆insert a (insert b S)→g B=0:=fun B h=>hG B (fun hh=>h (hh.trans hV))
    let pp:=(actualPalmBulkRates p a b).1
    let qq:=(actualPalmBulkRates p a b).2
    have hpp:0≤pp:=by unfold pp actualPalmBulkRates;split_ifs <;> exact hp _
    have hqq:0≤qq:=by unfold qq actualPalmBulkRates;split_ifs <;> exact hp _
    have hh:=actualBulkFiniteSupportDirichlet S a b hab ha hb g hG' ρ s pp qq hs hχ hpp hqq
    change ENNReal.ofReal ((1/2:ℝ)*actualBulkSpectatorForm ρ s pp qq (actualSiteSpectatorCoefficients S a b g))=
      ∑'n:ℕ,r a b*actualBondEnergy n (actualCloudDegreeRestriction g n) a b
    rw [ENNReal.ofReal_mul (by norm_num:0≤(1/2:ℝ)),hh,←mul_assoc,←ENNReal.ofReal_mul (by norm_num:0≤(1/2:ℝ))]
    rw [show (1/2:ℝ)*((pp+qq)/4)=(pp+qq)/8 by ring,actualPalmBulkRateExact]
    simp_rw [actualBondDegreeRestriction,ENNReal.tsum_mul_left]
    rfl
  · simp [he]

#print axioms actualPalmBulkCylinderEnergyExact
end
end ASEPTwoPin
