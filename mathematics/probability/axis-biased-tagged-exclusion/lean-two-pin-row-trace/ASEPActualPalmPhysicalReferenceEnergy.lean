import ASEPActualPalmPhysicalBulkFullEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmBondSumCloudDisintegration (g:Finset Site→ℂ) (a b:Site):
    (∑'n:ℕ,actualBondEnergy n g a b)=∑'B:Finset Site,ENNReal.ofReal (‖g (swapSet a b B)-g B‖^2):=by
  unfold actualBondEnergy
  rw [ENNReal.tsum_comm]
  apply tsum_congr;intro B
  rw [show (fun n:ℕ=>if B.card=n then ENNReal.ofReal (‖g B-g (swapSet a b B)‖^2) else 0)=
      (fun n:ℕ=>if n=B.card then ENNReal.ofReal (‖g B-g (swapSet a b B)‖^2) else 0) from funext (fun n=>by by_cases h:n=B.card <;> simp [h,eq_comm])]
  rw [tsum_ite_eq,norm_sub_rev]

theorem actualPalmPhysicalBulkEnergyDirection (p:Fin 4→ℝ) (hp:∀i,0≤p i) (g:Finset Site→ℂ):
    (∑'e:Fin 4×Site×Finset Site,actualPalmPhysicalBulkTerm p g e.1 e.2.1 e.2.2)=
      ∑i:Fin 4,ENNReal.ofReal (p i)*actualPalmDirectionBondSum (actualPalmNearestDirection i) g:=by
  rw [ENNReal.tsum_prod (f:=fun (i:Fin 4) (e:Site×Finset Site)=>actualPalmPhysicalBulkTerm p g i e.1 e.2),tsum_fintype]
  apply Finset.sum_congr rfl;intro i _
  rw [ENNReal.tsum_prod (f:=fun (x:Site) (B:Finset Site)=>actualPalmPhysicalBulkTerm p g i x B)]
  unfold actualPalmDirectionBondSum
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr;intro x
  unfold actualPalmPhysicalBulkTerm actualPalmNearestDirection
  have he:x+actualPalmDirection (actualNearestTagKind i)=0↔x= -actualPalmDirection (actualNearestTagKind i):=
    ⟨eq_neg_of_add_eq_zero_left,fun h=>by simp [h]⟩
  simp only [he]
  split_ifs
  · simp
  · simp_rw [ENNReal.ofReal_mul (hp i)]
    rw [ENNReal.tsum_mul_left,actualPalmBondSumCloudDisintegration]

theorem actualPalmClosedGraphReferenceEnergyBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    min (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8)) *
      (∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n)) ≤
        500*ENNReal.ofReal (-(inner ℂ a.1 a.2).re):=by
  let rx:=ENNReal.ofReal ((p 0+p 1)/8)
  let ry:=ENNReal.ofReal ((p 2+p 3)/8)
  let E:=∑'n:ℕ,actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n (actualCloudDegreeRestriction a.1 n)
  have hb:=actualPalmClosedGraphBulkFullEnergyBound ρ hρ hρ1 p hp hpos a ha
  rw [actualPalmPhysicalBulkEnergyDirection p hp a.1] at hb
  have hE:4*E≤ENNReal.ofReal (-8*(inner ℂ a.1 a.2).re):=by
    unfold E rx ry
    rw [actualPalmWeightedSqueezedRateSum p hp a.1,Finset.mul_sum]
    convert hb using 1
    apply Finset.sum_congr rfl;intro i _
    rw [←mul_assoc,←show ENNReal.ofReal (4:ℝ)=4 by norm_num,
      ←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1;ring
  have hE2:E≤2*ENNReal.ofReal (-(inner ℂ a.1 a.2).re):=by
    calc
      E=(1/4:ℝ≥0∞)*(4*E):=by rw [one_div,←mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
      _≤(1/4:ℝ≥0∞)*ENNReal.ofReal (-8*(inner ℂ a.1 a.2).re):=mul_le_mul_left' hE _
      _=2*ENNReal.ofReal (-(inner ℂ a.1 a.2).re):=by
        rw [show -8*(inner ℂ a.1 a.2).re=8*(-(inner ℂ a.1 a.2).re) by ring,
          ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ))]
        rw [one_div,←mul_assoc,show ENNReal.ofReal (8:ℝ)=8 by norm_num,show (4:ℝ≥0∞)⁻¹*8=2 by
          rw [show (8:ℝ≥0∞)=4*2 by norm_num,←mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]]
  have hcomp:min rx ry*(∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction a.1 n))≤250*E:=by
    unfold E
    rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    exact (actualNearestSymmetricCoefficientEnergy rx ry n _).1
  exact hcomp.trans ((mul_le_mul_left' hE2 (250:ℝ≥0∞)).trans_eq (by norm_num [←mul_assoc]))

#print axioms actualPalmClosedGraphReferenceEnergyBound
end
end ASEPTwoPin
