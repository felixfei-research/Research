import ASEPActualPalmSqueezedDirectionSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmWeightedSqueezedDirectionSum (rx ry:ℝ≥0∞) (g:Finset Site→ℂ):
    (∑'n:ℕ,actualWeightedSqueezedEnergy (actualNearestSymmetricRate rx ry) n (actualCloudDegreeRestriction g n))=
      rx*actualPalmDirectionBondSum (1,0) g+rx*actualPalmDirectionBondSum (-1,0) g+
      ry*actualPalmDirectionBondSum (0,1) g+ry*actualPalmDirectionBondSum (0,-1) g:=by
  unfold actualWeightedSqueezedEnergy
  rw [ENNReal.tsum_comm]
  have he:(∑'p:Site×Site,∑'n:ℕ,if squeezedNeighbor p.1 p.2 then actualNearestSymmetricRate rx ry p.1 p.2*
      actualBondEnergy n (actualCloudDegreeRestriction g n) p.1 p.2 else 0)=
      ∑'p:Site×Site,if squeezedNeighbor p.1 p.2 then actualNearestSymmetricRate rx ry p.1 p.2*(∑'n:ℕ,actualBondEnergy n g p.1 p.2) else 0:=by
    apply tsum_congr;intro p
    by_cases h:squeezedNeighbor p.1 p.2
    · simp [h,actualBondDegreeRestriction,ENNReal.tsum_mul_left]
    · simp [h]
  rw [he,ENNReal.tsum_prod (f:=fun a b:Site=>if squeezedNeighbor a b then actualNearestSymmetricRate rx ry a b*(∑'n:ℕ,actualBondEnergy n g a b) else 0)]
  simp_rw [actualPalmSqueezedRowDirectionSum]
  have h (r:ℝ≥0∞) (z:Site):
      (∑'a:Site,r*(if unSqueezeSite a+z=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+z))))=
        r*actualPalmDirectionBondSum z g:=by rw [ENNReal.tsum_mul_left,←actualPalmDirectionBondSqueeze]
  have hrow (a:Site):
      (∑i:Fin 4,(if i=0∨i=1 then rx else ry)*(if unSqueezeSite a+actualPalmNearestDirection i=0 then 0 else
        ∑'n:ℕ,actualBondEnergy n g a (actualPalmSqueezedTarget a i)))=
        rx*(if unSqueezeSite a+(1,0)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(1,0))))+
        rx*(if unSqueezeSite a+(-1,0)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(-1,0))))+
        ry*(if unSqueezeSite a+(0,1)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(0,1))))+
        ry*(if unSqueezeSite a+(0,-1)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(0,-1)))):=by
    rw [Fin.sum_univ_four]
    rfl
  calc
    _=(∑'a:Site,(rx*(if unSqueezeSite a+(1,0)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(1,0))))+
        rx*(if unSqueezeSite a+(-1,0)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(-1,0))))+
        ry*(if unSqueezeSite a+(0,1)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(0,1))))+
        ry*(if unSqueezeSite a+(0,-1)=0 then 0 else ∑'n:ℕ,actualBondEnergy n g a (squeezeSite (unSqueezeSite a+(0,-1)))))):=by
          apply tsum_congr;intro a
          exact hrow a
    _=_:=by simp only [ENNReal.tsum_add,h]

theorem actualPalmWeightedSqueezedRateSum (p:Fin 4→ℝ) (hp:∀i,0≤p i) (g:Finset Site→ℂ):
    (∑'n:ℕ,actualWeightedSqueezedEnergy (actualNearestSymmetricRate
      (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))) n (actualCloudDegreeRestriction g n))=
      ∑i:Fin 4,ENNReal.ofReal (p i/4)*actualPalmDirectionBondSum (actualPalmNearestDirection i) g:=by
  rw [actualPalmWeightedSqueezedDirectionSum]
  simp [Fin.sum_univ_four,actualPalmNearestDirection,actualPalmDirection,actualNearestTagKind]
  rw [show (-1,0)=-((1,0):Site) by rfl,show (0,-1)=-((0,1):Site) by rfl,
    actualPalmDirectionBondReverse,actualPalmDirectionBondReverse]
  have hp0:=hp 0;have hp1:=hp 1;have hp2:=hp 2;have hp3:=hp 3
  have hx:ENNReal.ofReal ((p 0+p 1)/8)+ENNReal.ofReal ((p 0+p 1)/8)=
      ENNReal.ofReal (p 0/4)+ENNReal.ofReal (p 1/4):=by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1;ring
  have hy:ENNReal.ofReal ((p 2+p 3)/8)+ENNReal.ofReal ((p 2+p 3)/8)=
      ENNReal.ofReal (p 2/4)+ENNReal.ofReal (p 3/4):=by
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1;ring
  calc
    _=(ENNReal.ofReal ((p 0+p 1)/8)+ENNReal.ofReal ((p 0+p 1)/8))*actualPalmDirectionBondSum (1,0) g+
      (ENNReal.ofReal ((p 2+p 3)/8)+ENNReal.ofReal ((p 2+p 3)/8))*actualPalmDirectionBondSum (0,1) g:=by
        simp only [add_mul];ac_rfl
    _=_:=by rw [hx,hy];simp only [add_mul];ac_rfl

#print axioms actualPalmWeightedSqueezedDirectionSum
#print axioms actualPalmWeightedSqueezedRateSum
end
end ASEPTwoPin
