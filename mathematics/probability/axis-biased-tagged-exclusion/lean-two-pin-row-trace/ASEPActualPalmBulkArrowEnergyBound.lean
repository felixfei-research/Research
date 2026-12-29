import ASEPActualPalmCompletedReferenceCutoffStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmBulkArrowMassLE (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (g:Finset Site→ℂ):
    (∑'e:Fin 4×Site×Finset Site,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (e.1,Sum.inl e.2.1,e.2.2)‖^2))≤
      160*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))*
        (∑'n:ℕ,complexExchangeEnergy n (actualCloudDegreeRestriction g n)):=by
  have h: (∑' e:Fin 4×Site×Finset Site,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (e.1,Sum.inl e.2.1,e.2.2)‖^2))≤
      ∑'e:Fin 4×Site×Finset Site,actualPalmPhysicalBulkTerm p g e.1 e.2.1 e.2.2:=by
    rw [ENNReal.tsum_prod (f:=fun i (e:Site×Finset Site)=>ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (i,Sum.inl e.1,e.2)‖^2)),
      ENNReal.tsum_prod (f:=fun i (e:Site×Finset Site)=>actualPalmPhysicalBulkTerm p g i e.1 e.2)]
    apply ENNReal.tsum_le_tsum;intro i
    rw [ENNReal.tsum_prod (f:=fun x B=>ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (i,Sum.inl x,B)‖^2)),
        ENNReal.tsum_prod (f:=fun x B=>actualPalmPhysicalBulkTerm p g i x B)]
    apply ENNReal.tsum_le_tsum;intro x
    let z:=actualPalmDirection (actualNearestTagKind i)
    unfold actualPalmArrowGradientCoeff actualPalmBulkSiteOperator actualPalmPhysicalBulkTerm
    have he:x+z=0↔x= -z:=⟨eq_neg_of_add_eq_zero_left,fun h=>by simp [h]⟩
    change (∑'B,ENNReal.ofReal (‖(Real.sqrt (p i):ℂ)*(if x=0∨x= -z then 0 else actualBulkDirectedMarkOperator ρ (squeezeSite x) (squeezeSite (x+z)) g) B‖^2))≤
      ∑'B,if x=0∨x+z=0 then 0 else ENNReal.ofReal (p i*‖g (swapSet (squeezeSite x) (squeezeSite (x+z)) B)-g B‖^2)
    simp only [he]
    split_ifs
    · simp
    · simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp i)]
      simp_rw [ENNReal.ofReal_mul (hp i),ENNReal.tsum_mul_left]
      apply mul_le_mul_left'
      unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock
      apply (actualOccupiedGlobalMassContraction ρ hρ hρ1 _ _).trans
      apply (actualVacancyGlobalMassContraction ρ hρ hρ1 _ _).trans_eq
      apply tsum_congr;intro B
      simp [actualCloudPermutation,Equiv.symm_swap,swapSet]
  apply h.trans
  rw [actualPalmPhysicalBulkEnergyDirection p hp]
  have hh: (∑i:Fin 4,ENNReal.ofReal (p i)*actualPalmDirectionBondSum (actualPalmNearestDirection i) g)=
      4*(∑'n,actualWeightedSqueezedEnergy (actualNearestSymmetricRate
      (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))) n (actualCloudDegreeRestriction g n)):=by
    rw [actualPalmWeightedSqueezedRateSum p hp,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i hi
    rw [←mul_assoc,←show ENNReal.ofReal (4:ℝ)=4 by norm_num,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1;ring
  rw [hh]
  have H:(∑'n,actualWeightedSqueezedEnergy (actualNearestSymmetricRate
      (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))) n (actualCloudDegreeRestriction g n))≤
      40*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))*(∑'n,complexExchangeEnergy n (actualCloudDegreeRestriction g n)):=by
    rw [←ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun n=>(actualNearestSymmetricCoefficientEnergy _ _ n _).2)
  exact (mul_le_mul_left' H 4).trans_eq (by rw [←mul_assoc,←mul_assoc];norm_num)

#print axioms actualPalmBulkArrowMassLE
end
end ASEPTwoPin
