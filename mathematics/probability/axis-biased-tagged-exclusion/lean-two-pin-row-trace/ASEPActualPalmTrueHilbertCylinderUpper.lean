import ASEPActualPalmArrowMassReference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmHilbertCylinderEnergyUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ENNReal.ofReal (-(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re)≤
      2*actualPalmSymmetricCoefficientEnergy ρ (ENNReal.ofReal ((p 0+p 1)/8))
        (ENNReal.ofReal ((p 2+p 3)/8)) (fun i=>ENNReal.ofReal (p i/2)) (actualCloudDegreeRestriction g):=by
  let T:=fun i:Fin 4=>actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))
  let B:=fun (i:Fin 4) (x:Site)=>‖actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V (actualPalmDirection (actualNearestTagKind i)) x g hG)‖^2
  let J:=fun i:Fin 4=>‖actualPalmCylinderLp _ _ (actualPalmTaggedMarkOperatorSupport ρ V (actualNearestTagKind i) g hG)‖^2
  have h:=actualPalmActualPhysicalArrowEnergyExact ρ hρ hρ1 p hp V g hG T (fun _=>Finset.Subset.refl _)
  dsimp only at h
  simp_rw [actualPalmArrowBulkL2Coefficient ρ hρ hρ1 V g hG,actualPalmArrowTagL2Coefficient ρ hρ hρ1 V g hG] at h
  change (∑i:Fin 4,p i*((∑x∈T i,B i x)+J i))=-2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re at h
  have hB (i:Fin 4):0≤∑x∈T i,B i x:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hJ (i:Fin 4):0≤J i:=sq_nonneg _
  have hE:-(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re=
      ∑i:Fin 4,(p i/2)*((∑x∈T i,B i x)+J i):=by
    rw [←show (∑i:Fin 4,p i*((∑x∈T i,B i x)+J i))/2=∑i:Fin 4,(p i/2)*((∑x∈T i,B i x)+J i) by
      rw [Finset.sum_div];apply Finset.sum_congr rfl;intro i _;ring,h]
    ring
  rw [hE,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (div_nonneg (hp i) (by norm_num)) (add_nonneg (hB i) (hJ i)))]
  have hcast (i:Fin 4):ENNReal.ofReal ((p i/2)*((∑x∈T i,B i x)+J i))=
      ENNReal.ofReal (p i/2)*(∑x∈T i,ENNReal.ofReal (B i x))+ENNReal.ofReal (p i/2)*ENNReal.ofReal (J i):=by
    rw [ENNReal.ofReal_mul (div_nonneg (hp i) (by norm_num)),ENNReal.ofReal_add (hB i) (hJ i),
      ENNReal.ofReal_sum_of_nonneg (fun x hx=>show 0≤B i x from sq_nonneg _),mul_add]
  simp_rw [hcast]
  rw [Finset.sum_add_distrib]
  have hbulk (i:Fin 4): (∑x∈T i,ENNReal.ofReal (B i x))≤actualPalmDirectionBondSum (actualPalmNearestDirection i) g:=by
    unfold actualPalmDirectionBondSum
    calc
      _≤∑x∈T i,if x=0 ∨ x= -actualPalmNearestDirection i then 0 else
        ∑'n:ℕ,actualBondEnergy n g (squeezeSite x) (squeezeSite (x+actualPalmNearestDirection i)):=by
          apply Finset.sum_le_sum;intro x _
          exact actualPalmBulkArrowMassUpper ρ hρ.le hρ1.le V (actualPalmNearestDirection i) x g hG
      _≤_:=ENNReal.sum_le_tsum _
  have htag (i:Fin 4):ENNReal.ofReal (J i)=actualPalmTaggedVacancyEnergy ρ (actualNearestLanding i) (actualNearestTagKind i) (actualCloudDegreeRestriction g):=by
    unfold J
    rw [actualPalmTagArrowMassExact ρ V (actualNearestTagKind i) g hG,←actualPalmNearestLandingDirection]
  simp_rw [htag]
  unfold actualPalmSymmetricCoefficientEnergy
  rw [actualPalmWeightedSqueezedRateSum p hp g,mul_add,Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum;intro i _
    apply (mul_le_mul_left' (hbulk i) _).trans_eq
    rw [←mul_assoc,←show ENNReal.ofReal (2:ℝ)=2 by norm_num,
      ←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
    congr 1;ring
  · exact le_mul_of_one_le_left (zero_le _) (by norm_num)

theorem actualPalmHilbertCylinderReferenceUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ENNReal.ofReal (-(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re)≤
      2*(40*max (ENNReal.ofReal ((p 0+p 1)/8)) (ENNReal.ofReal ((p 2+p 3)/8))+
        4*(∑i:Fin 4,ENNReal.ofReal (p i/2)))*
      (∑'n:ℕ,((n+1:ℕ):ℝ≥0∞)*complexExchangeEnergy n (actualCloudDegreeRestriction g n)):=by
  apply (actualPalmHilbertCylinderEnergyUpper ρ hρ hρ1 p hp V g hG).trans
  rw [mul_assoc]
  exact mul_le_mul_left' (actualPalmSymmetricCoefficientComparison ρ hρ.le hρ1.le _ _ _ _).2 _

#print axioms actualPalmHilbertCylinderEnergyUpper
#print axioms actualPalmHilbertCylinderReferenceUpper
end
end ASEPTwoPin
