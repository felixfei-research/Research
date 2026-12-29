import ASEPActualPalmSymmetricResidualCylinderApproximation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

abbrev ActualPalmArrowIndex:=Fin 4×(Site⊕Unit)×Finset Site

def actualPalmArrowGradientCoeff (ρ:ℝ) (p:Fin 4→ℝ) (g:Finset Site→ℂ) (e:ActualPalmArrowIndex):ℂ:=
  (Real.sqrt (p e.1):ℂ)*
    (match e.2.1 with
    | Sum.inl x=>actualPalmBulkSiteOperator ρ (actualPalmDirection (actualNearestTagKind e.1)) x g e.2.2
    | Sum.inr _=>actualPalmTaggedMarkOperator ρ (actualNearestTagKind e.1) g e.2.2)

theorem actualPalmArrowGradientCylinderMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    (∑'e:ActualPalmArrowIndex,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g e‖^2))=
      ENNReal.ofReal (-2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re):=by
  let T:=fun i:Fin 4=>actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))
  let B:=fun (i:Fin 4) (x:Site)=>‖actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V (actualPalmDirection (actualNearestTagKind i)) x g hG)‖^2
  let J:=fun i:Fin 4=>‖actualPalmCylinderLp _ _ (actualPalmTaggedMarkOperatorSupport ρ V (actualNearestTagKind i) g hG)‖^2
  have h:=actualPalmActualPhysicalArrowEnergyExact ρ hρ hρ1 p hp V g hG T (fun _=>Finset.Subset.refl _)
  dsimp only at h
  simp_rw [actualPalmArrowBulkL2Coefficient ρ hρ hρ1 V g hG,actualPalmArrowTagL2Coefficient ρ hρ hρ1 V g hG] at h
  change (∑i:Fin 4,p i*((∑x∈T i,B i x)+J i))=-2*(inner ℂ (actualPalmCylinderLp V g hG) (actualPalmCylinderGeneratorLp ρ p V g hG)).re at h
  rw [←h,ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _)))]
  rw [ENNReal.tsum_prod (f:=fun i (e:(Site⊕Unit)×Finset Site)=>ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (i,e)‖^2)),tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.tsum_prod (f:=fun (m:Site⊕Unit) C=>ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (i,m,C)‖^2))]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑'x:Site,∑'A:Finset Site,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (i,Sum.inl x,A)‖^2))+
      (∑'m:Unit,∑'A:Finset Site,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p g (i,Sum.inr m,A)‖^2))=
      ENNReal.ofReal (p i*((∑x∈T i,B i x)+J i))
  simp only [actualPalmArrowGradientCoeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hp i),ENNReal.ofReal_mul (hp i)]
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun x hx=>show 0≤B i x from sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun x hx=>show 0≤B i x from sq_nonneg _),mul_add]
  simp_rw [ENNReal.tsum_mul_left]
  have hUnit:(∑'m:Unit,∑'A:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) g A‖^2))=
      ∑'A:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) g A‖^2):=by
    simp [tsum_fintype (fun _:Unit=>∑'A:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) g A‖^2))]
  rw [hUnit]
  have hbulk:(∑'x:Site,∑'A:Finset Site,ENNReal.ofReal (‖actualPalmBulkSiteOperator ρ (actualPalmDirection (actualNearestTagKind i)) x g A‖^2))=
      ∑x∈T i,ENNReal.ofReal (B i x):=by
    rw [tsum_eq_sum (s:=T i)]
    · apply Finset.sum_congr rfl
      intro x _
      unfold B
      rw [actualPalmCylinderLpMassENNReal]
    · intro x hx
      have he:=actualPalmBulkSiteOperatorOutside ρ V (actualPalmDirection (actualNearestTagKind i)) x g hG hx
      simp [he]
  have htag:(∑'A:Finset Site,ENNReal.ofReal (‖actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) g A‖^2))=ENNReal.ofReal (J i):=by
    unfold J
    rw [actualPalmCylinderLpMassENNReal]
  rw [hbulk,htag]

#print axioms actualPalmArrowGradientCylinderMass
end
end ASEPTwoPin
