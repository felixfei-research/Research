import ASEPActualPalmBulkCommonTranslation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3500000

def actualPalmTotalShiftLaplacian :GlobalCloudL2→L[ℂ] GlobalCloudL2:=
  ∑j:Fin 2, ((ContinuousLinearMap.id ℂ GlobalCloudL2-actualCloudPermutationCLM (jointSiteShiftEquiv (Pi.single j 1)))+
    (ContinuousLinearMap.id ℂ GlobalCloudL2-actualCloudPermutationCLM (jointSiteShiftEquiv (-(Pi.single j 1)))))

theorem actualPalmTotalShiftLaplacianApply (u:GlobalCloudL2):
    actualPalmTotalShiftLaplacian u=∑j:Fin 2, ((u-actualDiagonalTranslateLp (Pi.single j 1) u)+(u-actualDiagonalTranslateLp (-(Pi.single j 1)) u)):=by
  unfold actualPalmTotalShiftLaplacian actualDiagonalTranslateLp
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  rfl

theorem actualDiagonalTranslateDifferenceNorm (n:ℕ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0)
    (k:Fin 2→ℤ) (hk:∃j:Fin 2,k=Pi.single j 1∨k= -(Pi.single j 1)):
    ‖u-actualDiagonalTranslateLp k u‖≤Real.sqrt ((n:ℝ)*(complexExchangeEnergy n u).toReal):=by
  let d:=actualDiagonalTranslateLp k u-u
  have hd:∀B,B.card≠n→d B=0:=by
    intro B hB
    unfold d
    rw [lp.coeFn_sub,Pi.sub_apply,actualDiagonalTranslateLpCoe,hu _ (by rwa [jointShiftCloud_card]),hu B hB,sub_zero]
  have hE:=actualOrdinaryUnitShiftMass n k hk u
  have hdeq:(d:Finset Site→ℂ)=actualDiagonalCloudDifference k u:=by
    funext B
    unfold d actualDiagonalCloudDifference
    rw [lp.coeFn_sub,Pi.sub_apply,actualDiagonalTranslateLpCoe]
  rw [←hdeq,actualPalmHomogeneousMassExact n d hd] at hE
  have hfin:((n:ℝ≥0∞)*complexExchangeEnergy n u)≠⊤:=ENNReal.mul_ne_top (by finiteness) (actualPalmReferenceEnergyFinite n u)
  have h:=ENNReal.toReal_mono hfin hE
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_natCast] at h
  rw [norm_sub_rev]
  change ‖d‖≤_
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by rw [Real.sq_sqrt (by positivity)];exact h)

theorem actualPalmTotalShiftLaplacianEnergyNorm (n:ℕ) (u:GlobalCloudL2) (hu:∀B,B.card≠n→u B=0):
    ‖actualPalmTotalShiftLaplacian u‖≤4*Real.sqrt ((n:ℝ)*(complexExchangeEnergy n u).toReal):=by
  rw [actualPalmTotalShiftLaplacianApply,Fin.sum_univ_two]
  have h (j:Fin 2):‖(u-actualDiagonalTranslateLp (Pi.single j 1) u)+(u-actualDiagonalTranslateLp (-(Pi.single j 1)) u)‖≤
      2*Real.sqrt ((n:ℝ)*(complexExchangeEnergy n u).toReal):=by
    apply (norm_add_le _ _).trans
    linarith [actualDiagonalTranslateDifferenceNorm n u hu (Pi.single j 1) ⟨j,Or.inl rfl⟩,actualDiagonalTranslateDifferenceNorm n u hu (-(Pi.single j 1)) ⟨j,Or.inr rfl⟩]
  exact (norm_add_le _ _).trans (by linarith [h 0,h 1])

theorem actualBulkPhysicalTotalShiftLaplacian (n:ℕ) (v:Site) (hv:v≠0) (hvN:neighbor (0,0) v)
    (u g:GlobalCloudL2):
    actualBulkPhysicalPairing n v (actualPalmTotalShiftLaplacian u) g=
      actualBulkPhysicalPairing n v u (actualPalmTotalShiftLaplacian g):=by
  let P:=fun u g:GlobalCloudL2=>actualBulkPhysicalPairing n v u g
  have hL (a b c:GlobalCloudL2):P (a+b) c=P a c+P b c:=by unfold P; simp_rw [actualBulkPhysicalPairInnerExact n v hv hvN,map_add,inner_add_right]
  have hR (a b c:GlobalCloudL2):P a (b+c)=P a b+P a c:=by unfold P;simp_rw [actualBulkPhysicalPairInnerExact n v hv hvN,map_add,inner_add_left]
  have hLS (a b c:GlobalCloudL2):P (a-b) c=P a c-P b c:=by unfold P; simp_rw [actualBulkPhysicalPairInnerExact n v hv hvN,map_sub,inner_sub_right]
  have hRS (a b c:GlobalCloudL2):P a (b-c)=P a b-P a c:=by unfold P;simp_rw [actualBulkPhysicalPairInnerExact n v hv hvN,map_sub,inner_sub_left]
  change P (actualPalmTotalShiftLaplacian u) g=P u (actualPalmTotalShiftLaplacian g)
  rw [actualPalmTotalShiftLaplacianApply,actualPalmTotalShiftLaplacianApply,Fin.sum_univ_two,Fin.sum_univ_two]
  simp_rw [hL,hR,hLS,hRS]
  have hT (k:Fin 2→ℤ):P (actualDiagonalTranslateLp k u) g=P u (actualDiagonalTranslateLp (-k) g):=actualBulkPhysicalCommonTranslation n v hv hvN k u g
  simp_rw [hT,neg_neg]
  ring

#print axioms actualPalmTotalShiftLaplacianApply
#print axioms actualDiagonalTranslateDifferenceNorm
#print axioms actualPalmTotalShiftLaplacianEnergyNorm
#print axioms actualBulkPhysicalTotalShiftLaplacian
end
end ASEPTwoPin
