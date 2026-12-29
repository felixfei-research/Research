import ASEPActualPalmStripCycleSectorSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualAbsoluteSeriesSector {ι:Type*} (F:ι→ℂ) (C:ℝ)
    (h:∀I:Finset ι,∑i∈I,‖F i‖≤C):
    Summable (fun i=>‖F i‖) ∧ ‖∑'i,F i‖≤C:=by
  have hs:Summable (fun i=>‖F i‖):=summable_of_sum_le (fun i=>norm_nonneg _) h
  exact ⟨hs,(norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le h)⟩

theorem actualStripEndpointCycleSector (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (u g:GlobalCloudL2)
    (hu:actualGlobalReferenceExchangeEnergy u≠⊤) (hg:actualGlobalReferenceExchangeEnergy g≠⊤):
    ‖inner ℂ u (actualStripEndpointCycleLp ρ hρ hρ1 g)‖≤
      108*(actualLocalPermutationWordBound 3:ℝ)*Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*
        Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by
  have H:=actualTriangleSkewLpSector ρ hρ hρ1 (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)
    (actualDegreeOneStripH 0) (by decide) (by decide) (by decide) u g
  change ‖inner ℂ u (actualStripEndpointCycleLp ρ hρ hρ1 g)‖≤
    54*(actualLocalPermutationWordBound 3:ℝ)*Real.sqrt (actualStripEndpointPathMass u)*Real.sqrt (actualStripEndpointPathMass g) at H
  apply H.trans
  have hU:=Real.sqrt_le_sqrt (actualStripEndpointMassOverlap u hu)
  have hG:=Real.sqrt_le_sqrt (actualStripEndpointMassOverlap g hg)
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hU (by positivity)) hG (Real.sqrt_nonneg _) (by positivity)).trans_eq
  rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
  have h:=Real.sq_sqrt (by norm_num:0≤(2:ℝ))
  calc
    _=54*(actualLocalPermutationWordBound 3:ℝ)*(Real.sqrt 2)^2*Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by ring
    _=_:=by rw [h];ring

def actualStripCyclePair (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (u g:GlobalCloudL2):ℂ:=
  (∑'j:ℕ,(inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g)-
    inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)))-inner ℂ u (actualStripEndpointCycleLp ρ hρ hρ1 g)

theorem actualStripCyclePairSector (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (u g:GlobalCloudL2)
    (hu:actualGlobalReferenceExchangeEnergy u≠⊤) (hg:actualGlobalReferenceExchangeEnergy g≠⊤):
    Summable (fun j:ℕ=>‖inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g)+inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g)-
      inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)‖) ∧
    ‖actualStripCyclePair ρ hρ hρ1 u g‖≤
      (324*(actualLocalPermutationWordBound 3:ℝ)+288*actualLocalPermutationWordBound 4)*
      Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal*Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal:=by
  let a:=Real.sqrt (actualGlobalReferenceExchangeEnergy u).toReal
  let b:=Real.sqrt (actualGlobalReferenceExchangeEnergy g).toReal
  let F:=fun j:ℕ=>inner ℂ u (actualStripLowerCycleLp ρ hρ hρ1 j g)
  let G:=fun j:ℕ=>inner ℂ u (actualStripUpperCycleLp ρ hρ hρ1 j g)
  let H:=fun j:ℕ=>inner ℂ u (actualStripPlaquetteCycleLp ρ hρ hρ1 j g)
  have hF:=actualAbsoluteSeriesSector F _ (fun I=>actualStripLowerCycleSectorSum ρ hρ hρ1 I u g hu hg)
  have hG:=actualAbsoluteSeriesSector G _ (fun I=>actualStripUpperCycleSectorSum ρ hρ hρ1 I u g hu hg)
  have hH:=actualAbsoluteSeriesSector H _ (fun I=>actualStripPlaquetteCycleSectorSum ρ hρ hρ1 I u g hu hg)
  have hs:Summable (fun j=>‖F j+G j-H j‖):=summable_norm_iff.mpr ((hF.1.of_norm.add hG.1.of_norm).sub hH.1.of_norm)
  refine ⟨hs,?_⟩
  unfold actualStripCyclePair
  change ‖(∑'j,(F j+G j-H j))-inner ℂ u (actualStripEndpointCycleLp ρ hρ hρ1 g)‖≤_
  rw [(hF.1.of_norm.add hG.1.of_norm).tsum_sub hH.1.of_norm,hF.1.of_norm.tsum_add hG.1.of_norm]
  calc
    _≤(‖∑'j,F j‖+‖∑'j,G j‖+‖∑'j,H j‖)+‖inner ℂ u (actualStripEndpointCycleLp ρ hρ hρ1 g)‖:=
      (norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
    _≤_:=by
      have he:=actualStripEndpointCycleSector ρ hρ hρ1 u g hu hg
      linarith [hF.2,hG.2,hH.2,he]

#print axioms actualStripCyclePairSector
end
end ASEPTwoPin
