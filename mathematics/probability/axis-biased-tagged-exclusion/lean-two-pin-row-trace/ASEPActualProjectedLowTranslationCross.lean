import ASEPActualPhysicalProjectionDerivative
open Finset BigOperators ENNReal MeasureTheory
namespace ASEPTwoPin
noncomputable section

theorem actualProjectedLowTranslationCross (n:ℕ) (hn:0<n) (δ:ℝ) (hd:0≤δ) (hδ:δ<Real.pi)
    (f g:Finset Site→ℂ) (hg2:Summable fun B=>‖g B‖^2) (S:Finset (Finset Site)) (hc:∀ B∈S,B.card=n) :
    ENNReal.ofReal (‖crossForm f (actualCloudMomentumProjection n hn δ g hg2) S‖^2)≤
      ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*(n:ℝ≥0∞)^2*complexExchangeEnergy n g*conveyorRowsEnergy n f := by
  classical
  let u:Finset Site→ℂ:=actualCloudMomentumProjection n hn δ (inverseShiftDerivative g) (actualInverseDerivativeL2 g hg2)
  let T:=S.filter unpinnedRowMask
  have hT:T⊆S:=Finset.filter_subset _ _
  have hcT:∀ B∈T,B.card=n:=fun B hB=>hc B (hT hB)
  have hmT:∀ B∈T,unpinnedRowMask B:=fun B hB=>(Finset.mem_filter.mp hB).2
  have he:crossForm f (actualCloudMomentumProjection n hn δ g hg2) S=formP f u T:=by
    unfold crossForm formP
    trans ∑ B∈T,star (actualCloudMomentumProjection n hn δ g hg2 (tyInvCloud B)-actualCloudMomentumProjection n hn δ g hg2 B)*(f (successorCloud B)-f B)
    · symm
      apply Finset.sum_subset hT
      intro B hB hnot
      have hm:¬unpinnedRowMask B:=fun hm=>hnot (Finset.mem_filter.mpr ⟨hB,hm⟩)
      have hf:successorCloud B=B:=conveyorCloud_fixed_withoutRows B (by intro p hp hd';exact hm ⟨p,hp,hd'⟩)
      simp [hf]
    · apply Finset.sum_congr rfl;intro B hB
      have hcomm:=inverseDerivativeProjection_allDegree n hn δ g hg2 B (hcT B hB)
      change actualCloudMomentumProjection n hn δ g hg2 (tyInvCloud B)-actualCloudMomentumProjection n hn δ g hg2 B=u B at hcomm
      rw [hcomm]
  rw [he]
  unfold formP
  have hh:=norm_sum_le T (fun B=>star (u B)*(f (successorCloud B)-f B))
  simp only [norm_mul,norm_star] at hh
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq T (fun B=>‖u B‖) (fun B=>‖f (successorCloud B)-f B‖)
  have hh':‖∑ B∈T,star (u B)*(f (successorCloud B)-f B)‖^2≤
    (∑ B∈T,‖u B‖^2)*(∑ B∈T,‖f (successorCloud B)-f B‖^2):=
    ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh).trans hcs
  have hene:=ENNReal.ofReal_le_ofReal hh'
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _=>sq_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)] at hene
  have hg:(∑ B∈T,ENNReal.ofReal (‖u B‖^2))≤unpinnedRowMaskMass n u:=by
    unfold unpinnedRowMaskMass
    apply le_trans _ (ENNReal.sum_le_tsum T)
    apply Finset.sum_le_sum;intro B hB;simp [hcT B hB,hmT B hB]
  have hf:(∑ B∈T,ENNReal.ofReal (‖f (successorCloud B)-f B‖^2))≤shiftNormSq n f:=by
    unfold shiftNormSq
    apply le_trans _ (ENNReal.sum_le_tsum T)
    apply Finset.sum_le_sum;intro B hB;simp [hcT B hB]
  have hm:=actualGlobalProjectedRowMask n hn δ hd hδ (inverseShiftDerivative g) (actualInverseDerivativeL2 g hg2)
  have heMass : homogeneousSqMass n (inverseShiftDerivative g)=vInvShiftMass n g:=rfl
  apply hene.trans
  calc
    _ ≤ unpinnedRowMaskMass n u*shiftNormSq n f:=mul_le_mul' hg hf
    _ ≤ (ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*homogeneousSqMass n (inverseShiftDerivative g))*((n:ℝ≥0∞)*conveyorRowsEnergy n f):=
      mul_le_mul' hm (actualConveyorRowsShiftEnergy n f)
    _ ≤ (ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*((n:ℝ≥0∞)*complexExchangeEnergy n g))*((n:ℝ≥0∞)*conveyorRowsEnergy n f):=
      mul_le_mul' (mul_le_mul_left' (heMass.le.trans (actualInverseVerticalEnergy n g)) _) le_rfl
    _ = _ := by ring

#print axioms actualProjectedLowTranslationCross
end
end ASEPTwoPin
