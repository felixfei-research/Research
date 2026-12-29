import ASEPActualPalmCommonPinMergedContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualCommonHighChildWeight (n:ℕ) (δ ρ:ℝ) (v:Fin 2→ℝ):ℝ≥0∞:=
  ENNReal.ofReal ((driftSpeed ρ v)^2)*4*ENNReal.ofReal (40*Real.log (2+((n+1:ℕ):ℝ)/δ))*(n:ℝ≥0∞)

theorem actualPalmMergedPinHighChild (n:ℕ) (δ ρ:ℝ) (hδ:0<δ) (v:Fin 2→ℝ) (a:Site)
    (u g:GlobalCloudL2) (hU:∀ B,B.card≠n→u B=0) (hG:∀ B,B.card≠n+1→g B=0)
    (hE:complexExchangeEnergy n u≠⊤) (hEg:complexExchangeEnergy (n+1) g≠⊤):
    let H:=actualCloudPack (actualPhysicalHighProjection (n+1) (by omega) δ g (actualReferenceVecL2 g))
        (actualPhysicalHighProjectionL2 (n+1) (by omega) δ g (actualReferenceVecL2 g))
    ENNReal.ofReal (‖actualPalmMergedPinPair ρ v a u H‖^2)≤actualCommonHighChildWeight n δ ρ v*
      complexExchangeEnergy n u*complexExchangeEnergy (n+1) g:=by
  intro H
  let K:=4*ENNReal.ofReal (40*Real.log (2+((n+1:ℕ):ℝ)/δ))*complexExchangeEnergy (n+1) g*
        ((n:ℝ≥0∞)*complexExchangeEnergy n u)
  have hK:K≠⊤:=by unfold K;finiteness
  have hH:∀B,B.card≠n+1→H B=0:=by
    intro B hB
    change actualPhysicalHighProjection (n+1) (by omega) δ g _ B=0
    unfold actualPhysicalHighProjection
    rw [hG B hB,actualPhysicalBallProjection_homogeneous _ _ _ _ _ B hB,sub_self]
  have H1 (p:Fin 2→ℤ) (hp:∃j:Fin 2,p=Pi.single j 1∨p= -(Pi.single j 1)):
      ‖actualCommonPinSingleShift a p u H‖≤Real.sqrt K.toReal:=by
    have h:=actualCommonPinHighChildSingleShiftBound n a p hp δ hδ u g (actualReferenceVecL2 u) (actualReferenceVecL2 g) hU hG hEg
    change ENNReal.ofReal (‖actualCommonPinSingleShift a p u H‖^2)≤K at h
    have hh:=ENNReal.toReal_mono hK h
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by rw [Real.sq_sqrt ENNReal.toReal_nonneg];exact hh)
  have H2 (j:Fin 2):‖actualCommonPinSingleShift a (Pi.single j 1) u H-
      actualCommonPinSingleShift a (-(Pi.single j 1)) u H‖≤2*Real.sqrt K.toReal:=by
    apply (norm_sub_le _ _).trans
    have h1:=H1 (Pi.single j 1) ⟨j,Or.inl rfl⟩
    have h2:=H1 (-(Pi.single j 1)) ⟨j,Or.inr rfl⟩
    linarith
  have hnorm:‖actualPalmMergedPinPair ρ v a u H‖≤driftSpeed ρ v*Real.sqrt K.toReal:=by
    rw [actualPalmMergedPinSingleShiftExpand n ρ v a u H hU hH]
    apply (norm_sum_le _ _).trans
    unfold driftSpeed
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum;intro j hj
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    apply (mul_le_mul_of_nonneg_left (H2 j) (by positivity)).trans_eq
    ring
  have hs:0≤driftSpeed ρ v:=driftSpeed_nonneg ρ v
  have hsq:‖actualPalmMergedPinPair ρ v a u H‖^2≤(driftSpeed ρ v)^2*K.toReal:=by
    have hh:=(sq_le_sq₀ (norm_nonneg _) (by positivity:0≤driftSpeed ρ v*Real.sqrt K.toReal)).2 hnorm
    rwa [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg] at hh
  apply (ENNReal.ofReal_le_ofReal hsq).trans_eq
  rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal hK]
  unfold K actualCommonHighChildWeight
  ring

#print axioms actualPalmMergedPinHighChild
end
end ASEPTwoPin
