import ASEPActualPalmFourierGapBallisticTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualHomogeneousInnerDegreeRestriction (n:ℕ) (H f:GlobalCloudL2) (hH:∀B,B.card≠n→H B=0):
    inner ℂ H f=inner ℂ H (actualCloudDegreeLpRestriction f n):=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro B
  by_cases h:B.card=n
  · have he:actualCloudDegreeLpRestriction f n B=f B:=by change actualCloudDegreeRestriction f n B=_;simp [actualCloudDegreeRestriction,h]
    rw [he]
  · rw [hH B h,inner_zero_left,inner_zero_left]

theorem actualMergedDriftDegreeCoefficient (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (f:GlobalCloudL2)
    (B:Finset Site) (hB:B.card=n):
    actualPalmMergedOrdinaryDriftCloud ρ v (actualCloudDegreeLpRestriction f n) B=
      actualPalmMergedOrdinaryDriftCloud ρ v f B:=by
  unfold actualPalmMergedOrdinaryDriftCloud
  rw [Fin.sum_univ_two,Fin.sum_univ_two,lp.coeFn_add,lp.coeFn_add]
  simp only [Pi.add_apply,lp.coeFn_smul,Pi.smul_apply]
  have H (j:Fin 2):actualPalmOrdinaryAxisSkewCloud j (actualCloudDegreeLpRestriction f n) B=
      actualPalmOrdinaryAxisSkewCloud j f B:=by
    unfold actualPalmOrdinaryAxisSkewCloud
    rw [lp.coeFn_sub,lp.coeFn_sub]
    change actualCloudDegreeRestriction f n (B.map (jointSiteShiftEquiv (Pi.single j 1)).symm.toEmbedding)-
      actualCloudDegreeRestriction f n (B.map (jointSiteShiftEquiv (-(Pi.single j 1))).symm.toEmbedding)=_
    simp [actualCloudDegreeRestriction,Finset.card_map,hB]
    rfl
  rw [H,H]

theorem actualHomogeneousInnerMergedDrift (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (H f:GlobalCloudL2)
    (hH:∀B,B.card≠n→H B=0):
    inner ℂ H (actualPalmMergedOrdinaryDriftCloud ρ v f)=
      inner ℂ H (actualPalmMergedOrdinaryDriftCloud ρ v (actualCloudDegreeLpRestriction f n)):=by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr;intro B
  by_cases h:B.card=n
  · rw [actualMergedDriftDegreeCoefficient n ρ v f B h]
  · rw [hH B h,inner_zero_left,inner_zero_left]

theorem actualBallisticTestDegreeZRealExact (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ) (u:GlobalCloudL2):
    let H:=actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v u
    (inner ℂ H (-actualPalmMergedOrdinaryDriftCloud ρ v u)).re=
      (actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v u).toReal:=by
  intro H
  rw [(actualBallisticTestCloudGlobalExactPairing n hn lam t w α ρ hlam ht hα v u).2,
    ←actualBallisticZDensity_integral n hn lam t w α ρ hlam ht hα v u,
    ←integral_toReal (actualBallisticZDensity_measurable n hn lam t w α ρ hlam ht v u)
      (Eventually.of_forall (fun z=>by unfold actualBallisticZDensity;exact ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with z
  unfold actualBallisticZDensity
  rw [ENNReal.toReal_ofReal (by unfold actualReferenceFiberAuxEnergy;positivity)]

theorem actualBallisticFiniteTestExactLinearPair (D:Finset ℕ) (lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α)
    (v:Fin 2→ℝ) (f:GlobalCloudL2):
    let u:=fun n=>actualCloudDegreeLpRestriction f n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let H:=fun k:ℕ=>actualBallisticTestCloud (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    (inner ℂ (actualFiniteHomogeneousTestSum D H) ((lam:ℂ) • f)).re=0∧
      (inner ℂ (actualFiniteHomogeneousTestSum D H) (-actualPalmMergedOrdinaryDriftCloud ρ v f)).re=∑k∈D,(Z k).toReal:=by
  intro u x t w ht H Z
  have hH:∀k B,B.card≠k+1→H k B=0:=fun k=>actualBallisticTestHomogeneous (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))
  constructor
  · unfold actualFiniteHomogeneousTestSum
    rw [sum_inner,Complex.re_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [inner_smul_right,actualHomogeneousInnerDegreeRestriction (k+1) (H k) f (hH k),←inner_smul_right]
    exact (actualBallisticTestCloudGlobalExactPairing (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))).1
  · unfold actualFiniteHomogeneousTestSum
    rw [sum_inner,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [inner_neg_right,actualHomogeneousInnerMergedDrift (k+1) ρ v (H k) f (hH k),←inner_neg_right]
    exact actualBallisticTestDegreeZRealExact (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ hlam (ht (k+1)) hα.le v (u (k+1))

#print axioms actualHomogeneousInnerDegreeRestriction
#print axioms actualMergedDriftDegreeCoefficient
#print axioms actualHomogeneousInnerMergedDrift
#print axioms actualBallisticTestDegreeZRealExact
#print axioms actualBallisticFiniteTestExactLinearPair
end
end ASEPTwoPin
