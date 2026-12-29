import ASEPActualPalmDegreeGalerkinConvergence
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualFixedCutoffLpSub (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f g:GlobalCloudL2):
    actualFixedCutoffLp n hn p hp hb (f-g)=actualFixedCutoffLp n hn p hp hb f-actualFixedCutoffLp n hn p hp hb g:=by
  apply lp.ext
  exact actualPhysicalBoundedMultiplier_sub n hn p hp hb f g (actualReferenceVecL2 f) (actualReferenceVecL2 g)

theorem actualFixedCutoffLpNorm (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (f:GlobalCloudL2):‖actualFixedCutoffLp n hn p hp hb f‖≤‖f‖:=by
  have h:=actualPhysicalBoundedMultiplierMass n hn p hp hb f (actualReferenceVecL2 f)
  change homogeneousSqMass n (actualFixedCutoffLp n hn p hp hb f)≤homogeneousSqMass n f at h
  rw [actualPalmHomogeneousMassExact n _ (actualFixedCutoffLpHomogeneous n hn p hp hb f)] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (h.trans (actualHomogeneousMassLeNorm n f)))

theorem actualFixedCutoffLpContinuous (n:ℕ) (hn:0<n) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1):
    Continuous (actualFixedCutoffLp n hn p hp hb):=by
  apply (LipschitzWith.of_dist_le_mul (K:=1) _).continuous
  intro f g
  rw [dist_eq_norm,dist_eq_norm,←actualFixedCutoffLpSub]
  simpa using actualFixedCutoffLpNorm n hn p hp hb (f-g)

theorem actualBallisticTestCloudContinuous (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ):
    Continuous (actualBallisticTestCloud n hn lam t w α ρ hlam ht hα v):=by
  unfold actualBallisticTestCloud
  dsimp only
  simp_rw [←actualPalmMergedDriftCLM_apply]
  exact continuous_const.smul ((actualPalmMergedDriftCLM ρ v).continuous.comp
    ((actualFixedCutoffLpContinuous n hn _ _ _).comp (actualReferenceResolventInverse n lam (t/2) hlam (by positivity)).continuous))

theorem actualBallisticTestDegreeZRealContinuous (n:ℕ) (hn:0<n) (lam t w α ρ:ℝ) (hlam:0<lam) (ht:1≤t) (hα:0≤α)
    (v:Fin 2→ℝ):
    Continuous (fun u:GlobalCloudL2=>(actualDegreeBallisticZ n hn lam t w α ρ 8 hlam ht v u).toReal):=by
  simp_rw [←actualBallisticTestDegreeZRealExact n hn lam t w α ρ hlam ht hα v]
  simp_rw [←actualPalmMergedDriftCLM_apply]
  exact Complex.continuous_re.comp ((actualBallisticTestCloudContinuous n hn lam t w α ρ hlam ht hα v).inner
    ((actualPalmMergedDriftCLM ρ v).continuous.neg))

#print axioms actualFixedCutoffLpSub
#print axioms actualFixedCutoffLpNorm
#print axioms actualFixedCutoffLpContinuous
#print axioms actualBallisticTestCloudContinuous
#print axioms actualBallisticTestDegreeZRealContinuous
end
end ASEPTwoPin
