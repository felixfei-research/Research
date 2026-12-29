import ASEPActualPalmCompletedSkewPacking
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMergedDriftDegreeSquaredZero (ρ:ℝ) (v:Fin 2→ℝ) (n:ℕ) (P:UnitTorus2→ℝ) (hp:Measurable P)
    (hb:∀z,0≤P z∧P z≤1) (u:GlobalCloudL2):
    (inner ℂ u (actualPalmMergedDriftCLM ρ v (actualDegreeCutoffPack n P hp hb (actualDegreeCutoffPack n P hp hb u)))).re=0:=by
  rw [actualPalmMergedDriftCLM_apply,actualPalmMergedDriftSkewPair]
  have h (axis:Fin 2):(actualOrdinaryTranslationSkewPair
      (if axis=0 then horizontalShiftEquiv 1 else tyEquiv)
      (actualDegreeCutoffPack n P hp hb (actualDegreeCutoffPack n P hp hb u)) u).re=0:=by
    by_cases hn:0<n
    · rw [actualDegreeCutoffPackPos _ hn,actualDegreeCutoffPackPos _ hn,←actualPalmOrdinaryAxisEquiv]
      exact actualMeanOrdinarySquaredCutoffZero _ hn _ _ _ _ _
    · have hn0:n=0:=by omega
      subst n
      rw [actualDegreeCutoffPackZero,actualDegreeCutoffPackZero]
      exact actualOrdinaryTranslationSkewDiag _ _
  have h0:=h 0
  have h1:=h 1
  change (actualOrdinaryTranslationSkewPair (horizontalShiftEquiv 1) _ u).re=0 at h0
  change (actualOrdinaryTranslationSkewPair tyEquiv _ u).re=0 at h1
  simp [Complex.add_re,Complex.mul_re,h0,h1]

theorem actualPalmMergedDriftPackedSquaredZero (ρ:ℝ) (v:Fin 2→ℝ) (m:ℕ) (P:ℕ→UnitTorus2→ℝ)
    (hp:∀n,Measurable (P n)) (hb:∀n z,0≤P n z∧P n z≤1) (u:GlobalCloudL2) (hu:actualDegreeAtMost m u):
    let F:=actualPackedCutoffLp P hp hb
    (inner ℂ u (actualPalmMergedDriftCLM ρ v (F (F u)))).re=0:=by
  intro F
  let U:=fun n=>actualCloudDegreeLpRestriction u n
  let W:=fun n=>actualCloudDegreeLpRestriction (F (F u)) n
  have hF:actualDegreeAtMost m (F (F u)):=actualPackedCutoffLpDegreeAtMost _ _ _ _ _ (actualPackedCutoffLpDegreeAtMost _ _ _ _ _ hu)
  have hh:(inner ℂ u (actualPalmMergedDriftCLM ρ v (F (F u))))=
      ∑n∈Finset.range (m+1),inner ℂ (U n) (actualPalmMergedDriftCLM ρ v (W n)):=by
    calc
      _=inner ℂ (∑n∈Finset.range (m+1),U n) (actualPalmMergedDriftCLM ρ v (∑n∈Finset.range (m+1),W n)):=by rw [show (∑n∈Finset.range (m+1),U n)=u from actualCloudDegreeLpFiniteSum m u hu,show (∑n∈Finset.range (m+1),W n)=F (F u) from actualCloudDegreeLpFiniteSum m _ hF]
      _=_:=by
        rw [map_sum,sum_inner]
        simp_rw [inner_sum]
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_eq_single n
        · intro k hk hkn
          rw [actualPalmMergedDriftCLM_apply]
          exact actualMergedDriftOffDiagonal k n ρ v _ _ (actualCloudDegreeLpHomogeneous _ _) (actualCloudDegreeLpHomogeneous _ _) hkn
        · exact fun h=>False.elim (h hn)
  rw [hh]
  change (Complex.reCLM (∑n∈Finset.range (m+1),inner ℂ (U n) (actualPalmMergedDriftCLM ρ v (W n))))=0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro n hn
  unfold W U F
  rw [actualPackedCutoffLpDegreeRestriction,actualPackedCutoffLpDegreeRestriction]
  exact actualPalmMergedDriftDegreeSquaredZero ρ v n _ _ _ _

#print axioms actualPalmMergedDriftDegreeSquaredZero
#print axioms actualPalmMergedDriftPackedSquaredZero
end
end ASEPTwoPin
