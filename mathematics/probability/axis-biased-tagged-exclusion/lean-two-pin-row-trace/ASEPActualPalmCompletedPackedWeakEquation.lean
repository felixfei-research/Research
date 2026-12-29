import ASEPActualPalmCompletedCylinderWeakEquation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4500000

theorem actualPalmFinitePackedShiftWeakEquation
    (f:ℕ→GlobalCloudL2) (source:GlobalCloudL2)
    (hWeak:∀n:ℕ,0<n→∀u:GlobalCloudL2,(∀B,B.card≠n→u B=0)→
        Tendsto (fun j=>inner ℂ (actualPalmTotalShiftLaplacian u) (f j)) atTop
          (𝓝 (-inner ℂ (actualPalmTotalShiftLaplacian u) source)))
    (P:ℕ→UnitTorus2→ℝ) (hP:∀n,Measurable (P n)) (hB:∀n z,0≤P n z∧P n z≤1)
    (δ:ℝ) (hδ:0<δ) (hGap:∀n>0,∀z,P n z≠0→δ≤physicalMomentumRadius z)
    (m:ℕ) (u:GlobalCloudL2) (hu:actualDegreeAtMost m u) (hu0:u ∅=0):
    let w:=actualPackedCutoffLp P hP hB (actualPackedCutoffLp P hP hB u)
    Tendsto (fun j=>inner ℂ w (f j)) atTop (𝓝 (-inner ℂ w source)):=by
  intro w
  let W:=fun n=>actualCloudDegreeLpRestriction w n
  have hw:actualDegreeAtMost m w:=actualPackedCutoffLpDegreeAtMost _ _ _ _ _ (actualPackedCutoffLpDegreeAtMost _ _ _ _ _ hu)
  have h0:W 0=0:=by
    unfold W w
    rw [actualPackedCutoffLpDegreeRestriction,actualPackedCutoffLpDegreeRestriction,actualDegreeCutoffPackZero,actualDegreeCutoffPackZero]
    apply lp.ext;funext A
    change actualCloudDegreeRestriction u 0 A=0
    by_cases h:A.card=0
    · rw [Finset.card_eq_zero.mp h]
      simp [actualCloudDegreeRestriction,hu0]
    · simp [actualCloudDegreeRestriction,h]
  have hEach(n:ℕ):Tendsto (fun j=>inner ℂ (W n) (f j)) atTop (𝓝 (-inner ℂ (W n) source)):=by
    by_cases hn:n=0
    · rw [hn,h0]
      simp
    · have hn':0<n:=by omega
      have H:=actualPalmFixedCutoffGapFactor n hn' δ hδ (P n) (hP n) (hB n) (hGap n hn')
        (actualDegreeCutoffPack n (P n) (hP n) (hB n) (actualCloudDegreeLpRestriction u n))
      obtain ⟨hp,hb,H⟩:=H
      let v:GlobalCloudL2:=((Real.pi^2/(4*δ^2):ℝ):ℂ) • actualFixedCutoffLp n hn'
        (fun z=>P n z/((Real.pi^2/(4*δ^2))*scalarTorusSymbol z)) hp hb
        (actualDegreeCutoffPack n (P n) (hP n) (hB n) (actualCloudDegreeLpRestriction u n))
      have hv:∀B,B.card≠n→v B=0:=by
        intro B hB
        unfold v
        rw [lp.coeFn_smul,Pi.smul_apply,actualFixedCutoffLpHomogeneous _ _ _ _ _ _ _ hB,smul_zero]
      have hV:actualPalmTotalShiftLaplacian v=W n:=by
        unfold W w
        rw [actualPackedCutoffLpDegreeRestriction,actualPackedCutoffLpDegreeRestriction,actualDegreeCutoffPackPos n hn']
        exact H
      simpa only [hV] using hWeak n hn' v hv
  have hsum:Tendsto (fun j=>∑n∈Finset.range (m+1),inner ℂ (W n) (f j)) atTop
      (𝓝 (∑n∈Finset.range (m+1),-inner ℂ (W n) source)):=tendsto_finset_sum _ fun n _=>hEach n
  rw [Finset.sum_neg_distrib,←sum_inner] at hsum
  have hEq:∑n∈Finset.range (m+1),W n=w:=actualCloudDegreeLpFiniteSum m w hw
  rw [hEq] at hsum
  exact hsum.congr (fun j=>by rw [←sum_inner,hEq])

#print axioms actualPalmFinitePackedShiftWeakEquation
end
end ASEPTwoPin
