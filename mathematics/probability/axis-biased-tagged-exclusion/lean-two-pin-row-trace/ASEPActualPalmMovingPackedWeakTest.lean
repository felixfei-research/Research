import ASEPActualPalmMovingShiftWeakTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmPackedCutoffFiniteDegree (P:ℕ→UnitTorus2→ℝ) (hP:∀n,Measurable (P n)) (hB:∀n z,0≤P n z∧P n z≤1)
    (N:ℕ) (hN:∀n>N,∀z,P n z=0) (u:GlobalCloudL2):actualDegreeAtMost N (actualPackedCutoffLp P hP hB u):=by
  intro B hB0
  have hn:0<B.card:=by omega
  rw [actualPackedCutoffLpCoe]
  unfold actualDegreeBoundedCutoff
  rw [dif_pos hn,actualPhysicalBoundedMultiplierZero _ _ _ _ _ (hN _ hB0)]
  rfl

theorem actualPalmMovingPackedWeakTest (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hf:Tendsto (fun j=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f j)) atTop (𝓝 u.1))
    (h0:∀j,(f j).1.1 ∅=0)
    (source:GlobalCloudL2)
    (hWeak:∀n:ℕ,0<n→∀g:GlobalCloudL2,(∀B,B.card≠n→g B=0)→
      Tendsto (fun j=>inner ℂ (actualPalmTotalShiftLaplacian g) (f j).1.2) atTop (𝓝 (-inner ℂ (actualPalmTotalShiftLaplacian g) source)))
    (hUniform:∀n:ℕ,0<n→ActualPalmUniformTestBound n (fun j g=>inner ℂ (actualPalmTotalShiftLaplacian g) (f j).1.2))
    (P:ℕ→UnitTorus2→ℝ) (hP:∀n,Measurable (P n)) (hB:∀n z,0≤P n z∧P n z≤1)
    (δ:ℝ) (hδ:0<δ) (hGap:∀n>0,∀z,P n z≠0→δ≤physicalMomentumRadius z)
    (N:ℕ) (hN:∀n>N,∀z,P n z=0):
    let Q:=actualPackedCutoffLp P hP hB
    let W:=fun j=>Q (Q (f j).1.1)
    Tendsto (fun j=>inner ℂ (W j) (f j).1.2+inner ℂ (W j) source) atTop (𝓝 0):=by
  intro Q W
  let G:=fun j n=>actualCloudDegreeLpRestriction (W j) n
  have hW (j:ℕ):actualDegreeAtMost N (W j):=actualPalmPackedCutoffFiniteDegree P hP hB N hN _
  have hG0(j:ℕ):G j 0=0:=by
    unfold G W Q
    rw [actualPackedCutoffLpDegreeRestriction,actualPackedCutoffLpDegreeRestriction,actualDegreeCutoffPackZero,actualDegreeCutoffPackZero]
    apply lp.ext;funext B
    change actualCloudDegreeRestriction (f j).1.1 0 B=0
    by_cases hc:B.card=0
    · rw [Finset.card_eq_zero.mp hc]
      simp [actualCloudDegreeRestriction,h0 j]
    · simp [actualCloudDegreeRestriction,hc]
  have hEach(n:ℕ):Tendsto (fun j=>inner ℂ (G j n) (f j).1.2+inner ℂ (G j n) source) atTop (𝓝 0):=by
    by_cases hn:n=0
    · subst n
      simp [hG0]
    · have hn':0<n:=by omega
      let q:=fun z=>P n z^2
      have hq:Measurable q:=(hP n).pow_const 2
      have hb:∀z,0≤q z∧q z≤1:=fun z=>⟨sq_nonneg _,by nlinarith [(hB n z).1,(hB n z).2,mul_nonneg (hB n z).1 (sub_nonneg.mpr (hB n z).2)]⟩
      have hgap:∀z,q z≠0→δ≤physicalMomentumRadius z:=by
        intro z hz
        apply hGap n hn' z
        intro he;exact hz (by simp [q,he])
      let C:=Real.pi^2/(4*δ^2)
      let r:=fun z=>q z/(C*scalarTorusSymbol z)
      obtain ⟨hr,hRb,_⟩:=actualPalmFixedCutoffGapFactor n hn' δ hδ q hq hb hgap 0
      have hRgap:∀z:UnitTorus2,physicalMomentumRadius z<δ → r z=0:=by
        intro z hz
        have hq0:q z=0:=by by_contra he;exact (not_le.mpr hz) (hgap z he)
        simp [r,hq0]
      obtain ⟨T,hT⟩:=actualPalmEnergyGappedExtractionExtension ρ hρ hρ1 p hp hpos hx hy n hn' r hr hRb δ hδ hRgap
      let A:=fun j=> ((C:ℂ) • actualFixedCutoffLp n hn' r hr hRb (f j).1.1:GlobalCloudL2)
      let Gp:ℕ→actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos:=fun j=>⟨actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f j),
        actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos (f j).1 (f j).2⟩
      have hGp:Tendsto Gp atTop (𝓝 u):=tendsto_subtype_rng.mpr hf
      have hA (j:ℕ):A j=(C:ℂ) • T (Gp j):=by exact congrArg (fun x:GlobalCloudL2=>(C:ℂ) • x) (hT (f j).1 (f j).2).symm
      have hlim:Tendsto A atTop (𝓝 ((C:ℂ) • T u)):=((T.continuous.tendsto u).comp hGp).const_smul _ |>.congr (fun j=>(hA j).symm)
      have hAh(j:ℕ):∀B,B.card≠n→A j B=0:=by
        intro B hB
        unfold A
        rw [lp.coeFn_smul,Pi.smul_apply,actualFixedCutoffLpHomogeneous _ _ _ _ _ _ _ hB,smul_zero]
      have hEq (j:ℕ):actualPalmTotalShiftLaplacian (A j)=G j n:=by
        obtain ⟨hr',hb',H⟩:=actualPalmFixedCutoffGapFactor n hn' δ hδ q hq hb hgap (f j).1.1
        unfold A
        rw [H]
        unfold G W Q
        rw [actualPackedCutoffLpSquared,actualPackedCutoffLpDegreeRestriction,actualDegreeCutoffPackPos n hn',
          actualFixedCutoffLpDegreeRestriction n hn']
      have h:=actualPalmMovingShiftWeakTest n (fun j=>(f j).1.2) source (hWeak n hn') (hUniform n hn') A hAh _ hlim
      exact h.congr (fun j=>by rw [hEq])
  have hsum:Tendsto (fun j=>∑n∈Finset.range (N+1),(inner ℂ (G j n) (f j).1.2+inner ℂ (G j n) source)) atTop (𝓝 (∑n∈Finset.range (N+1),(0:ℂ))):=
    tendsto_finset_sum _ fun n _=>hEach n
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr (fun j=>?_ )
  rw [Finset.sum_add_distrib,←sum_inner,←sum_inner]
  rw [show (∑n∈Finset.range (N+1),G j n)=W j from actualCloudDegreeLpFiniteSum N _ (hW j)]

#print axioms actualPalmPackedCutoffFiniteDegree
#print axioms actualPalmMovingPackedWeakTest
end
end ASEPTwoPin
