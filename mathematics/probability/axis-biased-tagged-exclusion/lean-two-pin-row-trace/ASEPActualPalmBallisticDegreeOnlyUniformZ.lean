import ASEPActualPalmBallisticProjectedUniformZ
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualNegativeMomentumBallEmpty (δ:ℝ) (hδ:δ<0):actualMomentumBall δ=∅:=by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩:=hx
  have h:y.1∈Icc (-δ) δ:=hy.1.1
  linarith [h.1,h.2]

theorem actualPalmNegativeGapSubmoduleExact (m:ℕ) (δ:ℝ) (hδ:δ<0):
    actualPalmFiniteFourierGapSubmodule m δ=actualPalmDegreeAtMostSubmodule m:=by
  ext f
  rw [actualPalmFiniteFourierGapSubmoduleMem,actualPalmDegreeAtMostSubmoduleMem]
  refine ⟨And.left,fun h=>⟨h,?_⟩⟩
  intro n A
  apply (actualTorusBallSpectrumZeroIff δ _).mpr
  filter_upwards [] with z hz
  rw [actualNegativeMomentumBallEmpty δ hδ] at hz
  exact False.elim hz

theorem actualPalmBallisticDegreeOnlyUniformZ (T q α ρ c γ B:ℝ)
    (hT:1≤T) (hα:0<α) (hα1:α<1) (hq:4≤q) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hB:0≤B)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hTC:∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4)):
    ∃ Cstar:ℝ,0≤Cstar∧∀(lam:ℝ)(hlam:0<lam)(m:ℕ)(f:GlobalCloudL2×GlobalCloudL2)
      (hf:f∈(actualPalmDegreeGraph ρ p m).topologicalClosure)(hF:actualDegreeAtMost m f.1)
      (source:GlobalCloudL2),
      (∀g:GlobalCloudL2,actualDegreeAtMost m g→(lam:ℂ)*inner ℂ g f.1-inner ℂ g f.2=inner ℂ g source)→
      (∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
        ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))→
      let v:=actualPalmTaggedVelocity p
      let u:=fun n=>actualCloudDegreeLpRestriction f.1 n
      let x:=fun n:ℕ=>(n:ℝ)+1
      let t:=fun n=>T*x n
      let w:=fun n=>(x n)^(-q)
      let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
      let Z:=∑'k:ℕ,actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
      Z≤ENNReal.ofReal Cstar:=by
  obtain ⟨C,hC,h⟩:=actualPalmBallisticProjectedUniformZ T q α ρ c γ B hT hα hα1 hq hc hγ hγ1 hB hρ hρ1 p hp hpos hx hy hTC
  refine ⟨C,hC,?_⟩
  intro lam hlam m f hf hF source hEq hDual
  have he:=actualPalmNegativeGapSubmoduleExact m (-1) (by norm_num)
  have hGap:f.1∈actualPalmFiniteFourierGapSubmodule m (-1):=by rw [he,actualPalmDegreeAtMostSubmoduleMem];exact hF
  exact h lam hlam m (-1) f hf hGap source (fun g hg=>hEq g ((actualPalmDegreeAtMostSubmoduleMem m g).mp (he ▸ hg))) hDual

#print axioms actualNegativeMomentumBallEmpty
#print axioms actualPalmNegativeGapSubmoduleExact
#print axioms actualPalmBallisticDegreeOnlyUniformZ
end
end ASEPTwoPin
