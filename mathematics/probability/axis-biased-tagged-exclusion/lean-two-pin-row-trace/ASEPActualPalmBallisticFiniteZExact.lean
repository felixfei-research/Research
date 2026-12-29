import ASEPActualPalmBallisticWholeNonStripRemainderBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualCloudDegreeRestrictionAbove (m n:ℕ) (u:GlobalCloudL2) (hu:actualDegreeAtMost m u) (hn:m<n):
    actualCloudDegreeLpRestriction u n=0:=by
  apply lp.ext;funext B
  by_cases h:B.card=n
  · change actualCloudDegreeRestriction u n B=0
    simp [actualCloudDegreeRestriction,h,hu B (by omega)]
  · exact actualCloudDegreeLpHomogeneous u n B h

theorem actualBallisticDegreeZZero (n:ℕ) (hn:0<n) (lam t w α ρ δ:ℝ)
    (hlam:0<lam) (ht:1≤t) (hα:0≤α) (v:Fin 2→ℝ):
    actualDegreeBallisticZ n hn lam t w α ρ δ hlam ht v (0:GlobalCloudL2)=0:=by
  apply le_antisymm _ (zero_le _)
  have h:∀B:Finset Site,B.card≠n→(0:GlobalCloudL2) B=0:=fun _ _=>rfl
  have he:=(actualBallisticDegreeZLeFull n hn lam t w α ρ δ hlam ht hα v (0:GlobalCloudL2)).trans
    (actualBallisticFullZPositiveMassBound n hn lam t w α ρ hlam ht hα v 0 h)
  simpa using he

theorem actualPalmBallisticFiniteDegreeZSum (m:ℕ) (lam T q α ρ:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0≤α)
    (v:Fin 2→ℝ) (f:GlobalCloudL2) (hf:actualDegreeAtMost m f):
    let u:=fun n=>actualCloudDegreeLpRestriction f n
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) v (u (k+1))
    (∑'k:ℕ,Z k)=∑k∈Finset.range m,Z k:=by
  intro u x t w ht Z
  apply tsum_eq_sum
  intro k hk
  have h:m<k+1:=by have hN:¬k<m:=fun h=>hk (Finset.mem_range.mpr h);omega
  unfold Z u
  rw [actualCloudDegreeRestrictionAbove m (k+1) f hf h]
  exact actualBallisticDegreeZZero (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ 8 hlam (ht (k+1)) hα v

theorem actualPalmGraphRemainderNonStripExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (g f:GlobalCloudL2×GlobalCloudL2):
    actualPalmGraphSkewRemainderPair ρ (actualPalmTaggedVelocity p) g f=
      actualPalmNonStripGraphPair ρ hρ hρ1 p g f+((actualPalmTaggedVelocity p 1:ℝ):ℂ)/2*actualStripCyclePair ρ hρ.le hρ1.le g.1 f.1:=by
  unfold actualPalmGraphSkewRemainderPair actualPalmNonStripGraphPair actualPalmGraphSymmetricPair actualPalmGraphSkewPair
  rw [actualPalmMergedDriftCLM_apply]
  ring

#print axioms actualCloudDegreeRestrictionAbove
#print axioms actualBallisticDegreeZZero
#print axioms actualPalmBallisticFiniteDegreeZSum
#print axioms actualPalmGraphRemainderNonStripExact
end
end ASEPTwoPin
