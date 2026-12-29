import ASEPActualPalmTaggedProxyDisplacementIdentity
import ASEPActualPalmTaggedCorrectorMassPrimitiveNegligible
import ASEPActualPalmTaggedResidualGridErrorNegligible
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmTaggedProxyDisplacementPathApprox (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let q:=actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k
    let M:=fun n=>actualPalmCloudGraphM ρ hρ hρ1 p hp hpos (q n) (actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 p hp hpos k n)
    let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
    let F:=actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp b)
    Tendsto (fun n:ℕ=>μ {a|∃t:NNReal,t≤(((n+1)^10:ℕ):NNReal)∧ε*actualPalmCorrectorGridScale n <
      |actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a-(M n t a+F t a)|}) atTop (𝓝 0):=by
  intro μ q M b F
  let N:=fun n:ℕ=>(((n+1)^10:ℕ):NNReal)
  let S:=actualPalmCorrectorGridScale
  let E:=actualPalmTaggedCorrectorEndpointVersion ρ hρ hρ1 p hp hpos k
  let B:=fun n=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) k
  let U:=fun n=> (actualPalmCorrectorGridMass n:ℂ) • (q n).1
  let A:=actualPalmCloudEnvAdditive ρ hρ hρ1
  let P:=fun n=>{a|∃t:NNReal,t≤N n∧ε/4*S n < |E n t a|}
  let R:=fun n=>{a|∃t:NNReal,t≤N n∧ε/4*S n < |A (B n-b) t a|}
  let K:=fun n=>{a|∃t:NNReal,t≤N n∧ε/4*S n < |A (U n) t a|}
  have hP:Tendsto (fun n=>μ (P n)) atTop (𝓝 0):=actualPalmTaggedCorrectorEndpointNegligible ρ hρ hρ1 p hp hpos k hv (ε/4) (by positivity)
  have hR:Tendsto (fun n=>μ (R n)) atTop (𝓝 0):=actualPalmTaggedResidualGridErrorNegligible ρ hρ hρ1 p hp hpos hx hy k hv (ε/4) (by positivity)
  have hK:Tendsto (fun n=>μ (K n)) atTop (𝓝 0):=actualPalmTaggedCorrectorMassPrimitiveNegligible ρ hρ hρ1 p hp hpos k hv (ε/4) (by positivity)
  have H (n:ℕ):μ {a|∃t:NNReal,t≤N n∧ε*S n <
      |actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a-(M n t a+F t a)|}
      ≤μ (P n)+μ (R n)+μ (K n):=by
    apply le_trans (b:=μ ((P n∪R n)∪K n)) _ ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
    apply measure_mono_ae
    filter_upwards [actualPalmTaggedProxyDisplacementIdentity ρ hρ hρ1 p hp hpos k n,
      actualPalmCloudGraphEndpointFixedAE ρ hρ hρ1 p hp hpos (q n) (actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 p hp hpos k n) 0,
      actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos (B n) b] with a hI hE hA ha
    obtain ⟨t,ht,hbad⟩:=ha
    by_contra hn
    have h1:|E n t a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inl (Or.inl ⟨t,ht,h⟩))
    have h0:|E n 0 a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inl (Or.inl ⟨0,zero_le _,h⟩))
    have h2:|A (B n-b) t a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inl (Or.inr ⟨t,ht,h⟩))
    have h3:|A (U n) t a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inr ⟨t,ht,h⟩)
    have he:=hI t
    change actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a=
      M n t a+A (B n) t a+A (U n) t a-E n t a+actualPalmCloudEnvObs ρ hρ hρ1 (q n).1 a 0 at he
    change E n 0 a=actualPalmCloudEnvObs ρ hρ hρ1 (q n).1 a 0 at hE
    have hAt:=hA t
    change A (B n-b) t a=A (B n) t a-A b t a at hAt
    have hf:F t a=A b t a:=actualPalmCloudEnvAdditiveRealProjection ρ hρ hρ1 b t a
    have hde:actualPalmMarkedCenteredAxisDisplacement ρ p k t a-actualPalmMarkedAxisRawMartingale p k t a-(M n t a+F t a)=
      A (B n-b) t a+A (U n) t a-E n t a+E n 0 a:=by linarith only [he,hE,hAt,hf]
    rw [hde] at hbad
    have H1:=abs_add_le (A (B n-b) t a) (A (U n) t a)
    have H2:=abs_sub_le (A (B n-b) t a+A (U n) t a) 0 (E n t a)
    simp only [sub_zero,zero_sub,abs_neg] at H2
    have H3:=abs_add_le (A (B n-b) t a+A (U n) t a-E n t a) (E n 0 a)
    linarith
  have hL:Tendsto (fun n=>μ (P n)+μ (R n)+μ (K n)) atTop (𝓝 0):=by simpa using (hP.add hR).add hK
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL (Eventually.of_forall fun _=>zero_le _) (Eventually.of_forall H)

#print axioms actualPalmTaggedProxyDisplacementPathApprox
end
end ASEPTwoPin
