import ASEPFiniteRangeTaggedProxyDisplacementIdentity
import ASEPFiniteRangeReferenceCorrectorMassPrimitiveNegligible
import ASEPFiniteRangeCoreDualGridErrorNegligible
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeTaggedProxyDisplacementPathApprox (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (q0:Fin 4→ℝ) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q0 i≠0)
    (q:ℕ→GlobalCloudL2×GlobalCloudL2) (hq:∀n,q n∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (hfirst:∀n,(q n).1=actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q0 k)
    (u:ASEPFiniteRangeArrowL2 D) (l:GlobalCloudL2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (q n) (hq n)) atTop (𝓝 u))
    (hL:Tendsto (fun n=>(q n).2) atTop (𝓝 l)) (b:GlobalCloudL2)
    (hMove:∀δ:ℝ,0<δ→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ (asepFiniteRangeDriftCloud ρ D p k+(q n).2-(actualPalmCorrectorGridMass n:ℂ) • (q n).1-b) g.1‖≤δ*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (ε:ℝ) (hε:0<ε):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let M:=fun n=>asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos (q n) (hq n)
    let F:=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp b)
    Tendsto (fun n:ℕ=>μ {a|∃t:NNReal,t≤(((n+1)^10:ℕ):NNReal)∧ε*actualPalmCorrectorGridScale n <
      |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a-(M n t a+F t a)|}) atTop (𝓝 0):=by
  intro μ M F
  let N:=fun n:ℕ=>(((n+1)^10:ℕ):NNReal)
  let S:=actualPalmCorrectorGridScale
  let E:=fun n=>asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p hp hpos (q n) (hq n)
  let B:=fun n=>asepFiniteRangeDriftCloud ρ D p k+(q n).2-(actualPalmCorrectorGridMass n:ℂ) • (q n).1
  let U:=fun n=> (actualPalmCorrectorGridMass n:ℂ) • (q n).1
  let A:=asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1
  let P:=fun n=>{a|∃t:NNReal,t≤N n∧ε/4*S n < |E n t a|}
  let R:=fun n=>{a|∃t:NNReal,t≤N n∧ε/4*S n < |A (B n-b) t a|}
  let K:=fun n=>{a|∃t:NNReal,t≤N n∧ε/4*S n < |A (U n) t a|}
  have hP:Tendsto (fun n=>μ (P n)) atTop (𝓝 0):=asepFiniteRangeReferenceCorrectorEndpointNegligible D hD ρ hρ hρ1 p hp hpos q0 k hv q hq hfirst u l hU hL (ε/4) (by positivity)
  have hR:Tendsto (fun n=>μ (R n)) atTop (𝓝 0):=asepFiniteRangeCoreDualGridErrorNegligible D hD hSym ρ hρ hρ1 p hp hpos B b hMove (ε/4) (by positivity)
  have hK:Tendsto (fun n=>μ (K n)) atTop (𝓝 0):=by
    have H:=asepFiniteRangeReferenceCorrectorMassPrimitiveNegligible D hD ρ hρ hρ1 p hp hpos q0 k hv (ε/4) (by positivity)
    apply H.congr
    intro n
    unfold K U N S A
    rw [hfirst n]
  have H (n:ℕ):μ {a|∃t:NNReal,t≤N n∧ε*S n <
      |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a-(M n t a+F t a)|}
      ≤μ (P n)+μ (R n)+μ (K n):=by
    apply le_trans (b:=μ ((P n∪R n)∪K n)) _ ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
    apply measure_mono_ae
    filter_upwards [asepFiniteRangeTaggedProxyDisplacementIdentity D hD ρ hρ hρ1 p hp hpos k n (q n) (hq n),
      asepFiniteRangeCloudGraphEndpointFixedAE D hD ρ hρ hρ1 p hp hpos (q n) (hq n) 0,
      asepFiniteRangeCloudEnvAdditiveSubAllAE D hD ρ hρ hρ1 p hp hpos (B n) b] with a hI hE hA ha
    obtain ⟨t,ht,hbad⟩:=ha
    by_contra hn
    have h1:|E n t a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inl (Or.inl ⟨t,ht,h⟩))
    have h0:|E n 0 a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inl (Or.inl ⟨0,zero_le _,h⟩))
    have h2:|A (B n-b) t a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inl (Or.inr ⟨t,ht,h⟩))
    have h3:|A (U n) t a|≤ε/4*S n:=le_of_not_gt fun h=>hn (Or.inr ⟨t,ht,h⟩)
    have he:=hI t
    change asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a=
      M n t a+A (B n) t a+A (U n) t a-E n t a+asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (q n).1 a 0 at he
    change E n 0 a=asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (q n).1 a 0 at hE
    have hAt:=hA t
    change A (B n-b) t a=A (B n) t a-A b t a at hAt
    have hf:F t a=A b t a:=asepFiniteRangeCloudEnvAdditiveRealProjection D ρ hρ hρ1 b t a
    have hde:asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k t a-asepFiniteRangeMarkedAxisRawMartingale D p k t a-(M n t a+F t a)=
      A (B n-b) t a+A (U n) t a-E n t a+E n 0 a:=by linarith only [he,hE,hAt,hf]
    rw [hde] at hbad
    have H1:=abs_add_le (A (B n-b) t a) (A (U n) t a)
    have H2:=abs_sub_le (A (B n-b) t a+A (U n) t a) 0 (E n t a)
    simp only [sub_zero,zero_sub,abs_neg] at H2
    have H3:=abs_add_le (A (B n-b) t a+A (U n) t a-E n t a) (E n 0 a)
    linarith
  have hL:Tendsto (fun n=>μ (P n)+μ (R n)+μ (K n)) atTop (𝓝 0):=by simpa using (hP.add hR).add hK
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL (Eventually.of_forall fun _=>zero_le _) (Eventually.of_forall H)

#print axioms asepFiniteRangeTaggedProxyDisplacementPathApprox
end
end ASEPTwoPin
