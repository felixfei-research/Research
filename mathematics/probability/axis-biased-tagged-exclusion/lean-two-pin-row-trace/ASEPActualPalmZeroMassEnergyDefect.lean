import ASEPActualPalmZeroMassWeakEquation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmFullResolventEnergyDefect (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℕ→ℝ) (hlam:∀n,0<lam n)
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (u:ActualPalmArrowL2)
    (hlim:∀v:ActualPalmArrowL2,Tendsto (fun n=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
      (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1)) atTop (𝓝 (inner ℂ v u))):
    let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
    let G:=fun n=>actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f n)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
    ∃ v∈actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos,
      (∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
        inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ source g.1)∧
      0≤(inner ℂ v u).re-‖u‖^2/2 ∧
      Tendsto (fun n=>lam n*‖(f n).1‖^2+‖u-G n‖^2/2) atTop
        (𝓝 ((inner ℂ v u).re-‖u‖^2/2)):=by
  intro f G
  let hf:=fun n=>(actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
  obtain ⟨v,hv,hvEq,hvlim⟩:=actualPalmEnergyDualWeakPairing ρ hρ hρ1 p hp hpos B hB source hDual f hf u hlim
  have hsrc: Tendsto (fun n=>(inner ℂ source (f n).1).re) atTop (𝓝 (inner ℂ v u).re):=
    Complex.continuous_re.continuousAt.tendsto.comp hvlim
  have hweak:Tendsto (fun n=>(inner ℂ u (G n)).re) atTop (𝓝 (‖u‖^2)):=by
    have h:=Complex.continuous_re.continuousAt.tendsto.comp (hlim u)
    change Tendsto (fun n=>(inner ℂ u (G n)).re) atTop (𝓝 (inner ℂ u u).re) at h
    have hh:(inner ℂ u u).re=‖u‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) u
    rw [hh] at h
    exact h
  have heq(n:ℕ):lam n*‖(f n).1‖^2+‖u-G n‖^2/2=
      (inner ℂ source (f n).1).re-(inner ℂ u (G n)).re+‖u‖^2/2:=by
    have h:=congrArg (fun x:GlobalCloudL2=>(inner ℂ (f n).1 x).re)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).2
    change (inner ℂ (f n).1 ((lam n:ℂ) • (f n).1-(f n).2)).re=_ at h
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at h
    change ((lam n:ℂ) * (‖(f n).1‖:ℂ) ^ 2 - inner ℂ (f n).1 (f n).2).re = (inner ℂ (f n).1 source).re at h
    rw [←inner_conj_symm (f n).1 source] at h
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re] at h
    have henergy:‖G n‖^2=2*actualPalmGraphEnergy (f n):=
      actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos (f n) (hf n)
    rw [norm_sub_sq (𝕜:=ℂ)]
    unfold actualPalmGraphEnergy at henergy
    have hh:((‖(f n).1‖:ℂ)^2).re=‖(f n).1‖^2:=by rw [←Complex.ofReal_pow,Complex.ofReal_re]
    rw [hh] at h
    change lam n*‖(f n).1‖^2+(‖u‖^2-2*(inner ℂ u (G n)).re+‖G n‖^2)/2=_
    linarith
  have hl: Tendsto (fun n=>lam n*‖(f n).1‖^2+‖u-G n‖^2/2) atTop
      (𝓝 ((inner ℂ v u).re-‖u‖^2/2)):=by
    have h:=(hsrc.sub hweak).add (tendsto_const_nhds (x:=‖u‖^2/2))
    have H:=h.congr' (Eventually.of_forall (fun n=>(heq n).symm))
    convert H using 2 <;> ring
  refine ⟨v,hv,hvEq,?_,hl⟩
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hl (Eventually.of_forall (fun n=>by have:=hlam n;positivity))

#print axioms actualPalmFullResolventEnergyDefect
end
end ASEPTwoPin
