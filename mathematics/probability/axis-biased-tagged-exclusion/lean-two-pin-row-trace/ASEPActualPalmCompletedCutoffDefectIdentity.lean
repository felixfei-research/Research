import ASEPActualPalmSymmetricArrowRealPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4500000

theorem actualPalmCompletedCutoffDefectIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (source:GlobalCloudL2) (u v:ActualPalmArrowL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ source g.1)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hF:Tendsto (fun j=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f j)) atTop (𝓝 u))
    (a:ℕ→ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (b:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hA:∀i,Tendsto (a i) atTop (𝓝 (b i)))
    (hB:Tendsto (fun i=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (b i)) atTop (𝓝 u))
    (hWeak:∀i,Tendsto (fun j=>inner ℂ (a i j).1.1 (f j).1.2+inner ℂ (a i j).1.1 source) atTop (𝓝 0))
    (hSkew:∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,|(actualPalmGraphSkewPair (f j).1 (a i j).1).re|≤ε):
    (inner ℂ v u).re=‖u‖^2/2:=by
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let D:=fun i=>(inner ℂ (G (b i)) u).re/2-(inner ℂ (b i).1.1 source).re
  have hSkewLim(i:ℕ):Tendsto (fun j=>(actualPalmGraphSkewPair (a i j).1 (f j).1).re) atTop (𝓝 (D i)):=by
    have h0:=Complex.continuous_re.continuousAt.tendsto.comp (hWeak i)
    have h0':Tendsto (fun j=>(inner ℂ (a i j).1.1 (f j).1.2+inner ℂ (a i j).1.1 source).re) atTop (𝓝 0):=by simpa using h0
    have hA':Tendsto (fun j=>G (a i j)) atTop (𝓝 (G (b i))):=(G.continuous.tendsto _).comp (hA i)
    have hPair:=Complex.continuous_re.continuousAt.tendsto.comp (hA'.inner hF)
    have hPair':Tendsto (fun j=>(inner ℂ (G (a i j)) (G (f j))).re/2) atTop (𝓝 ((inner ℂ (G (b i)) u).re/2)):=hPair.div_const 2
    have hSrc:Tendsto (fun j=>(inner ℂ (a i j).1.1 source).re) atTop (𝓝 ((inner ℂ (b i).1.1 source).re)):=
      Complex.continuous_re.continuousAt.tendsto.comp
        (((continuous_fst.comp continuous_subtype_val).inner continuous_const).tendsto (b i) |>.comp (hA i))
    have H:∀j,(actualPalmGraphSkewPair (a i j).1 (f j).1).re=
      (inner ℂ (a i j).1.1 (f j).1.2+inner ℂ (a i j).1.1 source).re+
      (inner ℂ (G (a i j)) (G (f j))).re/2-(inner ℂ (a i j).1.1 source).re:=by
      intro j
      have h:=actualPalmGraphGeneratorRealSplit ρ hρ hρ1 p hp hpos (a i j) (f j)
      rw [Complex.add_re]
      linarith
    have hh:=(h0'.add hPair').sub hSrc
    simpa only [zero_add,D] using hh.congr (fun j=>(H j).symm)
  have hDlim:Tendsto D atTop (𝓝 0):=by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩:=hSkew (ε/2) (by positivity)
    refine ⟨N,fun i hi=>?_⟩
    have hAbs:=continuous_abs.continuousAt.tendsto.comp (hSkewLim i)
    have hle:|D i|≤ε/2:=by
      apply le_of_tendsto hAbs
      apply eventually_atTop.mpr
      refine ⟨N,fun j hj=>?_⟩
      have H:=hN i hi j hj
      rw [actualPalmGraphSkewPairConj (f j).1 (a i j).1,Complex.neg_re,abs_neg,Complex.star_def,Complex.conj_re] at H
      exact H
    rw [Real.dist_eq,sub_zero]
    linarith
  have hDualRe(i:ℕ):(inner ℂ (b i).1.1 source).re=(inner ℂ v (G (b i))).re:=by
    rw [←inner_conj_symm (b i).1.1 source,Complex.conj_re]
    exact (congrArg Complex.re (hDual (b i).1 (b i).2)).symm
  have h1:=Complex.continuous_re.continuousAt.tendsto.comp (hB.inner (tendsto_const_nhds (x:=u)))
  have h2:=Complex.continuous_re.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=v)).inner hB)
  have hD':Tendsto D atTop (𝓝 ((inner ℂ u u).re/2-(inner ℂ v u).re)):=
    ((h1.div_const 2).sub h2).congr (fun i=>by unfold D;rw [hDualRe];rfl)
  have he:=tendsto_nhds_unique hD' hDlim
  have H:(inner ℂ u u).re=‖u‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [H] at he
  linarith

#print axioms actualPalmCompletedCutoffDefectIdentity
end
end ASEPTwoPin
