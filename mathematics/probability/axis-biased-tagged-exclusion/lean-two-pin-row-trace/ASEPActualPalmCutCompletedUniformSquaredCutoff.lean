import ASEPActualPalmCutCompletedUniformCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmCutCompletedUniformSquaredCutoff (ρ c γ C:ℝ) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (tag:TaggedShiftKind) (htag:tag=.horizontalForward∨tag=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
:
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ∀ε:ℝ,0<ε→∃N:ℕ,∀i≥N,∀j≥N,∀I:Finset ℕ,
      (∑k∈I,‖actualPalmCutRaiseForm tag (u j (k+1)) (F i (k+2) (F i (k+2) (u j (k+2))))-
        actualPalmCutRaiseForm tag (F i (k+1) (F i (k+1) (u j (k+1)))) (u j (k+2))‖)≤ε:=by
  intro P F u
  let χ1s:=fun x=>χ1 x^2
  let χ2s:=fun x=>χ2 x^2
  have h1s:ContinuousAt χ1s 0:=h1.pow 2
  have h2s:ContinuousAt χ2s 0:=h2.pow 2
  have hz1s:χ1s 0=1:=by simp [χ1s,hz1]
  have hz2s:χ2s 0=1:=by simp [χ2s,hz2]
  have hm1s:Measurable χ1s:=hm1.pow_const 2
  have hm2s:Measurable χ2s:=hm2.pow_const 2
  have H:=actualPalmCutCompletedUniformCutoff ρ c γ C hc hγ hγ1 hC hρ hρ1 p hp hpos hx hy tag htag
    χ1s χ2s h1s h2s hm1s hm2s hz1s hz2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) (2*M1) (2*M2)
    (by positivity) (by positivity) (actualCutoffSquaredLip χ1 hb1 M1 hM1 hLip1) (actualCutoffSquaredLip χ2 hb2 M2 hM2 hLip2)
    f r hr
  have he (i j n:ℕ):F i n (F i n (u j n))=
      actualDegreeCutoffPack n
        (actualCutoffTorusSymbol χ1s χ2s γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1s χ2s hm1s hm2s γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_bound χ1s χ2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C ((i+1:ℕ):ℝ) n) (u j n):=by
    apply lp.ext
    have hUn:Summable fun B:Finset Site=>‖u j n B‖^2:=by simpa using (lp.memℓp (u j n)).summable (by norm_num)
    exact actualDoubleLogSquaredCutoff χ1 χ2 hm1 hm2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n (u j n) hUn
  simp_rw [he]
  exact H

#print axioms actualPalmCutCompletedUniformSquaredCutoff
end
end ASEPTwoPin
