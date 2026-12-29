import ASEPActualPalmPinnedCompletedUniformCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmPinnedCompletedUniformSquaredCutoff (ρ c γ C:ℝ) (hc:0<c) (hγ:0<γ) (hγ1:γ≤1) (hC:0<C) (hC1:C≤1)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (tag:TaggedShiftKind) (htag:tag=.horizontalForward∨tag=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (f:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p hp hpos hx hy (f i)) atTop (𝓝 r))
:
    let P:=fun i n:ℕ=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (P i n) (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n) (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    ActualDoubleUniformCutoffVanishing (fun i j m=>(actualPhysicalPinnedAnchorForm ρ tag
      (F i (m+2) (F i (m+2) (u j (m+2)))) (u j (m+2))).re):=by
  intro P F u
  let χ1s:=fun x=>χ1 x^2
  let χ2s:=fun x=>χ2 x^2
  have h1s:ContinuousAt χ1s 0:=h1.pow 2
  have h2s:ContinuousAt χ2s 0:=h2.pow 2
  have hz1s:χ1s 0=1:=by simp [χ1s,hz1]
  have hz2s:χ2s 0=1:=by simp [χ2s,hz2]
  have hm1s:Measurable χ1s:=hm1.pow_const 2
  have hm2s:Measurable χ2s:=hm2.pow_const 2
  have H:=actualPalmPinnedCompletedUniformCutoff ρ c γ C hc hγ hγ1 hC hC1 hρ hρ1 p hp hpos hx hy tag htag
    χ1s χ2s h1s h2s hm1s hm2s hz1s hz2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) f r hr
  have he (i j n:ℕ):F i n (F i n (u j n))=
      actualDegreeCutoffPack n
        (actualCutoffTorusSymbol χ1s χ2s γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1s χ2s hm1s hm2s γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_bound χ1s χ2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C ((i+1:ℕ):ℝ) n) (u j n):=by
    apply lp.ext
    have hUn:Summable fun B:Finset Site=>‖u j n B‖^2:=by simpa using (lp.memℓp (u j n)).summable (by norm_num)
    exact actualDoubleLogSquaredCutoff χ1 χ2 hm1 hm2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n (u j n) hUn
  intro ε hε
  obtain ⟨N,hN⟩:=H ε hε
  refine ⟨N,fun i hi j hj I=>?_⟩
  apply le_trans ?_ (hN i hi j hj I)
  apply Finset.sum_le_sum
  intro m _
  dsimp only
  rw [he]
  let s:ℂ:=actualDoubleLogPlateauScalar χ1s χ2s γ ((i+1:ℕ):ℝ) (m+2)
  have hs:s.im=0:=by unfold s actualDoubleLogPlateauScalar;exact Complex.ofReal_im _
  have hdiag: (actualPhysicalPinnedAnchorForm ρ tag (s • u j (m+2)) (u j (m+2))).re=0:=by
    rw [actualPhysicalPinnedAnchorFormScale,Complex.mul_re,hs,actualPhysicalPinnedAnchorFormDiagonal ρ tag (m+1) _ (actualCloudDegreeLpHomogeneous _ _) htag];ring
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply le_trans ?_ (Complex.abs_re_le_norm _)
  rw [actualPhysicalPinnedAnchorFormSub,Complex.sub_re,hdiag,sub_zero]

#print axioms actualPalmPinnedCompletedUniformSquaredCutoff
end
end ASEPTwoPin
