import ASEPActualPalmPinnedAnchorGlobalCutoffStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPinnedAnchorSquaredCutoffGlobalStrong (ρ:ℝ) (j:TaggedShiftKind) (hj:j=.horizontalForward∨j=.verticalForward)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (g:ℕ→GlobalCloudL2) (hG:∀m B,B.card≠m+2→g m B=0)
    (hE:(∑'m,complexExchangeEnergy (m+2) (g m))≠⊤):
    let p:=fun (i m:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) (m+2)
    let hp:=fun (i m:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) (m+2)
    let hb:=fun (i m:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) (m+2)
    let F:=fun i m=>actualFixedCutoffLp (m+2) (by omega) (p i m) (hp i m) (hb i m)
    Tendsto (fun i=>∑'m,|(actualPhysicalPinnedAnchorForm ρ j (F i m (F i m (g m))) (g m)).re|) atTop (𝓝 0):=by
  intro p hp hb F
  let χ1s:=fun x=>χ1 x^2
  let χ2s:=fun x=>χ2 x^2
  have h1s:ContinuousAt χ1s 0:=h1.pow 2
  have h2s:ContinuousAt χ2s 0:=h2.pow 2
  have h1z:χ1s 0=1:=by simp [χ1s,hχ1]
  have h2z:χ2s 0=1:=by simp [χ2s,hχ2]
  have h1m:Measurable χ1s:=hm1.pow_const 2
  have h2m:Measurable χ2s:=hm2.pow_const 2
  have H:=actualPinnedAnchorCutoffGlobalStrong ρ j hj χ1s χ2s h1s h2s h1m h2m h1z h2z
    (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C hγ hγ1 hc hC g hG hE
  have he (i m:ℕ):F i m (F i m (g m))=
      actualFixedCutoffLp (m+2) (by omega)
        (actualCutoffTorusSymbol χ1s χ2s γ c C (i:ℝ) (m+2))
        (actualCutoffTorusSymbol_measurable χ1s χ2s h1m h2m γ c C (i:ℝ) (m+2))
        (actualCutoffTorusSymbol_bound χ1s χ2s (actualSquaredCutoffBound χ1 hb1) (actualSquaredCutoffBound χ2 hb2) γ c C (i:ℝ) (m+2)) (g m):=by
    apply lp.ext
    have hGm:Summable fun B:Finset Site=>‖g m B‖^2:=by simpa using (lp.memℓp (g m)).summable (by norm_num)
    have h:=actualDoubleLogSquaredCutoff χ1 χ2 hm1 hm2 hb1 hb2 γ c C (i:ℝ) (m+2) (g m) hGm
    simpa only [actualDegreeBoundedCutoff,show 0<m+2 by omega,dif_pos] using h
  simp_rw [he]
  exact H

#print axioms actualPinnedAnchorSquaredCutoffGlobalStrong
end
end ASEPTwoPin
