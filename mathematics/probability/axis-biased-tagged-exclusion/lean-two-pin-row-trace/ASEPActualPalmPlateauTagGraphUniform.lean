import ASEPActualPalmPlateauTagGraphStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1800000

theorem actualPalmPlateauTagGraphUniform (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) 
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) 
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (k:Fin 4):
    ∃ K:ℝ,∀ (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
      (b:ℕ→GlobalCloudL2×GlobalCloudL2) (hb':∀i,b i∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (he:∀i n:ℕ,∀hn:0<n,actualCloudDegreeLpRestriction (b i).1 n=
      actualFixedCutoffLp n hn (actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n) a.1)
    (i:ℕ),
      ‖actualPalmTagArrowRestriction k (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (b i) (hb' i))-
        actualPalmTagArrowRestriction k (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha)‖≤
        K*‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha‖:=by
  let j:=actualNearestTagKind k
  let x:=squeezeSite (actualPalmDirection j)
  obtain ⟨K,hK,hKb⟩:=actualPalmVacancyCutoffTrueUniform χ1 χ2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ.le hρ1 j x r hr hrtail hhigh
  let d:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
  have hd:0<d:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
  refine ⟨Real.sqrt (K.toReal*(p k*(500/(2*d))+1)),?_⟩
  intro a ha b hb' he i
  let u:=actualCloudDegreeRestriction a.1
  let hu:=fun n=>actualReferenceVecL2 (actualCloudDegreeLpRestriction a.1 n)
  have hcard:∀n B,B.card≠n→u n B=0:=by intro n B hB;simp [u,actualCloudDegreeRestriction,hB]
  have hE:(∑'n,complexExchangeEnergy n (u n))≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  have hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ x (actualPalmFullTaggedCoefficients j u) B‖^2:=by
    unfold u
    rw [actualPalmFullTagDegreeRestriction]
    exact actualPalmTagMarkSummable ρ hρ.le hρ1.le j a.1
  let q:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
  let hq:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
  let hqB:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
  let Fu:=fun i n=>actualDegreeBoundedCutoff n (q i n) (hq i n) (hqB i n) (u n) (hu n)
  let G:=actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
  let T:=actualPalmTagArrowRestriction k
  have hmass (i:ℕ):ENNReal.ofReal (‖T (G (b i) (hb' i))-T (G a ha)‖^2)=
      ENNReal.ofReal (p k)*(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ x (actualPalmFullTaggedCoefficients j (fun n B=>Fu i n B-u n B)) B‖^2)):=by
    rw [←map_sub,←actualPalmArrowGradientGraphSub ρ hρ hρ1 p hp hpos (b i) a (hb' i) ha]
    change ENNReal.ofReal (‖T (G (b i-a) _)‖^2)=_
    rw [actualPalmTagGraphRestrictionMass ρ hρ hρ1 p hp hpos]
    unfold actualPalmTaggedMarkOperator
    change ENNReal.ofReal (p k)*(∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ x (actualPalmTaggedDifference j ((b i).1-a.1:GlobalCloudL2)) B‖^2))=_
    rw [lp.coeFn_sub,show ((↑(b i).1:Finset Site→ℂ)-↑a.1)=(fun B=>(b i).1 B-a.1 B) by rfl,actualPalmVacancyPlateauTagDifference ρ j x (q i) (hq i) (hqB i) a.1 (b i).1 (he i)]

  let E:ℝ≥0∞:=∑'n,complexExchangeEnergy n (u n)
  let W:ℝ≥0∞:=∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ x (actualPalmFullTaggedCoefficients j u) B‖^2)
  have hWfin:W≠⊤:=by unfold W;rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hW];finiteness
  have hEb:E.toReal≤(500/(2*d))*‖G a ha‖^2:=by
    have h: d*E.toReal≤500*actualPalmGraphEnergy a:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).2
    rw [actualPalmArrowGradientClosedGraphExact] 
    have hh:E.toReal≤(500/d)*actualPalmGraphEnergy a:=by rw [div_mul_eq_mul_div,le_div_iff₀ hd];nlinarith
    convert hh using 1
    ring
  have hWb:p k*W.toReal≤‖G a ha‖^2:=by
    have h:=actualPalmTagGraphRestrictionMass ρ hρ hρ1 p hp hpos a ha k
    change ENNReal.ofReal (‖T (G a ha)‖^2)=ENNReal.ofReal (p k)*_ at h
    unfold actualPalmTaggedMarkOperator at h
    change _=ENNReal.ofReal (p k)*(∑' B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ x (actualPalmTaggedDifference j a.1) B‖^2)) at h
    have h' : ENNReal.ofReal (‖T (G a ha)‖^2)=ENNReal.ofReal (p k)*W:=by
      unfold W u
      rw [actualPalmFullTagDegreeRestriction]
      exact h
    have hh:=congrArg ENNReal.toReal h'
    rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp k)] at hh
    rw [←hh]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (actualLpInjectionRestrictNorm (fun B:Finset Site=>(k,Sum.inr (),B)) (by intro a b h;simpa using h) (G a ha))
  have hbnd:=hKb u hu hcard hE hW (i+1) (by omega)
  have htotal:ENNReal.ofReal (‖T (G (b i) (hb' i))-T (G a ha)‖^2)≤ENNReal.ofReal (p k)*(K*(E+W)):=by
    rw [hmass]
    exact mul_le_mul_left' hbnd _
  have hh:=ENNReal.toReal_mono (show ENNReal.ofReal (p k)*(K*(E+W))≠⊤ by finiteness) htotal
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp k),ENNReal.toReal_mul,ENNReal.toReal_add hE hWfin] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (add_nonneg (mul_nonneg (hp k) (div_nonneg (by norm_num) (by positivity))) (by norm_num)))]
  calc
    _ ≤ K.toReal*(p k*E.toReal+p k*W.toReal) := hh.trans_eq (by ring)
    _ ≤ K.toReal*(p k*((500/(2*d))*‖G a ha‖^2)+‖G a ha‖^2) := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hEb (hp k)) hWb) ENNReal.toReal_nonneg
    _ = _ := by ring
#print axioms actualPalmPlateauTagGraphUniform
end
end ASEPTwoPin
