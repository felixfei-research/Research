import ASEPActualPalmPlateauTagIdentification
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1800000

theorem actualPalmTagMarkSummable (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (j:TaggedShiftKind) (g:GlobalCloudL2):
    Summable fun B:Finset Site=>‖actualPalmTaggedMarkOperator ρ j g B‖^2:=by
  let d:GlobalCloudL2:=⟨actualPalmTaggedDifference j g,memℓp_gen (by simpa using actualPalmTaggedDifference_l2 j g (actualReferenceVecL2 g))⟩
  exact actualReferenceVecL2 (actualVacancyPackedLp ρ hρ hρ1 (squeezeSite (actualPalmDirection j)) d)

theorem actualPalmPlateauTagGraphStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (M1 M2:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|) (hχ1:χ1 0=1) (hχ2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (γ c C:ℝ) (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (r:ℕ→ℝ) (hr:∀n,0≤r n) (hrtail:∃ N:ℕ,∀n≥N,r n≤C*actualVacancyCutoffDelta γ c n)
    (hhigh:∀n,C*actualVacancyCutoffDelta γ c n≤r n)
    (a:GlobalCloudL2×GlobalCloudL2) (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (b:ℕ→GlobalCloudL2×GlobalCloudL2) (hb':∀i,b i∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (he:∀i n:ℕ,∀hn:0<n,actualCloudDegreeLpRestriction (b i).1 n=
      actualFixedCutoffLp n hn (actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n)
        (actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n) a.1)
    (k:Fin 4):
    Tendsto (fun i=>actualPalmTagArrowRestriction k (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (b i) (hb' i))) atTop
      (𝓝 (actualPalmTagArrowRestriction k (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha))):=by
  let u:=actualCloudDegreeRestriction a.1
  let hu:=fun n=>actualReferenceVecL2 (actualCloudDegreeLpRestriction a.1 n)
  let j:=actualNearestTagKind k
  let x:=squeezeSite (actualPalmDirection j)
  have hcard:∀n B,B.card≠n→u n B=0:=by intro n B hB;simp [u,actualCloudDegreeRestriction,hB]
  have hE:(∑'n,complexExchangeEnergy n (u n))≠⊤:=(actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a ha).1
  have hW:Summable fun B:Finset Site=>‖actualVacancyBlock ρ x (actualPalmFullTaggedCoefficients j u) B‖^2:=by
    unfold u
    rw [actualPalmFullTagDegreeRestriction]
    exact actualPalmTagMarkSummable ρ hρ.le hρ1.le j a.1
  have H:=actualPalmVacancyCutoffTrueConvergence χ1 χ2 h1 h2 hm1 hm2 M1 M2 hM1 hM2 hLip1 hLip2 hχ1 hχ2 hb1 hb2 γ c C ρ hγ hγ1 hc hC hρ.le hρ1 j x u hu hcard hE hW r hr hrtail hhigh
  let q:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
  let hq:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
  let hqB:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
  let Fu:=fun i n=>actualDegreeBoundedCutoff n (q i n) (hq i n) (hqB i n) (u n) (hu n)
  have H':Tendsto (fun i=>∑'B:Finset Site,ENNReal.ofReal (‖actualVacancyBlock ρ x (actualPalmFullTaggedCoefficients j (fun n B=>Fu i n B-u n B)) B‖^2)) atTop (𝓝 0):=
    H.comp (show Tendsto (fun i:ℕ=>i+1) atTop atTop from tendsto_atTop_mono (fun i=>Nat.le_succ i) tendsto_id)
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
  have hM:Tendsto (fun i=>ENNReal.ofReal (‖T (G (b i) (hb' i))-T (G a ha)‖^2)) atTop (𝓝 0):=by
    simp_rw [hmass]
    simpa only [mul_zero] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr (by simp)) H' (Or.inr ENNReal.ofReal_ne_top)
  have hR: Tendsto (fun i=>‖T (G (b i) (hb' i))-T (G a ha)‖^2) atTop (𝓝 0):=by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hM
    change Tendsto (fun i=>(ENNReal.ofReal (‖T (G (b i) (hb' i))-T (G a ha)‖^2)).toReal) atTop (𝓝 0) at h
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using h
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have Hε:=Metric.tendsto_atTop.mp hR (ε^2) (by positivity)
  obtain ⟨N,hN⟩:=Hε
  refine ⟨N,fun i hi=>?_⟩
  have hh:=hN i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at hh
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hh

#print axioms actualPalmTagMarkSummable
#print axioms actualPalmPlateauTagGraphStrong
end
end ASEPTwoPin
