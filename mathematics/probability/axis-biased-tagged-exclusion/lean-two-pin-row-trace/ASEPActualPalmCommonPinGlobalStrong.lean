import ASEPActualPalmCommonPinAdjacentCutoff
import ASEPActualPalmCommonPinRadiusTail
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualPalmCommonPinGlobalStrong (ρ:ℝ) (v:Fin 2→ℝ) (z:Site)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (lam T q α:ℝ) (hlam:0<lam) (hT:1≤T) (hα:0<α) (hα1:α<1)
    (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤):
    let r:=fun n=>√(C*actualVacancyCutoffDelta γ c (n+1))
    let x:=fun n:ℕ=>(n:ℝ)+1
    let t:=fun n=>T*x n
    let w:=fun n=>(x n)^(-q)
    let ht:∀n,1≤t n:=by
      intro n;apply one_le_mul_of_one_le_of_one_le hT;dsimp [x];linarith [show 0≤(n:ℝ) by positivity]
    let A:=fun k:ℕ=>actualDegreeBallisticA (k+1) (by omega) lam (r (k+1)) (u (k+1))
    let Z:=fun k:ℕ=>actualDegreeBallisticZ (k+1) (by omega) lam (t (k+1)) (w (k+1)) α ρ (r (k+1)) hlam (ht (k+1)) v (u (k+1))
    (∑'k:ℕ,A k)≠⊤→(∑'k:ℕ,Z k)≠⊤→
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    (∀i:ℕ,Summable fun m:ℕ=>‖actualPalmMergedPinPair ρ v z (u (m+1)) (F i (m+2) (u (m+2)))-
      actualPalmMergedPinPair ρ v z (F i (m+1) (u (m+1))) (u (m+2))‖) ∧
    Tendsto (fun i=>∑'m:ℕ,‖actualPalmMergedPinPair ρ v z (u (m+1)) (F i (m+2) (u (m+2)))-
      actualPalmMergedPinPair ρ v z (F i (m+1) (u (m+1))) (u (m+2))‖) atTop (𝓝 0):=by
  intro r x t w ht A Z hA hZ p hp hb F
  let E:=fun n=>complexExchangeEnergy n (u n)
  have hEn:∀n,E n≠⊤:=fun n=>ne_top_of_le_ne_top hE (ENNReal.le_tsum n)
  let P:=actualPalmMergedPinPair ρ v z
  let f:=fun i m=>‖P (u (m+1)) (F i (m+2) (u (m+2)))-P (F i (m+1) (u (m+1))) (u (m+2))‖
  have hF (n:ℕ) (hn:0<n):Tendsto (fun i=>F i n (u n)) atTop (𝓝 (u n)):=by
    have H:=actualFixedCutoffLpStrong n hn
      (fun i=>actualCutoffTorusSymbol χ1 χ2 γ c C (i:ℝ) n)
      (fun i=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C (i:ℝ) n)
      (fun i=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C (i:ℝ) n)
      (actualCutoffTorusSymbol_tendsto_ae χ1 χ2 h1 h2 hz1 hz2 γ c C n) (u n) (hU n)
    have h:=H.comp (tendsto_add_atTop_nat 1)
    have he (i:ℕ):F i n (u n)=actualFixedCutoffLp n hn (p i n) (hp i n) (hb i n) (u n):=actualDegreeCutoffPackPos n hn _ _ _ _
    simp_rw [he]
    exact h
  have hlim (m:ℕ):Tendsto (fun i=>f i m) atTop (𝓝 0):=by
    have hL: Tendsto (fun i=>(u (m+1),F i (m+2) (u (m+2)))) atTop (𝓝 (u (m+1),u (m+2))):=
      tendsto_const_nhds.prodMk_nhds (hF _ (by omega))
    have hR: Tendsto (fun i=>(F i (m+1) (u (m+1)),u (m+2))) atTop (𝓝 (u (m+1),u (m+2))):=
      (hF _ (by omega)).prodMk_nhds tendsto_const_nhds
    have H:=((actualPalmMergedPinPairContinuous ρ v z).continuousAt.tendsto.comp hL).sub
      ((actualPalmMergedPinPairContinuous ρ v z).continuousAt.tendsto.comp hR)
    simpa [f,P] using H.norm
  obtain ⟨K,hK,hKb⟩:=actualCommonPinTailWeights (M1+M2) γ c C ρ (by positivity) hγ hγ1 hc hC v
  obtain ⟨N,hN⟩:=actualCommonPinRadiusTail γ c C hγ hγ1 hc hC
  let M:=fun k:ℕ=>actualCommonLowParentWeight (k+1)*actualCommonLowRadiusMass (k+1) (by omega) (r (k+1)) ρ v (u (k+1)) (actualReferenceVecL2 (u (k+1)))
  have hM:(∑'k:ℕ,M k)≠⊤:=
    actualCommonLowGraphSummability lam T q α ρ (c/2) γ (√C) hlam hT hα hα1 (by positivity) hγ (Real.sqrt_pos.mpr hC) v u r
      (fun n=>Real.sqrt_nonneg _) (fun n=>actualCommonPinSqrtRadiusBound γ c C hγ hc hC n) hA hZ
  have hMn:∀k,M k≠⊤:=fun k=>ne_top_of_le_ne_top hM (ENNReal.le_tsum k)
  let B:=fun m=>2*((M m).toReal+(E (m+2)).toReal)+3*Real.sqrt K.toReal*((E (m+1)).toReal+(E (m+2)).toReal)
  have htail (i m:ℕ) (hm:N≤m):f i m≤B m:=by
    let s:=C*actualVacancyCutoffDelta γ c (m+2)
    have hst:=hN m hm
    change 0<s∧s≤1/4∧C*actualVacancyCutoffDelta γ c (m+1)≤√s at hst
    have hks:=hKb m (by linarith [hst.2.1]:s≤1)
    have H:=actualPalmCommonPinAdjacentCutoff (m+1) (by omega) ρ v z χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C ((i+1:ℕ):ℝ) s hM1 hM2 (by push_cast;linarith [show 0≤(i:ℝ) by positivity])
      hγ hγ1 hc hC hLip1 hLip2 le_rfl hst.2.2 hst.1 hst.2.1 (u (m+1)) (u (m+2)) (hU _) (hU _) (hEn _) (hEn _) K hK hks.1 hks.2 (hMn m)
    unfold f F
    rw [actualDegreeCutoffPackPos (m+1) (by omega),actualDegreeCutoffPackPos (m+2) (by omega)]
    exact H
  have hhead (m:ℕ):∃ b:ℝ,0≤b∧∀i,f i m≤b:=by
    obtain ⟨T,hT⟩:=Metric.tendsto_atTop.mp (hlim m) 1 (by norm_num)
    refine ⟨1+∑ i∈Finset.range T,f i m,by positivity,?_⟩
    intro i
    by_cases hi:i<T
    · have H:f i m≤∑ k∈Finset.range T,f k m:=Finset.single_le_sum (f:=fun k=>f k m) (fun k _=>norm_nonneg _) (Finset.mem_range.mpr hi)
      exact H.trans (by linarith)
    · have H:=hT i (le_of_not_gt hi)
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] at H
      exact H.le.trans (by have h:0≤∑ k∈Finset.range T,f k m:=Finset.sum_nonneg fun _ _=>norm_nonneg _;linarith)
  choose b hb0 hb using hhead
  let b0:=fun m=>if m<N then b m else 0
  have hb0s:Summable b0:=summable_of_ne_finset_zero (s:=Finset.range N) (by intro m hm;unfold b0;rw [if_neg (fun h=>hm (Finset.mem_range.mpr h))])
  have hs:Summable fun n=>(E n).toReal:=ENNReal.summable_toReal hE
  have hMs:Summable fun m=>(M m).toReal:=ENNReal.summable_toReal hM
  have hBs:Summable B:=((hMs.add ((summable_nat_add_iff 2).mpr hs)).mul_left _).add ((((summable_nat_add_iff 1).mpr hs).add ((summable_nat_add_iff 2).mpr hs)).mul_left _)
  have hsum:Summable (fun m=>B m+b0 m):=hBs.add hb0s
  have hbound:∀ i m,f i m≤B m+b0 m:=by
    intro i m
    by_cases hm:m<N
    · unfold b0;rw [if_pos hm]
      apply (hb m i).trans
      have H:0≤B m:=by unfold B;positivity
      linarith
    · unfold b0;rw [if_neg hm,add_zero]
      exact htail i m (le_of_not_gt hm)
  refine ⟨fun i=>Summable.of_nonneg_of_le (fun m=>norm_nonneg _) (hbound i) hsum,?_⟩
  apply actualSummableDominatedCount f (fun m=>B m+b0 m) hsum _ (fun _ _=>norm_nonneg _) hbound hlim
  · intro m;change 0≤B m+b0 m
    apply add_nonneg (by unfold B;positivity)
    unfold b0;split_ifs
    · exact hb0 m
    · exact le_rfl

#print axioms actualPalmCommonPinGlobalStrong
end
end ASEPTwoPin
