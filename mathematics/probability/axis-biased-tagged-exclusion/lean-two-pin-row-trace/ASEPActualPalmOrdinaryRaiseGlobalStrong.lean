import ASEPActualPalmOrdinaryRaiseGlobalLowMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 2000000

theorem actualOrdinaryPinRaiseGlobalStrong (a b anchor:Site) (hab:neighbor a b) (j:Fin 2) (rev:Bool) (ρ:ℝ) (hρ:ρ<1)
    (χ1 χ2:ℝ→ℝ) (h1:ContinuousAt χ1 0) (h2:ContinuousAt χ2 0)
    (hm1:Measurable χ1) (hm2:Measurable χ2) (hz1:χ1 0=1) (hz2:χ2 0=1)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)
    (u:ℕ→GlobalCloudL2) (hU:∀n B,B.card≠n→u n B=0)
    (hE:(∑'n,complexExchangeEnergy n (u n))≠⊤)
    (hW:(∑'n,homogeneousSqMass n (actualVacancyDegreeOutput ρ anchor (fun k=>actualTaggedDifference (actualOrdinaryUnitTag j rev) (u k)) n))≠⊤):
    let k:Fin 2→ℤ:=if rev then Pi.single j 1 else -(Pi.single j 1)
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    (∀i:ℕ,Summable fun m:ℕ=>‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F i (m+2) (u (m+2)))-
      actualOrdinaryPinDeltaPair a b k (F i (m+1) (u (m+1))) (u (m+2))‖) ∧
    Tendsto (fun i=>∑'m:ℕ,‖actualOrdinaryPinDeltaPair a b k (u (m+1)) (F i (m+2) (u (m+2)))-
      actualOrdinaryPinDeltaPair a b k (F i (m+1) (u (m+1))) (u (m+2))‖) atTop (𝓝 0):=by
  intro k p hp hb F
  let E:=fun n=>complexExchangeEnergy n (u n)
  have hEn:∀n,E n≠⊤:=fun n=>ne_top_of_le_ne_top hE (ENNReal.le_tsum n)
  have hk:∃j:Fin 2,k=Pi.single j 1∨k= -(Pi.single j 1):=by
    refine ⟨j,?_⟩;cases rev <;> simp [k]
  let P:=actualOrdinaryPinDeltaPair a b k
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
    have H:=((actualOrdinaryPinDeltaPairContinuous a b k).continuousAt.tendsto.comp hL).sub
      ((actualOrdinaryPinDeltaPairContinuous a b k).continuousAt.tendsto.comp hR)
    simpa [f,P] using H.norm
  obtain ⟨K,hK,hKb⟩:=actualOrdinaryPinWeightsUniform γ c C hγ hγ1 hc hC
  obtain ⟨N,hN⟩:=actualVacancyPrefactorTail γ c C hγ hc hC
  let L:=fun m:ℕ=>homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) (min 1 (C*actualVacancyCutoffDelta γ c (m+1))) (u (m+1))))
  have hLs:(∑'m,L m)≠⊤:=actualOrdinaryLowShiftFromVacancy j rev γ c C ρ hγ hγ1 hc hC hρ anchor u hU hE hW
  have hLn (m:ℕ):L m≠⊤:=ne_top_of_le_ne_top hLs (ENNReal.le_tsum m)
  let K' := 3*(98*ENNReal.ofReal ((M1+M2)^2)+8*K)
  have hK':K'≠⊤:=by unfold K';finiteness
  let B:=fun m=>Real.sqrt K'.toReal*((E (m+1)).toReal+(E (m+2)).toReal+(L m).toReal)
  have htail (i m:ℕ) (hm:N≤m):f i m≤B m:=by
    let r:=C*actualVacancyCutoffDelta γ c (m+1)
    let s:=C*actualVacancyCutoffDelta γ c (m+2)
    have hr0:0<r:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
    have hs0:0<s:=mul_pos hC (actualVacancyCutoffDelta_pos _ _ _)
    have hr1:r≤1:=(hN (m+1) (by omega)).trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)
    have hs1:s≤1:=(hN (m+2) (by omega)).trans (actualVacancyCutoffDelta_le_one _ _ (by positivity) _)
    have H:=actualOrdinaryPinAdjacentCutoffBound m a b hab k hk χ1 χ2 hm1 hm2 hb1 hb2 M1 M2 γ c C ((i+1:ℕ):ℝ) r s hM1 hM2 (by push_cast;linarith [show 0≤(i:ℝ) by positivity])
      hγ hγ1 hc hC hLip1 hLip2 le_rfl le_rfl hr0 hr1 hs0 hs1 (u (m+1)) (u (m+2)) (hU _) (hU _) (hEn _) (hEn _)
    have he:L m=homogeneousSqMass (m+1) (actualDiagonalCloudDifference k (actualFixedBallLp (m+1) (by omega) r (u (m+1)))):=by
      unfold L;rw [min_eq_right hr1]
    have hH:ENNReal.ofReal ((f i m)^2)≤K'*(E (m+1)*E (m+2)+E (m+2)*L m):=by
      unfold f F
      rw [actualDegreeCutoffPackPos (m+1) (by omega),actualDegreeCutoffPackPos (m+2) (by omega)]
      apply H.trans
      rw [←he]
      obtain ⟨hkp,hkc⟩:=hKb m hr1 hs1
      calc
        _≤3*((98*ENNReal.ofReal ((M1+M2)^2)+4*K)*E (m+1)*E (m+2)+4*K*E (m+2)*L m):=by
          exact mul_le_mul_left' (add_le_add (mul_le_mul_right' (mul_le_mul_right' (add_le_add_left (mul_le_mul_left' hkc 4) _) _) _) (mul_le_mul_right' (mul_le_mul_right' (mul_le_mul_left' hkp 4) _) _)) _
        _≤K'*(E (m+1)*E (m+2)+E (m+2)*L m):=by
          unfold K'
          rw [mul_add]
          have h1:3*((98*ENNReal.ofReal ((M1+M2)^2)+4*K)*E (m+1)*E (m+2))≤
              (3*(98*ENNReal.ofReal ((M1+M2)^2)+8*K))*(E (m+1)*E (m+2)):=by
            calc
              _=3*(98*ENNReal.ofReal ((M1+M2)^2)+4*K)*(E (m+1)*E (m+2)):=by ring
              _≤_:=by gcongr;norm_num
          have h2:3*(4*K*E (m+2)*L m)≤(3*(98*ENNReal.ofReal ((M1+M2)^2)+8*K))*(E (m+2)*L m):=by
            calc
              _=3*(4*K)*(E (m+2)*L m):=by ring
              _≤_:=by gcongr; exact (mul_le_mul_right' (by norm_num: (4:ℝ≥0∞)≤8) K).trans (le_add_of_nonneg_left (zero_le _))
          rw [mul_add]
          exact add_le_add h1 h2
    have hfin:K'*(E (m+1)*E (m+2)+E (m+2)*L m)≠⊤:=ENNReal.mul_ne_top hK' (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (hEn _) (hEn _),ENNReal.mul_ne_top (hEn _) (hLn _)⟩)
    have hR:((ENNReal.ofReal ((f i m)^2)).toReal)≤(K'*(E (m+1)*E (m+2)+E (m+2)*L m)).toReal:=(ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 hH
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hR
    nth_rw 1 [ENNReal.toReal_mul] at hR
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (hEn _) (hEn _)) (ENNReal.mul_ne_top (hEn _) (hLn _))] at hR
    have hR1 : (E (m+1)*E (m+2)).toReal=(E (m+1)).toReal*(E (m+2)).toReal:=ENNReal.toReal_mul
    have hR2 : (E (m+2)*L m).toReal=(E (m+2)).toReal*(L m).toReal:=ENNReal.toReal_mul
    rw [hR1,hR2] at hR
    have hB:(B m)^2=K'.toReal*((E (m+1)).toReal+(E (m+2)).toReal+(L m).toReal)^2:=by unfold B;rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold B;positivity)).1
    rw [hB]
    apply hR.trans
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    nlinarith [sq_nonneg ((E (m+1)).toReal),sq_nonneg ((E (m+2)).toReal),sq_nonneg ((L m).toReal),
      show 0≤(E (m+1)).toReal*(E (m+2)).toReal by positivity,
      show 0≤(E (m+1)).toReal*(L m).toReal by positivity,show 0≤(E (m+2)).toReal*(L m).toReal by positivity]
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
  have hBs:Summable B:=((((summable_nat_add_iff 1).mpr hs).add ((summable_nat_add_iff 2).mpr hs)).add (ENNReal.summable_toReal hLs)).mul_left _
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

#print axioms actualOrdinaryPinRaiseGlobalStrong
end
end ASEPTwoPin
