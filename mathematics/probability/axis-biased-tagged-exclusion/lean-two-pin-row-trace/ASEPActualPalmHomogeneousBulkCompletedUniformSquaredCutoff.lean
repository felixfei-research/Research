import ASEPActualPalmCutCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem actualPalmHomogeneousBulkCompletedUniformSquaredCutoff (ρ:ℝ) (S:Finset Site) (w:Site→ℂ)
    (hS:∀v∈S,v≠(0,0)∧neighbor (0,0) v)
    (χ1 χ2:ℝ→ℝ) (hm1:Measurable χ1) (hm2:Measurable χ2)
    (hb1:∀x,0≤χ1 x∧χ1 x≤1) (hb2:∀x,0≤χ2 x∧χ2 x≤1)
    (M1 M2 γ c C:ℝ) (hM1:0≤M1) (hM2:0≤M2)
    (hLip1:∀x y,|χ1 x-χ1 y|≤M1*|x-y|) (hLip2:∀x y,|χ2 x-χ2 y|≤M2*|x-y|)
    (hγ:0<γ) (hγ1:γ≤1) (hc:0<c) (hC:0<C)

    (hρ:0<ρ) (hρ1:ρ<1) (p0:Fin 4→ℝ) (hp0:∀i,0≤p0 i) (hpos:0<∑i:Fin 4,p0 i) (hx:0<p0 0+p0 1) (hy:0<p0 2+p0 3)
    (f:ℕ→(actualPalmCylinderGraph ρ p0).topologicalClosure)
    (r:ActualGlobalReferenceArrowL2) (hr:Tendsto (fun i=>actualGlobalReferenceArrowCLM ρ hρ hρ1 p0 hp0 hpos hx hy (f i)) atTop (𝓝 r)):
    let p:=fun (i n:ℕ)=>actualCutoffTorusSymbol χ1 χ2 γ c C ((i+1:ℕ):ℝ) n
    let hp:=fun (i n:ℕ)=>actualCutoffTorusSymbol_measurable χ1 χ2 hm1 hm2 γ c C ((i+1:ℕ):ℝ) n
    let hb:=fun (i n:ℕ)=>actualCutoffTorusSymbol_bound χ1 χ2 hb1 hb2 γ c C ((i+1:ℕ):ℝ) n
    let F:=fun i n=>actualDegreeCutoffPack n (p i n) (hp i n) (hb i n)
    let u:=fun j n=>actualCloudDegreeLpRestriction (f j).1.1 n
    let P:=fun (u g:GlobalCloudL2)=>actualBulkPureRaisingWeightedPair ρ S w u g
    ActualDoubleUniformCutoffVanishing (fun i j m=>P (u j (m+1)) (F i (m+2) (F i (m+2) (u j (m+2))))-
      P (F i (m+1) (F i (m+1) (u j (m+1)))) (u j (m+2))):=by
  intro p hp hb F u P
  let G:=actualGlobalReferenceArrowCLM ρ hρ hρ1 p0 hp0 hpos hx hy
  let E:=fun j=>∑'n,complexExchangeEnergy n (u j n)
  have hE (j:ℕ):E j=ENNReal.ofReal (‖G (f j)‖^2):=actualPalmCommonGraphEReferenceNorm ρ hρ hρ1 p0 hp0 hpos hx hy (f j)
  have hEf (j:ℕ):E j≠⊤:=by rw [hE];finiteness
  obtain ⟨m,hm⟩:=Metric.tendsto_atTop.mp hr 1 zero_lt_one
  let T:=1+‖r‖
  let K:=ENNReal.ofReal ‖2*(Real.sqrt (ρ*(1-ρ)):ℂ)‖*(∑v∈S,ENNReal.ofReal (‖w v‖))*ENNReal.ofReal (T^2)
  have hK:K≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top))) ENNReal.ofReal_ne_top
  let B:=Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*(M1+2*M2)
  have hB:0≤B:=by unfold B;positivity
  let D:=fun i j m=>P (u j (m+1)) (F i (m+2) (F i (m+2) (u j (m+2))))-
      P (F i (m+1) (F i (m+1) (u j (m+1)))) (u j (m+2))
  have hbound (i j:ℕ) (hj:m≤j):(∑'k,ENNReal.ofReal (‖D i j k‖))≤K*ENNReal.ofReal (B/((i+1:ℕ):ℝ)):=by
    have H:=actualBulkPureRaisingSquaredCutoffBound ρ χ1 χ2 hm1 hm2 M1 M2 γ c C ((i+1:ℕ):ℝ) (by positivity) hM1 hM2 hγ hγ1 hc hC hb1 hb2 hLip1 hLip2 (fun n=>(u j n:Finset Site→ℂ)) (fun n=>actualReferenceVecL2 (u j n)) (fun n=>actualCloudDegreeLpHomogeneous _ _) (hEf j) S w hS
    have he2:∀n,(F i n (F i n (u j n)):Finset Site→ℂ)=actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n)
      (actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) (u j n) (actualReferenceVecL2 (u j n)))
      (actualDegreeBoundedCutoffL2 n (p i n) (hp i n) (hb i n) (u j n) (actualReferenceVecL2 (u j n))) :=by intro n;rfl
    unfold D P
    simp_rw [he2]
    have hh:‖G (f j)-r‖<1:=hm j hj
    have hh':‖G (f j)‖≤T:=by unfold T;linarith [show ‖G (f j)‖≤‖G (f j)-r‖+‖r‖ by simpa using norm_add_le (G (f j)-r) r]
    have he:E j≤ENNReal.ofReal (T^2):=by rw [hE];exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (by unfold T;positivity)).2 hh')
    apply H.trans
    unfold K B
    rw [←mul_div_assoc]
    calc
      _=(ENNReal.ofReal ‖2*(Real.sqrt (ρ*(1-ρ)):ℂ)‖*(∑v∈S,ENNReal.ofReal (‖w v‖))*E j)*ENNReal.ofReal (Real.sqrt (8800*(Real.log 3+1/γ+c+|Real.log C|+1))*(M1+2*M2)/((i+1:ℕ):ℝ)):=by unfold E;ring
      _≤_:=by gcongr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (show Tendsto (fun i:ℕ=>K.toReal*(B/((i+1:ℕ):ℝ))) atTop (𝓝 0) from by
    have ht:Tendsto (fun i:ℕ=>B/((i+1:ℕ):ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.mul ht (a:=K.toReal)) ε hε
  refine ⟨max m N,fun i hi j hj I=>?_⟩
  have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) ((ENNReal.sum_le_tsum I).trans (hbound i j ((le_max_left _ _).trans hj)))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun k _=>norm_nonneg (D i j k)),ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _=>norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  have hh:=hN i ((le_max_right _ _).trans hi)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hh
  exact h.trans hh.le

#print axioms actualPalmHomogeneousBulkCompletedUniformSquaredCutoff
end
end ASEPTwoPin
