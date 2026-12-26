import LondonActualNearestPowerPacking

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonDistantPairWeight (y:S→E)(s:S→ℝ)(Q:ℝ):ℝ:=
  (1/2)*∑i,∑j,if Q*min (s i) (s j)<dist (y i) (y j) then (dist (y i) (y j)^6)⁻¹ else 0

include μ in
/-- The discarded unordered distant-pair weight is uniformly small relative
to the actual total London pair weight, not the
atom count. The counting argument assigns each pair to the endpoint
of smaller actual nearest separation (ties may be counted twice). -/
theorem actual_london_discarded_distant_pairs (hDim:Module.finrank ℝ E=3)
    (y:S→E){R:ℝ}(hR:0<R)(hOther:∀i:S,∃j:S,j≠i)
    (hsep:∀i j:S,i≠j→R≤dist (y i) (y j))
    {Q:ℝ}(hQ:1≤Q):
    londonDistantPairWeight y (londonNearestDist y) Q ≤
      8192*Q^(-3:ℝ)*londonWeight (fun i j=>dist (y i) (y j)):=by
  classical
  let s:=londonNearestDist y
  have hNd:=actual_london_nearest_distance y hOther hR hsep
  have hs:∀i,0<s i:=fun i=>hR.trans_le (hNd i).1
  let w:=fun i j:S=>(dist (y i) (y j)^6)⁻¹
  let a:=fun i j:S=>if s i≤s j ∧ Q*s i<dist (y i) (y j) then w i j else 0
  let b:=fun i j:S=>if Q*min (s i) (s j)<dist (y i) (y j) then w i j else 0
  have hw:∀i j,0≤w i j:=by intro i j; unfold w; positivity
  have hsym:∀i j,w j i=w i j:=by intro i j; unfold w; rw [dist_comm]
  have ha:∀i j,0≤a i j:=by intro i j; unfold a; split_ifs <;> [exact hw i j; norm_num]
  have hab:∀i j,b i j≤a i j+a j i:=by
    intro i j
    by_cases H:Q*min (s i) (s j)<dist (y i) (y j)
    · by_cases Hle:s i≤s j
      · have H':Q*s i<dist (y i) (y j):=by simpa [min_eq_left Hle] using H
        rw [show b i j=w i j by simp [b,H],show a i j=w i j by simp [a,H',Hle]]
        exact le_add_of_nonneg_right (ha j i)
      · have Hge:s j≤s i:=le_of_not_ge Hle
        have H':Q*s j<dist (y j) (y i):=by simpa [min_eq_right Hge,dist_comm (y i) (y j)] using H
        rw [show b i j=w i j by simp [b,H],show a j i=w j i by simp [a,H',Hge],hsym]
        exact le_add_of_nonneg_left (ha i j)
    · rw [show b i j=0 by simp [b,H]]
      exact add_nonneg (ha i j) (ha j i)
  have hRow:∀i,(∑j,a i j)≤4096*Q^(-3:ℝ)*(s i^6)⁻¹:=by
    intro i
    have H:=actual_london_nearest_associated_tail μ hDim y s hs (fun i=> (hNd i).2.1) hQ i
    rw [Finset.sum_filter] at H
    exact H
  have hBd:(∑i,∑j,b i j)≤2*(4096*Q^(-3:ℝ)*(∑i,(s i^6)⁻¹)):=by
    calc
      _≤∑i,∑j,(a i j+a j i):=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hab i j))
      _=2*(∑i,∑j,a i j):=by simp_rw [Finset.sum_add_distrib]; rw [Finset.sum_comm (f:=fun i j=>a j i)]; ring
      _≤2*(∑i,4096*Q^(-3:ℝ)*(s i^6)⁻¹):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hRow i)) (by norm_num)
      _=_:=by simp only [Finset.mul_sum]
  have hNearest:=actual_london_nearest_weight_le y s (fun i=>(hNd i).2.2)
  have hQp:0≤4096*Q^(-3:ℝ):=by positivity
  unfold londonDistantPairWeight
  change (1/2)*(∑i,∑j,b i j)≤_
  have H:=mul_le_mul_of_nonneg_left hBd (by norm_num:(0:ℝ)≤1/2)
  have H2:=mul_le_mul_of_nonneg_left hNearest hQp
  linarith only [H,H2]

include μ in
/-- Geometric packing: any actual s-separated finite family of centers
in a ball of radius Ls has at most 8(L+1/2)^3 members. No abstract
density or atom-count bound enters as a premise. -/
theorem actual_london_cardinality_ball (hDim:Module.finrank ℝ E=3)
    {I:Finset S}(y:S→E)(c:E){s L:ℝ}(hs:0<s)(hL:0≤L)
    (hsep:∀i∈I,∀j∈I,i≠j→s≤dist (y i) (y j))
    (hc:∀i∈I,dist (y i) c≤L*s):
    (I.card:ℝ)≤(2*L+1)^3:=by
  classical
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let F:=fun i:S=>(ball (y i) (s/2)).indicator (fun _ : E=>(1:ℝ))
  let G:=(ball c ((L+1/2)*s)).indicator (fun _ : E=>(1:ℝ))
  have hF:∀i∈I,Integrable (F i) μ:=fun i _=>(integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have hG:Integrable G μ:=(integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have hpoint:∀x:E,(∑i∈I,F i x)≤G x:=by
    intro x
    by_cases H:∃i∈I,x∈ball (y i) (s/2)
    · obtain ⟨i,hi,hxi⟩:=H
      have huniq:∀j∈I,j≠i→x∉ball (y j) (s/2):=by
        intro j hj hji hxj
        have A:=dist_triangle (y j) x (y i)
        rw [dist_comm (y j) x] at A
        have B:=hsep j hj i hi hji
        have C:=mem_ball.mp hxj
        have D:=mem_ball.mp hxi
        linarith
      have Hsum:∑j∈I,F j x=F i x:=by
        apply Finset.sum_eq_single i
        · intro j hj hji
          exact indicator_of_notMem (huniq j hj hji) _
        · intro h
          exact False.elim (h hi)
      rw [Hsum]
      have hxG:x∈ball c ((L+1/2)*s):=by
        apply mem_ball.mpr
        have A:=dist_triangle x (y i) c
        have B:=hc i hi
        have C:=mem_ball.mp hxi
        linarith
      unfold F G
      rw [indicator_of_mem hxi,indicator_of_mem hxG]
    · have Hsum:∑j∈I,F j x=0:=Finset.sum_eq_zero (fun j hj=>indicator_of_notMem (fun hx=>H ⟨j,hj,hx⟩) _)
      rw [Hsum]
      unfold G
      by_cases hx:x∈ball c ((L+1/2)*s)
      · rw [indicator_of_mem hx]; norm_num
      · rw [indicator_of_notMem hx]
  have H:=integral_mono (integrable_finset_sum I hF) hG hpoint
  rw [integral_finset_sum I hF] at H
  have hVol:0<μ.real (ball (0:E) 1):=ENNReal.toReal_pos
     ((isOpen_ball.measure_pos μ ⟨0,mem_ball_self zero_lt_one⟩).ne') measure_ball_lt_top.ne
  have hInt:∀i:S,(∫x,F i x ∂μ)=(s/2)^3*μ.real (ball (0:E) 1):=by
    intro i
    unfold F
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
    unfold Measure.real
    rw [addHaar_ball μ (y i) (by positivity),hDim,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hInt] at H
  have hIntG:(∫x,G x ∂μ)=((L+1/2)*s)^3*μ.real (ball (0:E) 1):=by
    unfold G
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
    unfold Measure.real
    rw [addHaar_ball μ c (by positivity),hDim,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rw [Finset.sum_const,nsmul_eq_mul,hIntG] at H
  have Hpos:0<(s/2)^3*μ.real (ball (0:E) 1):=by positivity
  apply le_of_mul_le_mul_right ?_ Hpos
  convert H using 1 <;> ring

#print axioms actual_london_discarded_distant_pairs
#print axioms actual_london_cardinality_ball
end
end LondonLower
