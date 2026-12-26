import LondonActualNearestPowerPacking

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonRealInverseTail (a:ℝ) (k:ℝ) (x:E) : ℝ :=
  (Ioi a).indicator (fun r:ℝ=>r^(-(k:ℝ))) ‖x‖

/-- Exact integral of the physical inverse-power tail in three dimensions. -/
theorem actual_london_real_inverse_power_tail_integral (hDim:Module.finrank ℝ E=3)
    {a:ℝ}(ha:0<a){k:ℝ}(hk:3<k):
    Integrable (londonRealInverseTail (E:=E) a k) μ ∧
      (∫x,londonRealInverseTail a k x ∂μ)=
        3*μ.real (ball (0:E) 1)*(a^((3:ℝ)-k)/((k:ℝ)-3)):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let f:ℝ→ℝ:=(Ioi a).indicator (fun r:ℝ=>r^(-(k:ℝ)))
  have hExp:(2:ℝ)-k < -1:=by linarith
  have hEq: (fun r:ℝ=>r^2*f r)=(Ioi a).indicator (fun r:ℝ=>r^((2:ℝ)-k)):=by
    funext r
    by_cases hr:r∈Ioi a
    · have hrp:0<r:=ha.trans hr
      simp only [f,indicator_of_mem hr]
      rw [show r^2=r^(2:ℝ) by norm_num,←Real.rpow_add hrp]
      congr 1
    · simp [f,indicator_of_notMem hr]
  have hI : IntegrableOn (fun r:ℝ=>r^((2:ℝ)-k)) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hExp ha
  have hZ:(∫r in Ioi (0:ℝ),r^2*f r)=a^((3:ℝ)-k)/((k:ℝ)-3):=by
    rw [hEq]
    have H: (Ioi (0:ℝ)).indicator ((Ioi a).indicator (fun r:ℝ=>r^((2:ℝ)-k))) =
           (Ioi a).indicator (fun r:ℝ=>r^((2:ℝ)-k)):=by
      funext r
      by_cases hr:r∈Ioi a
      · have h0:r∈Ioi (0:ℝ):=ha.trans hr
        simp [indicator_of_mem hr,indicator_of_mem h0]
      · by_cases h0:r∈Ioi (0:ℝ)
        · rw [indicator_of_mem h0]
        · simp [indicator_of_notMem hr,indicator_of_notMem h0]
    rw [←integral_indicator measurableSet_Ioi,H,integral_indicator measurableSet_Ioi]
    rw [integral_Ioi_rpow_of_lt hExp ha]
    have he: (2:ℝ)-(k:ℝ)+1=3-k:=by ring
    rw [he]
    have hde:(3:ℝ)-(k:ℝ)=-((k:ℝ)-3):=by ring
    rw [hde,div_neg,neg_div,neg_neg]
  change Integrable (fun x:E=>f ‖x‖) μ ∧ (∫x:E,f ‖x‖ ∂μ)=_
  constructor
  · rw [integrable_fun_norm_addHaar μ (f:=f),hDim]
    simp only [Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
    rw [hEq]
    exact ((integrable_indicator_iff measurableSet_Ioi).2 hI).integrableOn
  · rw [integral_fun_norm_addHaar μ f,hDim]
    simp only [Nat.reduceSub,Nat.cast_ofNat,nsmul_eq_mul,smul_eq_mul]
    rw [hZ]
    ring

include μ in
/-- Uniform power-sum tail for arbitrary finite separated centers,
by integrating the disjoint physical balls against the exact inverse
power tail. No density, count or bounded aspect ratio is assumed. -/
theorem actual_london_real_separated_power_tail (hDim:Module.finrank ℝ E=3)
    {ι:Type*} (I:Finset ι)(y:ι→E)
    {s R:ℝ}(hs:0<s)(hR:s≤R)
    (hsep:∀i∈I,∀j∈I,i≠j→s≤dist (y i) (y j))
    (hfar:∀i∈I,R≤‖y i‖){k:ℝ}(hk:3<k):
    (∑i∈I,‖y i‖^(-(k:ℝ)))≤
      (3*(2:ℝ)^(2*k)/((k:ℝ)-3))*s^(-(3:ℝ))*R^((3:ℝ)-k):=by
  classical
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  have hRp:0<R:=hs.trans_le hR
  have hsp:0<s/2:=by positivity
  have hhalf:0<R/2:=by positivity
  let F:=fun i:ι=>(ball (y i) (s/2)).indicator (fun _ : E=>‖y i‖^(-(k:ℝ)))
  let H:=londonRealInverseTail (E:=E) (R/2) k
  have hF:∀i∈I,Integrable (F i) μ:=by
    intro i hi
    exact (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)
  have hH:Integrable H μ:=(actual_london_real_inverse_power_tail_integral μ hDim hhalf hk).1
  have hHnonneg:∀x:E,0≤H x:=by
    intro x
    unfold H londonRealInverseTail
    by_cases hx:‖x‖∈Ioi (R/2)
    · rw [indicator_of_mem hx]; positivity
    · rw [indicator_of_notMem hx]
  have hpoint:∀x:E,(∑i∈I,F i x)≤(2:ℝ)^k * H x:=by
    intro x
    by_cases hmem:∃i∈I,x∈ball (y i) (s/2)
    · obtain ⟨i,hi,hxi⟩:=hmem
      have heq:∑j∈I,F j x=F i x:=by
        apply Finset.sum_eq_single i
        · intro j hj hji
          have H: x∉ball (y j) (s/2):=by
            intro hxj
            have T:=dist_triangle (y j) x (y i)
            have T1:=mem_ball.mp hxj
            have T2:=mem_ball.mp hxi
            rw [dist_comm (y j) x] at T
            have H:=hsep j hj i hi hji
            linarith
          exact indicator_of_notMem H _
        · exact fun h => (h hi).elim
      rw [heq]
      have hxi':dist x (y i)<s/2:=mem_ball.mp hxi
      have hTri1:=dist_triangle x (y i) (0:E)
      have hTri2:=dist_triangle (y i) x (0:E)
      rw [dist_zero_right,dist_zero_right] at hTri1 hTri2
      rw [dist_comm (y i) x] at hTri2
      have hyR:=hfar i hi
      have hyPos:0<‖y i‖:=hRp.trans_le hyR
      have hxR:R/2<‖x‖:=by linarith
      have hx2:‖x‖/2≤‖y i‖:=by linarith
      have hxpos:0<‖x‖:=hhalf.trans hxR
      have hxhalf:0<‖x‖/2:=by positivity
      unfold F H londonRealInverseTail
      rw [indicator_of_mem hxi,indicator_of_mem (show ‖x‖∈Ioi (R/2) from hxR)]
      calc
        ‖y i‖^(-(k:ℝ))≤(‖x‖/2)^(-(k:ℝ)):=Real.rpow_le_rpow_of_nonpos hxhalf hx2 (neg_nonpos.mpr (by linarith))
        _=(2:ℝ)^k * ‖x‖^(-(k:ℝ)):=by
          rw [div_eq_mul_inv,Real.mul_rpow (norm_nonneg x) (by positivity)]
          rw [Real.rpow_neg (by positivity:0≤(2:ℝ)⁻¹),Real.inv_rpow (by norm_num:0≤(2:ℝ)),inv_inv]
          ring
    · have heq:∑i∈I,F i x=0:=Finset.sum_eq_zero (fun i hi=>indicator_of_notMem (fun hx=>hmem ⟨i,hi,hx⟩) _)
      rw [heq]
      exact mul_nonneg (by positivity) (hHnonneg x)
  have hsum:=integral_mono (integrable_finset_sum I hF) (hH.const_mul _) hpoint
  rw [integral_finset_sum I hF,integral_const_mul] at hsum
  have hvol:0<μ.real (ball (0:E) 1):=
    ENNReal.toReal_pos ((isOpen_ball.measure_pos μ ⟨0,mem_ball_self zero_lt_one⟩).ne') measure_ball_lt_top.ne
  have hInt:∀i:ι,(∫x,F i x ∂μ)=(s/2)^3*μ.real (ball (0:E) 1)*‖y i‖^(-(k:ℝ)):=by
    intro i
    unfold F
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul]
    unfold Measure.real
    rw [addHaar_ball μ (y i) hsp.le,hDim,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hInt] at hsum
  rw [←Finset.mul_sum] at hsum
  unfold H at hsum
  rw [(actual_london_real_inverse_power_tail_integral μ hDim hhalf hk).2] at hsum
  have hC: 0 < (s/2)^3*μ.real (ball (0:E) 1):=by positivity
  have hB:(∑i∈I,‖y i‖^(-(k:ℝ)))≤((2:ℝ)^k*(3*μ.real (ball (0:E) 1)*((R/2)^((3:ℝ)-k)/((k:ℝ)-3))))/((s/2)^3*μ.real (ball (0:E) 1)):=by
    rw [le_div_iff₀ hC,mul_comm (∑i∈I,‖y i‖^(-(k:ℝ))) _]
    exact hsum
  refine hB.trans_eq ?_
  rw [div_eq_mul_inv R, Real.mul_rpow hRp.le (by positivity:0≤(2:ℝ)⁻¹)]
  rw [show (2:ℝ)⁻¹=(2:ℝ)^(-1:ℝ) by norm_num,←Real.rpow_mul (by positivity:0≤(2:ℝ))]
  -- The half-radius volume contributes 8 and the tail contributes 2^(k-3).
  have hpow: (2:ℝ)^(-(3-(k:ℝ)))=(2:ℝ)^k / (2:ℝ)^3:=by
    rw [show -(3-(k:ℝ))=(k:ℝ)+(-3) by ring,Real.rpow_add (by norm_num),
      Real.rpow_neg (by norm_num:0≤(2:ℝ)),show (2:ℝ)^(3:ℝ)=2^3 by norm_num]
    ring
  simp only [neg_mul,one_mul,hpow]
  rw [Real.rpow_neg hs.le,show s^(3:ℝ)=s^3 by norm_num,two_mul,Real.rpow_add (by norm_num:0<(2:ℝ))]
  field_simp [hs.ne',hvol.ne']
  <;> ring

variable {S:Type*} [Fintype S] [DecidableEq S]
include μ in
/-- Real inverse power row bounds for uniformly separated sites for
every exponent k>3. -/
theorem actual_london_real_power_row (hDim:Module.finrank ℝ E=3)(y:S→E)
    {R:ℝ}(hR:0<R)(hsep:∀i j:S,i≠j→R≤dist (y i) (y j))
    {k:ℝ}(hk:3<k)(i:S):
    (∑j∈Finset.univ.erase i,dist (y i) (y j)^(-(k:ℝ)))≤
       (3*(2:ℝ)^(2*k)/((k:ℝ)-3))*R^(-(k:ℝ)):=by
  let T:=Finset.univ.erase i
  have h:=actual_london_real_separated_power_tail μ hDim T (fun j:S=>y j-y i) hR le_rfl
    (fun j _ l _ hjl=>by rw [dist_sub_right]; exact hsep j l hjl)
    (fun j hj=>by rw [←dist_eq_norm,dist_comm]; exact hsep i j (Finset.mem_erase.mp hj).1.symm) hk
  simp only [←dist_eq_norm] at h
  simp_rw [dist_comm _ (y i)] at h
  rw [mul_assoc,←Real.rpow_add hR,show (-(3:ℝ))+(3-(k:ℝ))=-(k:ℝ) by ring] at h
  exact h


#print axioms actual_london_real_power_row
#print axioms actual_london_real_inverse_power_tail_integral
#print axioms actual_london_real_separated_power_tail
end
end LondonLower
