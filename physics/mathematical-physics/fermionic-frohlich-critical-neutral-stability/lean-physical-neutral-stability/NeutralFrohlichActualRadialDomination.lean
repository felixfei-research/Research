import NeutralFrohlichActualRadialDivergence

/-! Uniform domination for the genuine singular limit of regularized
radial divergence and short-vector fields. The common majorant
is locally integrable in dimension three. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram

def radialCoreMajorant (x:PhysSpace) : ℝ :=
  (Metric.closedBall (0:PhysSpace) 1).indicator (fun x=>(‖x‖^2)⁻¹+1) x

theorem radial_core_majorant_integrable : Integrable radialCoreMajorant volume := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  have h0 : IntegrableOn (fun x:PhysSpace=>(‖x‖^2)⁻¹) K volume := by
    rw [←integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    apply (physical_radial_core_integrable 1 (by norm_num)).congr
    apply Eventually.of_forall
    intro x
    dsimp only
    by_cases h:‖x‖≤1
    · have hx:x∈K:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using h
      rw [indicator_of_mem (show ‖x‖∈Iic (1:ℝ) from h),indicator_of_mem hx]
    · have hx:x∉K:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using h
      rw [indicator_of_notMem (show ‖x‖∉Iic (1:ℝ) from h),indicator_of_notMem hx]
  have h1 : IntegrableOn (fun _:PhysSpace=>1:PhysSpace→ℝ) K volume :=
    integrableOn_const ((IsCompact.measure_lt_top (μ:=volume) (isCompact_closedBall (0:PhysSpace) 1)).ne)
  exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (h0.add h1)

theorem radial_core_majorant_nonneg (x:PhysSpace) : 0≤radialCoreMajorant x := by
  unfold radialCoreMajorant
  by_cases hx:x∈Metric.closedBall (0:PhysSpace) 1
  · rw [indicator_of_mem hx];positivity
  · rw [indicator_of_notMem hx]

lemma regularized_inverse_le_singular (ε:ℝ) (hε:0<ε) (x:PhysSpace) (hx:x≠0) :
    regularizedInverse ε 0 x≤(‖x‖^2)⁻¹ := by
  unfold regularizedInverse
  rw [sub_zero]
  exact inv_anti₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) (by linarith)

theorem regularized_radial_H_dominated (ε:ℝ) (hε:0<ε) (χ:ℝ→ℝ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (hχb:∀ t,|χ t|≤1) (l:Fin 3)
    (x:PhysSpace) (hx:x≠0) :
    |regularizedRadialH ε χ l x|≤coulombPrefactor*radialCoreMajorant x := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  have hc :0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hq:0≤regularizedInverse ε 0 x:=(regularizedInverse_pos ε hε 0 x).le
  unfold radialCoreMajorant
  by_cases hk:x∈K
  · rw [indicator_of_mem hk]
    have hr:‖x‖≤1:=by simpa [K,Metric.mem_closedBall,dist_zero_right] using hk
    have hco:|⟪physBasis l,x⟫|≤1:=(physBasis_inner_abs l x).trans hr
    unfold regularizedRadialH
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hq]
    calc
     coulombPrefactor*|χ (‖x‖^2)| * |⟪physBasis l,x⟫| * regularizedInverse ε 0 x
         ≤ coulombPrefactor*regularizedInverse ε 0 x := by
       have h1:=mul_le_mul_of_nonneg_left (hχb (‖x‖^2)) hc
       have h2:=mul_le_mul h1 hco (abs_nonneg _) (by positivity : 0≤coulombPrefactor*1)
       norm_num at h2
       exact mul_le_mul_of_nonneg_right h2 hq
     _ ≤ coulombPrefactor*((‖x‖^2)⁻¹+1) := mul_le_mul_of_nonneg_left
          ((regularized_inverse_le_singular ε hε x hx).trans (by linarith)) hc
  · rw [indicator_of_notMem hk, mul_zero]
    have hr:1≤‖x‖:=le_of_lt (lt_of_not_ge (show ¬‖x‖≤1 from fun hy=>hk (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hy)))
    rw [regularized_radial_H_exterior ε χ hcut l x hr,abs_zero]

theorem regularized_radial_div_dominated (ε:ℝ) (hε:0<ε) (χ:ℝ→ℝ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) (hχb:∀ t,|χ t|≤1)
    (D:ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D) (x:PhysSpace) (hx:x≠0) :
    |regularizedRadialDiv ε χ x|≤coulombPrefactor*(3+2*D)*radialCoreMajorant x := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  let q:=regularizedInverse ε 0 x
  have hc :0≤coulombPrefactor:=by unfold coulombPrefactor;positivity
  have hq:0≤q:=(regularizedInverse_pos ε hε 0 x).le
  have hqr:q*‖x‖^2≤1:=by simpa [q] using regularized_inverse_times_distance_square ε hε 0 x
  have hK:0≤3*q-2*q^2*‖x‖^2:=by nlinarith only [mul_le_mul_of_nonneg_left hqr (show 0≤2*q by positivity),hq]
  have hK':3*q-2*q^2*‖x‖^2≤3*q:=sub_le_self _ (by positivity)
  unfold radialCoreMajorant
  by_cases hk:x∈K
  · rw [indicator_of_mem hk]
    unfold regularizedRadialDiv
    rw [abs_mul,abs_of_nonneg hc]
    rw [mul_assoc coulombPrefactor]
    apply mul_le_mul_of_nonneg_left _ hc
    change |χ (‖x‖^2)*(3*q-2*q^2*‖x‖^2)+2*deriv χ (‖x‖^2)*q*‖x‖^2|≤_
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg hK,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_of_nonneg hq,abs_of_nonneg (sq_nonneg ‖x‖)]
    have h1:=mul_le_mul_of_nonneg_right (hχb (‖x‖^2)) hK
    have h2:2*|deriv χ (‖x‖^2)| *q*‖x‖^2≤2*D:=by
      have h:=mul_le_mul (mul_le_mul_of_nonneg_left (hDb (‖x‖^2)) (by norm_num : 0≤(2:ℝ))) hqr
        (by positivity : 0≤q*‖x‖^2) (by positivity : 0≤2*D)
      nlinarith only [h]
    have hq' := regularized_inverse_le_singular ε hε x hx
    change q≤(‖x‖^2)⁻¹ at hq'
    nlinarith only [h1,h2,hK',hq',mul_nonneg hD (inv_nonneg.mpr (sq_nonneg ‖x‖))]
  · rw [indicator_of_notMem hk,mul_zero]
    have hr:1<‖x‖:=lt_of_not_ge (show ¬‖x‖≤1 from fun hy=>hk (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hy))
    have ht:(1/4:ℝ)<‖x‖^2:=by nlinarith only [hr,sq_nonneg (‖x‖-1)]
    simp [regularizedRadialDiv,hcut _ ht,cutoff_deriv_zero_on_open_tail χ (1/4) 0 hcut ht]

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.radial_core_majorant_integrable
#print axioms NeutralFrohlichGram.regularized_radial_H_dominated
#print axioms NeutralFrohlichGram.regularized_radial_div_dominated
