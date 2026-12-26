import LondonActualIonicManyBodyGap
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 20000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {I:Type*} [Fintype I]

lemma london_site_slope_actual_fderiv (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F)(x:S→E)(i:S)(v:E):
    londonSiteSlope F x i v=fderiv ℝ F x (Pi.single i v):=by
  unfold londonSiteSlope
  simp_rw [london_site_line_eq_add_single]
  have H:HasDerivAt (fun t:ℝ=>x+t•(Pi.single i v:S→E)) (Pi.single i v) 0:=by
    simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i v:S→E)).const_add x)
  have HD:HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ)•(Pi.single i v:S→E)):=by simpa using ((hF.differentiable (by norm_num)) x).hasFDerivAt
  exact (HD.comp_hasDerivAt 0 H).deriv

/-- Arbitrary compact C¹ finite-coordinate physical waves have all
actual kinetic and individual Coulomb contributions absolutely
integrable. This removes the form-admissibility premise from the
ionic manybody gap on the literal compact core. -/
theorem actual_london_ionic_compact_core_admissible (hDim:Module.finrank ℝ E=3)(b:I→E)
    (F:(S→E)→ℝ)(hF:ContDiff ℝ 1 F){T:ℝ}(hT:0≤T)
    (hSupp:∀x:S→E,∀i:S,T≤‖x i‖→F x=0):
    londonGroupFormAdmissible μ b F:=by
  let ν:=Measure.pi (fun _:S=>μ)
  let C:=closedBall (0:E) T
  let K:={x:S→E|∀i:S,x i∈C}
  have hK:IsCompact K:=isCompact_pi_infinite (fun _:S=>isCompact_closedBall (0:E) T)
  have hOutside(x:S→E)(hx:x∉K):∃i:S,T<‖x i‖:=by
    by_contra H
    apply hx
    intro i
    have HN:‖x i‖≤T:=le_of_not_gt (fun H'=>H ⟨i,H'⟩)
    simpa [C,mem_closedBall,dist_zero_right] using HN
  have hFS:HasCompactSupport F:=HasCompactSupport.intro hK (fun x hx=>let ⟨i,hi⟩:=hOutside x hx;hSupp x i hi.le)
  have hFL:MemLp F 2 ν:=hF.continuous.memLp_of_hasCompactSupport hFS
  have hSl(i:S)(j:I):MemLp (fun x:S→E=>londonSiteSlope F x i (b j)) 2 ν:=by
    simp_rw [london_site_slope_actual_fderiv F hF]
    have hC:Continuous (fun x:S→E=>fderiv ℝ F x (Pi.single i (b j))):=(hF.continuous_fderiv le_rfl).clm_apply continuous_const
    have hS:HasCompactSupport (fun x:S→E=>fderiv ℝ F x (Pi.single i (b j))):=
      HasCompactSupport.comp_left (g:=(fun A:(S→E)→L[ℝ]ℝ=>A (Pi.single i (b j)))) (hFS.fderiv ℝ) (by simp)
    exact hC.memLp_of_hasCompactSupport hS
  refine ⟨hFL,hSl,?_⟩
  intro i
  obtain ⟨B0,hB0⟩:=hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  let B:=max 0 B0
  let A:=C.indicator (fun _ : E=>(1:ℝ))
  let D:=C.indicator (fun x:E=>1+2*‖x‖⁻¹)
  have hAi:Integrable A μ:=(integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne (by simp))
  have hDi:Integrable D μ:=by
    have H:=actual_london_coulomb_ball_integrable μ hDim T
    have H':Integrable (C.indicator (fun x:E=>‖x‖⁻¹)) μ:=by
      have hEq:londonCoulombKernel (0:E)=(fun x:E=>‖x‖⁻¹):=by funext x;simp [londonCoulombKernel]
      rw [hEq] at H
      exact H
    have H2:=hAi.add (H'.const_mul 2)
    convert H2 using 1
    funext x
    by_cases hx:x∈C <;> simp [A,D,Pi.add_apply,hx]
  let W:=fun k:S=>if k=i then D else A
  have hWi:∀k:S,Integrable (W k) μ:=by intro k;by_cases hk:k=i <;> simp [W,hk,hAi,hDi]
  have hW:Integrable (fun x:S→E=>∏k:S,W k (x k)) ν:=(actual_london_integrable_site_product μ W hWi).1
  have hW0:∀x:S→E,0≤∏k:S,W k (x k):=by
    intro x
    apply Finset.prod_nonneg
    intro k hk
    by_cases hki:k=i
    · subst k
      by_cases hx:x i∈C <;> simp [W,D,hx] <;> positivity
    · by_cases hx:x k∈C <;> simp [W,hki,A,hx] <;> positivity
  have hBound:∀x:S→E,|F x|≤B:=by
    intro x
    by_cases hx:x∈K
    · exact (hB0 x hx).trans (le_max_right _ _)
    · obtain ⟨k,hk⟩:=hOutside x hx
      rw [hSupp x k hk.le,abs_zero]
      exact le_max_left _ _
  have hPoint:∀x:S→E,|1-2*‖x i‖⁻¹| *(F x)^2≤B^2*(∏k:S,W k (x k)):=by
    intro x
    by_cases hx:x∈K
    · have hC:∀k:S,x k∈C:=fun k=>hx k
      have hOne:∏k:S,W k (x k)=1+2*‖x i‖⁻¹:=by
        rw [←Finset.mul_prod_erase Finset.univ (fun k=>W k (x k)) (Finset.mem_univ i)]
        rw [show W i (x i)=1+2*‖x i‖⁻¹ by simp [W,D,hC i]]
        have H:(∏k∈Finset.univ.erase i,W k (x k))=1:=by
          apply Finset.prod_eq_one
          intro k hk
          simp [W,(Finset.mem_erase.mp hk).1,A,hC k]
        rw [H,mul_one]
      rw [hOne]
      have H:|1-2*‖x i‖⁻¹|≤1+2*‖x i‖⁻¹:=by
        refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [inv_nonneg.mpr (norm_nonneg (x i))]
      have hB2: (F x)^2≤B^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBound x) 2
      exact (mul_le_mul H hB2 (sq_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    · obtain ⟨k,hk⟩:=hOutside x hx
      rw [hSupp x k hk.le,zero_pow (by norm_num:2≠0),mul_zero]
      exact mul_nonneg (sq_nonneg _) (hW0 x)
  apply (hW.const_mul (B^2)).mono' ((show Measurable (fun x:S→E=>|1-2*‖x i‖⁻¹|) by measurability).aestronglyMeasurable.mul hFL.integrable_sq.1)
  filter_upwards [] with x
  change |abs (1-2*‖x i‖⁻¹)*(F x)^2|≤_
  rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  exact hPoint x

#print axioms actual_london_ionic_compact_core_admissible
end
end LondonLower
