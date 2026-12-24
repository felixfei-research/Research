import LiebActualHardyUnregularizedGraph

/-! The relative Hardy estimate passes to actual differences of
strong wave graphs. This yields the manuscript's vanishing scaled
projected-tube mass without fermionic oddness whenever D>2. -/
set_option maxHeartbeats 2300000
noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_hardy_divided_graph_strong (hD:2<N*(d+1))
    (F:ℕ→ActualPhysicalConfigApprox N d H) (G:ActualPhysicalConfigApprox N d H)
    (hJ:∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-G.jet i x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,‖((actualPhysicalConfigRadius x)⁻¹ • (F n).value x)-
      ((actualPhysicalConfigRadius x)⁻¹ • G.value x)‖^2) atTop (𝓝 0) := by
  let L: H→L[ℝ] H:= -ContinuousLinearMap.id ℝ H
  let W n := (F n).add (G.mapCLM L)
  let a:=actualHardyLambda N d
  have ha:0<a:=actual_hardy_lambda_pos hD
  have hV n x : (W n).value x=(F n).value x-G.value x := by simp [W,L,ActualPhysicalConfigApprox.add,ActualPhysicalConfigApprox.mapCLM,sub_eq_add_neg]
  have hW n i x : (W n).jet i x=(F n).jet i x-G.jet i x := by simp [W,L,ActualPhysicalConfigApprox.add,ActualPhysicalConfigApprox.mapCLM,sub_eq_add_neg]
  have hB n:= (actual_hardy_graph_unregularized hD (W n)).2
  simp_rw [hV,hW,smul_sub] at hB
  have hBound n: (∫ x,‖((actualPhysicalConfigRadius x)⁻¹ • (F n).value x)-
      ((actualPhysicalConfigRadius x)⁻¹ • G.value x)‖^2)≤(∑ i:I,∫ x,‖(F n).jet i x-G.jet i x‖^2)/a^2 := by
    exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by simpa only [mul_comm] using hB n)
  have hT: Tendsto (fun n=>∑ i:I,∫ x,‖(F n).jet i x-G.jet i x‖^2) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _=>hJ i)
  exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hBound
    (by simpa only [div_eq_mul_inv,zero_mul] using hT.mul_const ((a^2)⁻¹))

theorem actual_hardy_divided_shrinking (hD:2<N*(d+1)) (F:ℕ→ActualPhysicalConfigApprox N d H) (G:ActualPhysicalConfigApprox N d H)
    (hJ:∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-G.jet i x‖^2) atTop (𝓝 0))
    (ell:ℕ→ℝ) (hL:Tendsto ell atTop (𝓝 0)) :
    Tendsto (fun n=>∫ x,(tubeWeight actualPhysicalConfigRadius (ell n) x*
      ‖(actualPhysicalConfigRadius x)⁻¹ • (F n).value x‖)^2) atTop (𝓝 0) := by
  let V n x := (actualPhysicalConfigRadius x)⁻¹ • (F n).value x
  let W x := (actualPhysicalConfigRadius x)⁻¹ • G.value x
  have hV n : MemLp (V n) 2 := (actual_hardy_graph_unregularized hD (F n)).1
  have hW : MemLp W 2 := (actual_hardy_graph_unregularized hD G).1
  have hD' n:= (hV n).sub hW
  have hN:0<N := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hD
  have hZ : ∀ᵐ x:X ∂volume,actualPhysicalConfigRadius x=0→W x=0 := by
    filter_upwards [actual_physical_radius_ae_nonzero (d:=d) hN] with x hx
    exact fun h=>False.elim (hx h)
  exact actual_shrinking_tube_kinetic volume actualPhysicalConfigRadius actual_physical_radius_measurable
    actual_physical_radius_nonnegative ell hL W V hW.aestronglyMeasurable (fun n=>(hV n).aestronglyMeasurable)
    ((memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW)
    (fun n=>(memLp_two_iff_integrable_sq_norm (hV n).aestronglyMeasurable).mp (hV n))
    (fun n=>(memLp_two_iff_integrable_sq_norm (hD' n).aestronglyMeasurable).mp (hD' n))
    (actual_hardy_divided_graph_strong hD F G hJ) hZ

theorem actual_hardy_scaled_tube_vanishes (hD:2<N*(d+1))
    (F:ℕ→ActualPhysicalConfigApprox N d H) (G:ActualPhysicalConfigApprox N d H)
    (hJ:∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-G.jet i x‖^2) atTop (𝓝 0))
    (ell:ℕ→ℝ) (hℓ:∀ n,0<ell n) (hL:Tendsto ell atTop (𝓝 0)) :
    Tendsto (fun n=>(∫ x,(tubeWeight actualPhysicalConfigRadius (ell n) x*‖(F n).value x‖)^2)/(ell n)^2) atTop (𝓝 0) := by
  have hT:=actual_hardy_divided_shrinking hD F G hJ ell hL
  have hN:0<N := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hD
  have hBound n : (∫ x,(tubeWeight actualPhysicalConfigRadius (ell n) x*‖(F n).value x‖)^2)/(ell n)^2≤
      4*(∫ x,(tubeWeight actualPhysicalConfigRadius (ell n) x*‖(actualPhysicalConfigRadius x)⁻¹ • (F n).value x‖)^2) := by
    let M:=tubeWeight (actualPhysicalConfigRadius:X→ℝ) (ell n)
    have hM: AEStronglyMeasurable M volume := (actual_physical_tube_weight_measurable (ell n)).aestronglyMeasurable
    have hMB x : ‖M x‖≤1 := by unfold M tubeWeight; split_ifs <;> norm_num
    have hF:=actual_Hilbert_multiplier_memLp M (F n).value hM (F n).valueMem 1 hMB
    have hV:=actual_Hilbert_multiplier_memLp M _ hM (actual_hardy_graph_unregularized hD (F n)).1 1 hMB
    have hI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    have hI' := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
    have hMn x : 0≤M x := (actual_physical_tube_weight_bound (ell n) x).1
    rw [←integral_div,←integral_const_mul]
    apply integral_mono_ae (by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hMn _),M] using hI.div_const ((ell n)^2))
      (by simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hMn _),M] using hI'.const_mul 4)
    filter_upwards [actual_physical_radius_ae_nonzero (d:=d) hN] with x hx
    have hR:=lt_of_le_of_ne (actual_physical_radius_nonnegative x) hx.symm
    unfold tubeWeight
    by_cases h:actualPhysicalConfigRadius x≤2*ell n
    · rw [if_pos h,one_mul,one_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR.le),←div_eq_inv_mul]
      exact actual_tube_Hardy_scaled_pointwise _ _ _ hR (hℓ n) h
    · simp only [if_neg h,zero_mul,zero_pow (by decide : 2≠0),zero_div,mul_zero,le_refl]
  exact squeeze_zero (fun n=>div_nonneg (integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _)) hBound
    (by simpa only [mul_zero] using hT.const_mul 4)

variable {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "V" => ActualSpinFibre N s K

theorem actual_projected_Hardy_scaled_tube_vanishes (hD:2<N*(d+1)) (Ω:Set X)
    (v:ℕ→X→V) (w:ℕ→I→X→V) (v0:X→V) (w0:I→X→V)
    (h:∀ n,ActualConfigSmoothDirichletGraph Ω (v n) (w n))
    (h0:ActualConfigSmoothDirichletGraph Ω v0 w0)
    (ell:ℕ→ℝ) (hℓ:∀ n,0<ell n) (hL:Tendsto ell atTop (𝓝 0))
    (hJ:∀ i,Tendsto (fun n=>∫ x,‖w n i x-w0 i x‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>actualPhysicalTubeCost (ell n) (fun x=>actualSpinAllOneProjection (v n x))/(ell n)^2) atTop (𝓝 0) := by
  let P:V→L[ℝ] V:=actualSpinAllOneProjection
  choose F hFv hFj hFdom _ _ using h
  obtain ⟨G,hGv,hGj,hGdom,_,_⟩:=h0
  have hJ' i : Tendsto (fun n=>∫ x,‖(F n).jet i x-G.jet i x‖^2) atTop (𝓝 0) := by simp_rw [hFj,hGj]; exact hJ i
  have hP i:=actual_clm_L2_strong P (fun n=>(F n).jet i) (G.jet i) (fun n=>(F n).jetMem i) (G.jetMem i) (hJ' i)
  have hS:=actual_hardy_scaled_tube_vanishes hD (fun n=>(F n).mapCLM P) (G.mapCLM P) hP ell hℓ hL
  simpa only [ActualPhysicalConfigApprox.mapCLM,hFv,P,actualPhysicalTubeCost] using hS

#print axioms actual_hardy_divided_graph_strong
#print axioms actual_hardy_divided_shrinking
#print axioms actual_hardy_scaled_tube_vanishes
#print axioms actual_projected_Hardy_scaled_tube_vanishes
end LiebFiniteSpinSewing
