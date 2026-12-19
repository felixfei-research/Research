import GranularEntropyProximity
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace GranularLocal

/-- Ordered coordinate derivatives evaluated on actual Euclidean unit vectors. -/
noncomputable def cartesianJetEnergy (n : ℕ) (indices : Fin n→Fin 3) (f : Vel→ℝ) :=
  ∫ v, (iteratedFDeriv ℝ n f v (fun i=>EuclideanSpace.single (indices i) (1:ℝ)))^2

noncomputable def cartesianSobolevSize (k : ℕ) (f : Vel→ℝ) :=
  Real.sqrt (∑ n ∈ Finset.range (k+1), ∑ indices : Fin n→Fin 3, cartesianJetEnergy n indices f)

lemma coordinate_jet_le {f : Vel→ℝ} (hsm : ContDiff ℝ (↑(⊤:ℕ∞)) f) (hcs : HasCompactSupport f)
    (n : ℕ) (indices : Fin n→Fin 3) : cartesianJetEnergy n indices f≤jetEnergy n f := by
  let U : Fin n→Vel := fun i=>EuclideanSpace.single (indices i) (1:ℝ)
  have hpt (v : Vel) : (iteratedFDeriv ℝ n f v U)^2 ≤ ‖iteratedFDeriv ℝ n f v‖^2 := by
    have h := (iteratedFDeriv ℝ n f v).le_opNorm U
    have he : ∀ i, ‖U i‖=1 := fun i=>by simp [U,EuclideanSpace.norm_single]
    simp only [he,Finset.prod_const_one,mul_one] at h
    rw [←sq_abs (iteratedFDeriv ℝ n f v U)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hc := hsm.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top : (↑(n:ℕ∞):WithTop ℕ∞)≤_)
  have hL : Continuous (fun v=>(iteratedFDeriv ℝ n f v U)^2) :=
    ((continuous_eval_const U).comp hc).pow 2
  have hcJ : HasCompactSupport (iteratedFDeriv ℝ n f) := hcs.iteratedFDeriv n
  have hLcs : HasCompactSupport (fun v=>(iteratedFDeriv ℝ n f v U)^2) := by
    have hs : HasCompactSupport (fun v=>iteratedFDeriv ℝ n f v U) :=
      hcJ.comp_left (g:=fun T : ContinuousMultilinearMap ℝ (fun _ : Fin n=>Vel) ℝ=>T U) (by simp)
    exact hs.comp_left (g:=fun r : ℝ=>r^2) (by norm_num)
  have hRcs : HasCompactSupport (fun v=>‖iteratedFDeriv ℝ n f v‖^2) := hcJ.norm.comp_left (g:=fun r : ℝ=>r^2) (by norm_num)
  exact integral_mono (hL.integrable_of_hasCompactSupport hLcs)
    ((hc.norm.pow 2).integrable_of_hasCompactSupport hRcs) hpt

theorem actual_partIII_cartesian_sobolev (Δ : ℝ→Vel→ℝ)
    (hsm : ∀ᶠ R in atTop,ContDiff ℝ (↑(⊤:ℕ∞)) (Δ R) ∧ HasCompactSupport (Δ R))
    (hJ : ∀ k,Tendsto (fun R=>strongSobolevSize k (Δ R)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun R=>cartesianSobolevSize k (Δ R)) atTop (𝓝 0) := by
  have hsq (n : ℕ) : Tendsto (fun R=>jetEnergy n (Δ R)) atTop (𝓝 0) := by
    have h := (hJ n).pow 2
    simp only [zero_pow (by norm_num : (2:ℕ)≠0)] at h
    apply squeeze_zero' (Eventually.of_forall (fun R=>integral_nonneg (fun _=>sq_nonneg _))) _ h
    filter_upwards with R
    unfold strongSobolevSize
    have h0 : 0≤∑ i ∈ Finset.range (n+1),jetEnergy i (Δ R) :=
      Finset.sum_nonneg (fun i _=>integral_nonneg (fun _=>sq_nonneg _))
    rw [Real.sq_sqrt h0]
    change jetEnergy n (Δ R)≤∑ i ∈ Finset.range (n+1),jetEnergy i (Δ R)
    exact Finset.single_le_sum (f := fun i=>jetEnergy i (Δ R))
      (fun i _=>integral_nonneg (fun _=>sq_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have ht (n : ℕ) (i : Fin n→Fin 3) :
      Tendsto (fun R=>cartesianJetEnergy n i (Δ R)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun R=>integral_nonneg (fun _=>sq_nonneg _)) ?_ (hsq n)
    exact hsm.mono (fun R hR=>coordinate_jet_le hR.1 hR.2 n i)
  have hsum (n : ℕ) :
      Tendsto (fun R=>∑ indices : Fin n→Fin 3,cartesianJetEnergy n indices (Δ R)) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun i _=>ht n i)
  simpa [cartesianSobolevSize] using
    (tendsto_finset_sum (Finset.range (k+1)) (fun n _=>hsum n)).sqrt

end GranularLocal
