import LondonActualSoftNewtonApproxIdentity

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3800000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Actual distributional Coulomb point divergence, with the exact
normalization for arbitrary three-dimensional Haar measure:
3 times unit-ball mass. The 4π physical coefficient follows for
canonical normalized volume. No supplied Newton divergence. -/
theorem actual_london_point_kernel_second_weak (hDim:Module.finrank ℝ E=3):
    LondonPointKernelSecondWeak (E:=E) μ (3*μ.real (ball (0:E) 1)):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  intro y U V hU hV hD hS
  obtain ⟨R,hR,hs⟩:=hS
  obtain ⟨_,hVI,C,hC,hVB⟩:=actual_london_compact_test_gradient μ U V hV hD hR hs
  obtain ⟨B,hB,hUB⟩:=actual_london_compact_scalar_bound U hU hs
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  have hd(n:ℕ):0<δ n:=by unfold δ;positivity
  have hn:∀ᵐ x ∂μ,x≠y:=by simp [ae_iff,measure_singleton]
  have hI:Integrable (fun x=>(londonCoulombKernel y x)^2*‖V x‖) μ:=by
    obtain ⟨H,_⟩:=actual_london_inverse_square_weighted_bound μ hDim (fun x=>‖V x‖) hV.norm hVI.norm hC
      (fun x=>by simpa using hVB x) y
    simpa using H
  have hK(x:E):londonCoulombKernel x y=londonCoulombKernel y x:=by
    unfold londonCoulombKernel
    rw [norm_sub_rev]
  have hG(n:ℕ):Continuous (fun x=>londonSoftNewtonGradient (δ n) x y):=by
    convert (actual_london_soft_newton_continuous (hd n) y).2.neg using 1
    funext x
    exact (actual_london_soft_gradient_antisymm (δ n) x y).symm
  have HL:Tendsto (fun n:ℕ=>∫x,inner ℝ (londonSoftNewtonGradient (δ n) x y) (V x) ∂μ) atTop
      (𝓝 (∫x,inner ℝ (londonNewtonGradient x y) (V x) ∂μ)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun x=>(londonCoulombKernel y x)^2*‖V x‖) ?_ ?_ hI ?_
    · exact Eventually.of_forall (fun n=>((hG n).inner hV).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      filter_upwards [hn] with x hx
      refine (norm_inner_le_norm _ _).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [←hK x,show londonSoftNewtonGradient (δ n) x y=-londonSoftNewtonGradient (δ n) y x
        from (actual_london_soft_gradient_antisymm (δ n) x y).symm,norm_neg]
      rw [hK x]
      exact ((actual_london_soft_newton_bounds (hd n) y x).2.2.2 hx).2
    · filter_upwards [hn] with x hx
      exact (actual_london_soft_newton_limit x y (Ne.symm hx)).2.inner tendsto_const_nhds
  have HR:=actual_london_soft_density_test_limit μ hDim y U hU hB hUB
  have HE:(fun n:ℕ=>∫x,inner ℝ (londonSoftNewtonGradient (δ n) x y) (V x) ∂μ)=
      fun n:ℕ=>∫x,londonSoftNewtonDensity (δ n) y x*U x ∂μ:=by
    funext n
    exact actual_london_soft_newton_weak_divergence μ hDim (hd n) y U V hU hV hD hR hs
  rw [HE] at HL
  exact tendsto_nhds_unique HL HR

theorem actual_london_physical_point_kernel_second_weak
    (hDim:Module.finrank ℝ E=3)(hVolume:μ.real (ball (0:E) 1)=4*Real.pi/3):
    LondonPointKernelSecondWeak (E:=E) μ (4*Real.pi):=by
  have H:=actual_london_point_kernel_second_weak μ hDim
  rw [hVolume,show 3*(4*Real.pi/3)=4*Real.pi by ring] at H
  exact H

#print axioms actual_london_point_kernel_second_weak
#print axioms actual_london_physical_point_kernel_second_weak
end
end LondonLower
