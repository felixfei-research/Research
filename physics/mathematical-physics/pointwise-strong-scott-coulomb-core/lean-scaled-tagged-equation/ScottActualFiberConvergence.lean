import ScottSpectatorSliceGeometry

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {X Y H:Type*}[MeasurableSpace X][MeasurableSpace Y]
  [NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {μ:Measure X}{ν:Measure Y}[SFinite μ][SFinite ν]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "P" => Lp H 2 (μ.prod ν)
set_option maxHeartbeats 1600000

theorem actual_product_memLp_slice (u:P):
    ∀ᵐ x ∂ν,MemLp (fun y=>u (y,x)) 2 μ:=by
  have h:=Lp.memLp u
  have hi:=h.norm.integrable_sq
  filter_upwards [h.1.prodMk_right,hi.prod_left_ae] with x hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

/-- Simultaneous strong subsequential fibre convergence for two actual
product L² sequences. The fibre squared errors are nonnegative L¹
fields with global integrals tending to zero. -/
theorem actual_product_fiber_subsequence (u v:P)(U V:ℕ→P)
    (hU:Tendsto U atTop (𝓝 u))(hV:Tendsto V atTop (𝓝 v)):
    ∃ σ:ℕ→ℕ,StrictMono σ ∧ ∀ᵐ x ∂ν,
      Tendsto (fun n=>∫ y,‖U (σ n) (y,x)-u (y,x)‖^2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ y,‖V (σ n) (y,x)-v (y,x)‖^2 ∂μ) atTop (𝓝 0):=by
  let E:=fun n (x:Y)=>∫ y,‖U n (y,x)-u (y,x)‖^2 ∂μ
  let F:=fun n (x:Y)=>∫ y,‖V n (y,x)-v (y,x)‖^2 ∂μ
  have hEInt (n:ℕ):Integrable (fun p:X×Y=>‖U n p-u p‖^2) (μ.prod ν):=
    (((Lp.memLp (U n)).sub (Lp.memLp u)).norm.integrable_sq)
  have hFInt (n:ℕ):Integrable (fun p:X×Y=>‖V n p-v p‖^2) (μ.prod ν):=
    (((Lp.memLp (V n)).sub (Lp.memLp v)).norm.integrable_sq)
  have hE (n:ℕ):Integrable (E n) ν:=(hEInt n).integral_prod_right
  have hF (n:ℕ):Integrable (F n) ν:=(hFInt n).integral_prod_right
  have hnE (n:ℕ)(x:Y):0≤E n x:=integral_nonneg (fun _=>sq_nonneg _)
  have hnF (n:ℕ)(x:Y):0≤F n x:=integral_nonneg (fun _=>sq_nonneg _)
  let K:=fun n=>(memLp_one_iff_integrable.mpr ((hE n).add (hF n))).toLp (E n+F n)
  have hK (n:ℕ):‖K n‖=‖U n-u‖^2+‖V n-v‖^2:=by
    rw [L1.norm_eq_integral_norm]
    have h0:(∫ x,‖K n x‖ ∂ν)=∫ x,(E n x+F n x) ∂ν:=by
      apply integral_congr_ae
      filter_upwards [(memLp_one_iff_integrable.mpr ((hE n).add (hF n))).coeFn_toLp] with x hx
      change K n x=E n x+F n x at hx
      rw [hx,Real.norm_of_nonneg (add_nonneg (hnE n x) (hnF n x))]
    rw [h0,integral_add (hE n) (hF n),lp_diff_norm_sq_integral,lp_diff_norm_sq_integral]
    congr 1
    · exact (integral_prod_symm _ (hEInt n)).symm
    · exact (integral_prod_symm _ (hFInt n)).symm
  have hlim:Tendsto K atTop (𝓝 (0:Lp ℝ 1 ν)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,hK]
    have h1: Tendsto (fun n=>‖U n-u‖^2) atTop (𝓝 0):=by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hU).pow 2
    have h2: Tendsto (fun n=>‖V n-v‖^2) atTop (𝓝 0):=by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hV).pow 2
    simpa using h1.add h2
  obtain ⟨σ,hσ,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hKAE:∀ᵐ x ∂ν,∀ n,K n x=E n x+F n x:=ae_all_iff.mpr (fun n=>
     (memLp_one_iff_integrable.mpr ((hE n).add (hF n))).coeFn_toLp)
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hAE,hKAE,Lp.coeFn_zero ℝ 1 ν] with x hx he hz
  have hsum:Tendsto (fun n=>E (σ n) x+F (σ n) x) atTop (𝓝 0):=by
    rw [hz] at hx
    exact hx.congr (fun n=>he (σ n))
  exact ⟨squeeze_zero (fun n=>hnE _ _) (fun n=>by linarith [hnF (σ n) x]) hsum,
    squeeze_zero (fun n=>hnF _ _) (fun n=>by linarith [hnE (σ n) x]) hsum⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_product_memLp_slice
#print axioms ScottKinetic.actual_product_fiber_subsequence
