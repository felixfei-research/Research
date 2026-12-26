import LondonActualParityGalerkinFamily
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma london_l2_tensor_mem (u v:Lp ℝ 2 μ):
    MemLp (fun p:E×E=>u p.1*v p.2) 2 (μ.prod μ):=by
  refine (memLp_two_iff_integrable_sq ((Lp.memLp u).1.comp_fst.mul (Lp.memLp v).1.comp_snd)).2 ?_
  change Integrable (fun p:E×E=>(u p.1*v p.2)^2) (μ.prod μ)
  simp_rw [mul_pow]
  exact (Lp.memLp u).integrable_sq.mul_prod (Lp.memLp v).integrable_sq

def londonL2Tensor (u v:Lp ℝ 2 μ):Lp ℝ 2 (μ.prod μ):=(london_l2_tensor_mem μ u v).toLp _

lemma london_l2_tensor_ae (u v:Lp ℝ 2 μ):∀ᵐp:E×E ∂μ.prod μ,londonL2Tensor μ u v p=u p.1*v p.2:=
  (london_l2_tensor_mem μ u v).coeFn_toLp

/-- Actual product-measure L² inner product factors on separated
orbitals; no abstract tensor Hilbert space is assumed. -/
theorem actual_london_l2_tensor_inner (u v w z:Lp ℝ 2 μ):
    ⟪londonL2Tensor μ u v,londonL2Tensor μ w z⟫_ℝ=⟪u,w⟫_ℝ*⟪v,z⟫_ℝ:=by
  rw [L2.inner_def,L2.inner_def,L2.inner_def]
  calc
    _=∫p:E×E,(u p.1*w p.1)*(v p.2*z p.2) ∂μ.prod μ:=by
      apply integral_congr_ae
      filter_upwards [london_l2_tensor_ae μ u v,london_l2_tensor_ae μ w z] with p h1 h2
      rw [h1,h2,RCLike.inner_apply,RCLike.conj_to_real]
      ring
    _=_:=by
      rw [integral_prod_mul (fun x:E=>u x*w x) (fun x:E=>v x*z x)]
      simp only [RCLike.inner_apply,RCLike.conj_to_real,mul_comm]
lemma london_l2_tensor_norm (u v:Lp ℝ 2 μ):
    ‖londonL2Tensor μ u v‖=‖u‖*‖v‖:=by
  have H:=actual_london_l2_tensor_inner μ u v u v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at H
  have H':‖londonL2Tensor μ u v‖^2=(‖u‖*‖v‖)^2:=by rw [H,mul_pow]
  nlinarith only [H',norm_nonneg (londonL2Tensor μ u v),mul_nonneg (norm_nonneg u) (norm_nonneg v)]

lemma london_l2_tensor_sub_left (u w v:Lp ℝ 2 μ):
    londonL2Tensor μ (u-w) v=londonL2Tensor μ u v-londonL2Tensor μ w v:=by
  apply Lp.ext
  have H:=Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)
  filter_upwards [london_l2_tensor_ae μ (u-w) v,london_l2_tensor_ae μ u v,london_l2_tensor_ae μ w v,
    H.ae (Lp.coeFn_sub u w),Lp.coeFn_sub (londonL2Tensor μ u v) (londonL2Tensor μ w v)] with p h1 h2 h3 h4 h5
  rw [h1,h5,Pi.sub_apply,h2,h3,h4,Pi.sub_apply]
  ring
lemma london_l2_tensor_sub_right (u v z:Lp ℝ 2 μ):
    londonL2Tensor μ u (v-z)=londonL2Tensor μ u v-londonL2Tensor μ u z:=by
  apply Lp.ext
  have H:=Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)
  filter_upwards [london_l2_tensor_ae μ u (v-z),london_l2_tensor_ae μ u v,london_l2_tensor_ae μ u z,
    H.ae (Lp.coeFn_sub v z),Lp.coeFn_sub (londonL2Tensor μ u v) (londonL2Tensor μ u z)] with p h1 h2 h3 h4 h5
  rw [h1,h5,Pi.sub_apply,h2,h3,h4,Pi.sub_apply]
  ring

/-- The literal separated L² product is jointly continuous, with the
quantitative telescoping error used to pass physical H¹ graph cores. -/
theorem actual_london_l2_tensor_tendsto {u v:ℕ→Lp ℝ 2 μ}{a b:Lp ℝ 2 μ}
    (hu:Tendsto u atTop (𝓝 a))(hv:Tendsto v atTop (𝓝 b)):
    Tendsto (fun n=>londonL2Tensor μ (u n) (v n)) atTop (𝓝 (londonL2Tensor μ a b)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hUn: Tendsto (fun n=>‖u n-a‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hVn: Tendsto (fun n=>‖v n-b‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp hv
  have hLim:Tendsto (fun n=>‖u n-a‖*‖v n‖+‖a‖*‖v n-b‖) atTop (𝓝 0):=by
    simpa using (hUn.mul hv.norm).add (hVn.const_mul ‖a‖)
  apply squeeze_zero (fun _=>norm_nonneg _) _ hLim
  intro n
  rw [show londonL2Tensor μ (u n) (v n)-londonL2Tensor μ a b=
    (londonL2Tensor μ (u n) (v n)-londonL2Tensor μ a (v n))+
    (londonL2Tensor μ a (v n)-londonL2Tensor μ a b) by abel]
  exact (norm_add_le _ _).trans_eq (by rw [←london_l2_tensor_sub_left,←london_l2_tensor_sub_right,
      london_l2_tensor_norm,london_l2_tensor_norm])
#print axioms actual_london_l2_tensor_inner
#print axioms actual_london_l2_tensor_tendsto
end
end LondonLower
