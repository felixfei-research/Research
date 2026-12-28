import LuRowlettActualThreeCoordinateWeakExtraction
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem actualPoissonCorrectionGlobalBound (v:AnnularGradientL2) :
    ‖poissonGradientCorrection v‖≤‖closedAnnularTestGradients.starProjection‖*‖v‖ ∧
    ‖poissonCorrectionValue v‖≤‖closedGradientValueCLM‖*‖closedAnnularTestGradients.starProjection‖*‖v‖ := by
  have hg:‖poissonGradientCorrection v‖≤‖closedAnnularTestGradients.starProjection‖*‖v‖:=
    closedAnnularTestGradients.starProjection.le_opNorm v
  refine ⟨hg,?_⟩
  calc
    _≤‖closedGradientValueCLM‖*‖poissonGradientCorrection v‖:=closedGradientValueCLM.le_opNorm _
    _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)

theorem actualCorrectionCoordinateVanishing (V:ℕ→AnnularGradientL2)
    (h:∀ ε>0,∀ᶠ n in atTop,∀ T:AnnularSmoothTest,|⟪V n,T.grad⟫_ℝ|≤ε*Real.sqrt T.energy) :
    Tendsto (fun n=>(poissonGradientCorrection (V n)).1) atTop (𝓝 0) ∧
    Tendsto (fun n=>(poissonGradientCorrection (V n)).2) atTop (𝓝 0) := by
  have hg:=(actualPoissonGradientVanishing V h).1
  have hc:= (WithLp.prodContinuousLinearEquiv 2 ℝ AnnularScalarL2 AnnularScalarL2).continuous
  exact ⟨by simpa using hc.fst.continuousAt.tendsto.comp hg,
    by simpa using hc.snd.continuousAt.tendsto.comp hg⟩

theorem actualCorrectionTransferStrongL2 (A C:ℕ→AnnularScalarL2) (f:ℂ→ℝ)
    (U:Set ℂ) (hU:U⊆annulus) (hf:MemLp f 2 (volume.restrict U))
    (hC:Tendsto C atTop (𝓝 0))
    (hR:Tendsto (fun n=>∫ w in U,‖(A n-C n) w-f w‖^2) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ w in U,‖A n w-f w‖^2) atTop (𝓝 0) := by
  have hCn:Tendsto (fun n=>∫ w in U,‖C n w‖^2) atTop (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _)
      (Eventually.of_forall fun n=>l2CoordinateIntegralLocalBound (C n) U hU)
    simpa using hC.norm.pow 2
  have hbound:∀ n,(∫ w in U,‖A n w-f w‖^2)≤
      2*(∫ w in U,‖(A n-C n) w-f w‖^2)+2*(∫ w in U,‖C n w‖^2):=by
    intro n
    have ha:MemLp (fun w=>A n w-f w) 2 (volume.restrict U):=
      ((Lp.memLp (A n)).mono_measure (Measure.restrict_mono hU le_rfl)).sub hf
    have hr:MemLp (fun w=>(A n-C n) w-f w) 2 (volume.restrict U):=
      ((Lp.memLp (A n-C n)).mono_measure (Measure.restrict_mono hU le_rfl)).sub hf
    have hc:MemLp (fun w=>C n w) 2 (volume.restrict U):=(Lp.memLp (C n)).mono_measure (Measure.restrict_mono hU le_rfl)
    have hiA:Integrable (fun w=>‖A n w-f w‖^2) (volume.restrict U):=by
      simpa [ENNReal.toReal_ofNat,Real.rpow_two] using ha.integrable_norm_rpow (by norm_num) (by norm_num)
    have hiR:Integrable (fun w=>‖(A n-C n) w-f w‖^2) (volume.restrict U):=by
      simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hr.integrable_norm_rpow (by norm_num) (by norm_num)
    have hiC:Integrable (fun w=>‖C n w‖^2) (volume.restrict U):=by
      simpa [ENNReal.toReal_ofNat,Real.rpow_two] using hc.integrable_norm_rpow (by norm_num) (by norm_num)
    have he:∀ᵐ w∂(volume.restrict U),‖A n w-f w‖^2≤2*‖(A n-C n) w-f w‖^2+2*‖C n w‖^2:=by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hU (Lp.coeFn_sub (A n) (C n))] with w hw
      change (A n-C n) w=A n w-C n w at hw
      rw [hw]
      simp only [Real.norm_eq_abs,sq_abs]
      nlinarith [sq_nonneg (A n w-C n w-f w-C n w)]
    exact (integral_mono_ae hiA ((hiR.const_mul 2).add (hiC.const_mul 2)) he).trans_eq
      (by simpa only [Pi.add_apply,integral_const_mul] using integral_add (hiR.const_mul 2) (hiC.const_mul 2))
  apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _) (Eventually.of_forall hbound)
  simpa using (hR.const_mul (2:ℝ)).add (hCn.const_mul (2:ℝ))

#print axioms actualPoissonCorrectionGlobalBound
#print axioms actualCorrectionTransferStrongL2
end
end LuRowlettLogPotential
