import GinibreEdgeConjugation

open NormedSpace MeasureTheory Filter Set
open scoped ENNReal Topology Real SchwartzMap ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1600000

lemma edgeGram_coercive (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a) (f : BulkL2) :
    bulkPositiveBound a 2 * ‖f‖^2 ≤ RCLike.re ⟪f,edgeGram n a f⟫_ℂ := by
  let U := edgeChartUnitary n
  obtain ⟨g,rfl⟩ := U.surjective f
  change bulkPositiveBound a 2 * ‖U g‖^2 ≤ RCLike.re ⟪U g,edgeGram n a (U g)⟫_ℂ
  rw [LinearIsometryEquiv.norm_map,show edgeGram n a (U g) = U _ from edgeChartUnitary_Gram n a ha g,
    U.inner_map_map]
  apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
  unfold bulkN
  have hh : 0 ≤ (n:ℝ) := by positivity
  linarith

theorem edgeGramInverse_strong (P : BulkEnd) (hself : P.adjoint = P)
    (hP : ∀ f, Tendsto (fun n => edgeProjector n f) atTop (𝓝 (P f)))
    (a : ℝ) (ha : Real.sqrt 2 < a) (f : BulkL2) :
    Tendsto (fun n => Ring.inverse (edgeGram n a) f) atTop (𝓝 ((2*a) • f)) := by
  let T : BulkEnd := (2*a)⁻¹ • (1 : BulkEnd)
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hT : ∀ g, Tendsto (fun n => edgeGram n a g) atTop (𝓝 (T g)) := fun g => by
    simpa only [T, ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply] using
      edgeGram_strong P hself hP a ha g
  have hTco (g : BulkL2) : c * ‖g‖^2 ≤ RCLike.re ⟪g,T g⟫_ℂ := by
    have hh : Tendsto (fun n => RCLike.re ⟪g,edgeGram n a g⟫_ℂ) atTop (𝓝 (RCLike.re ⟪g,T g⟫_ℂ)) :=
      ((RCLike.reCLM (K := ℂ)).continuous.tendsto _).comp
        ((tendsto_const_nhds (x := g)).inner (hT g))
    refine ge_of_tendsto (x := (atTop : Filter ℕ)) hh ?_
    exact Eventually.of_forall (fun n => edgeGram_coercive n a ha g)
  have he := bulkCoercive_inverse_strong (fun n => edgeGram n a) T c hc
    (fun n g => edgeGram_coercive n a ha g) hTco hT f
  have hU := bulkCoercive_isUnit T c hc hTco
  have hnon : 2*a ≠ 0 := by nlinarith [Real.sqrt_nonneg 2]
  have hId : T ((2*a) • f) = f := by
    unfold T
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,smul_smul,inv_mul_cancel₀ hnon,one_smul]
  have hI : Ring.inverse T f = (2*a) • f := by
    calc
      _ = Ring.inverse T (T ((2*a) • f)) := congrArg (fun x : BulkL2 => Ring.inverse T x) hId.symm
      _ = _ := by rw [← ContinuousLinearMap.mul_apply,Ring.inverse_mul_cancel T hU,
        ContinuousLinearMap.one_apply]
  exact hI ▸ he

theorem edgeChartUnitary_GramInverse (n : ℕ) (a : ℝ) (ha : Real.sqrt 2 < a) (f : BulkL2) :
    Ring.inverse (edgeGram n a) (edgeChartUnitary n f) =
      edgeChartUnitary n (Ring.inverse (bulkFiniteGram (bulkN n) (bulkN_pos n)
        (Real.sqrt 2) 2 (by norm_num) a) f) := by
  let U := edgeChartUnitary n
  let G := bulkFiniteGram (bulkN n) (bulkN_pos n) (Real.sqrt 2) 2 (by norm_num) a
  let M := edgeGram n a
  let c := bulkPositiveBound a 2
  have hc : 0 < c := Real.exp_pos _
  have hG : IsUnit G := bulkCoercive_isUnit G c hc (by
    intro g
    apply bulkFiniteGram_coercive _ _ _ _ (by norm_num)
    unfold bulkN
    have hh : 0 ≤ (n:ℝ) := by positivity
    linarith)
  have hM : IsUnit M := bulkCoercive_isUnit M c hc (edgeGram_coercive n a ha)
  have hid : M (U (Ring.inverse G f)) = U f := by
    rw [show M (U (Ring.inverse G f)) = U (G (Ring.inverse G f)) from
      edgeChartUnitary_Gram n a ha (Ring.inverse G f),
      ← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel G hG, ContinuousLinearMap.one_apply]
  change Ring.inverse M (U f) = _
  rw [← hid, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel M hM, ContinuousLinearMap.one_apply]

#print axioms edgeGramInverse_strong
#print axioms edgeChartUnitary_GramInverse
end
end GinibreWall
