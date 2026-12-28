import LuRowlettActualVectorLocalL2
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace LuRowlettLogPotential
noncomputable section

abbrev AnnularVectorH1 := PiLp 2 (fun _:Fin 3=>AnnularH1Pair)

def annularVectorH1 (Y:Fin 3→AnnularScalarL2) (V:Fin 3→AnnularGradientL2) : AnnularVectorH1:=
  WithLp.toLp 2 (fun i=>annularH1Pair (Y i) (V i))

theorem annularVectorH1Bound (Y:Fin 3→AnnularScalarL2) (V:Fin 3→AnnularGradientL2)
    (M:ℝ) (hM:∀ i,‖Y i‖+‖V i‖≤M):‖annularVectorH1 Y V‖≤3*M := by
  have hM0:0≤M:=(add_nonneg (norm_nonneg (Y 0)) (norm_nonneg (V 0))).trans (hM 0)
  have hs:‖annularVectorH1 Y V‖^2≤3*M^2:=by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [annularVectorH1,PiLp.toLp_apply]
    calc
      _≤∑ i:Fin 3,M^2:=Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) ((annularH1PairNormBound _ _).trans (hM i)) _)
      _=_:=by simp
  nlinarith [sq_nonneg M,norm_nonneg (annularVectorH1 Y V)]

theorem annularVectorH1SingleInner (P:AnnularVectorH1) (i:Fin 3) (T:AnnularH1Pair):
    ⟪P,(WithLp.toLp 2 (Pi.single i T):AnnularVectorH1)⟫_ℝ=⟪P i,T⟫_ℝ := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply,PiLp.toLp_apply]
  · intro j _ hj; simp [Pi.single_apply,PiLp.toLp_apply,hj]
  · simp

/-- Common subsequence for the three actual coordinate weak harmonic pairs,
rather than three unrelated scalar subsequences. -/
theorem actualThreeCoordinateWeakHarmonicSubsequence (Y:ℕ→Fin 3→AnnularScalarL2) (V:ℕ→Fin 3→AnnularGradientL2)
    (M:ℝ) (hM:∀ n i,‖Y n i‖+‖V n i‖≤M)
    (hweak:∀ n i (T:AnnularSmoothTest),⟪Y n i,T.grad.1⟫_ℝ= -⟪(V n i).1,T.value⟫_ℝ ∧
      ⟪Y n i,T.grad.2⟫_ℝ= -⟪(V n i).2,T.value⟫_ℝ)
    (horth:∀ n i (T:AnnularSmoothTest),⟪V n i,T.grad⟫_ℝ=0) :
    ∃ (φ:ℕ→ℕ) (Y₀:Fin 3→AnnularScalarL2) (V₀:Fin 3→AnnularGradientL2),
      StrictMono φ ∧
      (∀ i (T:AnnularScalarL2),Tendsto (fun n=>⟪Y (φ n) i,T⟫_ℝ) atTop (𝓝 ⟪Y₀ i,T⟫_ℝ)) ∧
      (∀ i (T:AnnularGradientL2),Tendsto (fun n=>⟪V (φ n) i,T⟫_ℝ) atTop (𝓝 ⟪V₀ i,T⟫_ℝ)) ∧
      (∀ i (T:AnnularSmoothTest),⟪Y₀ i,T.grad.1⟫_ℝ= -⟪(V₀ i).1,T.value⟫_ℝ ∧
        ⟪Y₀ i,T.grad.2⟫_ℝ= -⟪(V₀ i).2,T.value⟫_ℝ) ∧
      (∀ i (T:AnnularSmoothTest),⟪V₀ i,T.grad⟫_ℝ=0) := by
  obtain ⟨φ,P,hφ,hP⟩:=realHilbertWeakSubsequence (fun n=>annularVectorH1 (Y n) (V n)) (3*M)
    (fun n=>annularVectorH1Bound _ _ M (hM n))
  let Y₀:=fun i=>(P i).1
  let V₀:=fun i=>(P i).2
  have hPair:∀ i (T:AnnularH1Pair),Tendsto (fun n=>⟪annularH1Pair (Y (φ n) i) (V (φ n) i),T⟫_ℝ) atTop (𝓝 ⟪P i,T⟫_ℝ):=by
    intro i T
    have ht:=hP (WithLp.toLp 2 (Pi.single i T))
    simp_rw [annularVectorH1SingleInner] at ht
    exact ht
  have hY:∀ i (T:AnnularScalarL2),Tendsto (fun n=>⟪Y (φ n) i,T⟫_ℝ) atTop (𝓝 ⟪Y₀ i,T⟫_ℝ):=by
    intro i T
    simpa [annularH1Pair,WithLp.prod_inner_apply,Y₀] using hPair i (annularH1Pair T 0)
  have hV:∀ i (T:AnnularGradientL2),Tendsto (fun n=>⟪V (φ n) i,T⟫_ℝ) atTop (𝓝 ⟪V₀ i,T⟫_ℝ):=by
    intro i T
    simpa [annularH1Pair,WithLp.prod_inner_apply,V₀] using hPair i (annularH1Pair 0 T)
  have hVx:∀ i (T:AnnularScalarL2),Tendsto (fun n=>⟪(V (φ n) i).1,T⟫_ℝ) atTop (𝓝 ⟪(V₀ i).1,T⟫_ℝ):=by
    intro i T;simpa [WithLp.prod_inner_apply] using hV i (WithLp.toLp 2 (T,(0:AnnularScalarL2)))
  have hVy:∀ i (T:AnnularScalarL2),Tendsto (fun n=>⟪(V (φ n) i).2,T⟫_ℝ) atTop (𝓝 ⟪(V₀ i).2,T⟫_ℝ):=by
    intro i T;simpa [WithLp.prod_inner_apply] using hV i (WithLp.toLp 2 ((0:AnnularScalarL2),T))
  refine ⟨φ,Y₀,V₀,hφ,hY,hV,?_,?_⟩
  · intro i T
    constructor
    · apply tendsto_nhds_unique (hY i T.grad.1)
      exact (hVx i T.value).neg.congr' (Eventually.of_forall fun n=>(hweak (φ n) i T).1.symm)
    · apply tendsto_nhds_unique (hY i T.grad.2)
      exact (hVy i T.value).neg.congr' (Eventually.of_forall fun n=>(hweak (φ n) i T).2.symm)
  · intro i T
    apply tendsto_nhds_unique (hV i T.grad)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(horth (φ n) i T).symm)

#print axioms actualThreeCoordinateWeakHarmonicSubsequence
end
end LuRowlettLogPotential
