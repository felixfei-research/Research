import LuRowlettActualHilbertWeakSubsequence
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

abbrev AnnularH1Pair := WithLp 2 (AnnularScalarL2×AnnularGradientL2)

def annularH1Pair (Y:AnnularScalarL2) (V:AnnularGradientL2):AnnularH1Pair:=WithLp.toLp 2 (Y,V)

theorem annularH1PairNormBound (Y:AnnularScalarL2) (V:AnnularGradientL2) :
    ‖annularH1Pair Y V‖≤‖Y‖+‖V‖ := by
  rw [show annularH1Pair Y V=(WithLp.toLp 2 (Y,(0:AnnularGradientL2)))+
    (WithLp.toLp 2 ((0:AnnularScalarL2),V)) by rw [←WithLp.toLp_add];simp [annularH1Pair,Prod.add_def]]
  exact (norm_add_le _ _).trans_eq (by simp)

theorem actualWeakHarmonicSubsequence (Y:ℕ→AnnularScalarL2) (V:ℕ→AnnularGradientL2)
    (M:ℝ) (hM:∀ n,‖Y n‖+‖V n‖≤M)
    (hweak:∀ n (T:AnnularSmoothTest),⟪Y n,T.grad.1⟫_ℝ= -⟪(V n).1,T.value⟫_ℝ ∧
      ⟪Y n,T.grad.2⟫_ℝ= -⟪(V n).2,T.value⟫_ℝ)
    (horth:∀ n (T:AnnularSmoothTest),⟪V n,T.grad⟫_ℝ=0) :
    ∃ (φ:ℕ→ℕ) (Y₀:AnnularScalarL2) (V₀:AnnularGradientL2),
      StrictMono φ ∧
      (∀ T:AnnularScalarL2,Tendsto (fun n=>⟪Y (φ n),T⟫_ℝ) atTop (𝓝 ⟪Y₀,T⟫_ℝ)) ∧
      (∀ T:AnnularGradientL2,Tendsto (fun n=>⟪V (φ n),T⟫_ℝ) atTop (𝓝 ⟪V₀,T⟫_ℝ)) ∧
      (∀ T:AnnularSmoothTest,⟪Y₀,T.grad.1⟫_ℝ= -⟪V₀.1,T.value⟫_ℝ ∧
        ⟪Y₀,T.grad.2⟫_ℝ= -⟪V₀.2,T.value⟫_ℝ) ∧
      (∀ T:AnnularSmoothTest,⟪V₀,T.grad⟫_ℝ=0) := by
  obtain ⟨φ,P,hφ,hP⟩:=realHilbertWeakSubsequence (fun n=>annularH1Pair (Y n) (V n)) M
    (fun n=>(annularH1PairNormBound _ _).trans (hM n))
  let Y₀:=P.1
  let V₀:=P.2
  have hY:∀ T:AnnularScalarL2,Tendsto (fun n=>⟪Y (φ n),T⟫_ℝ) atTop (𝓝 ⟪Y₀,T⟫_ℝ):=by
    intro T
    simpa [annularH1Pair,WithLp.prod_inner_apply,Y₀] using hP (annularH1Pair T 0)
  have hV:∀ T:AnnularGradientL2,Tendsto (fun n=>⟪V (φ n),T⟫_ℝ) atTop (𝓝 ⟪V₀,T⟫_ℝ):=by
    intro T
    simpa [annularH1Pair,WithLp.prod_inner_apply,V₀] using hP (annularH1Pair 0 T)
  have hVx:∀ T:AnnularScalarL2,Tendsto (fun n=>⟪(V (φ n)).1,T⟫_ℝ) atTop (𝓝 ⟪V₀.1,T⟫_ℝ):=by
    intro T;simpa [WithLp.prod_inner_apply] using hV (WithLp.toLp 2 (T,(0:AnnularScalarL2)))
  have hVy:∀ T:AnnularScalarL2,Tendsto (fun n=>⟪(V (φ n)).2,T⟫_ℝ) atTop (𝓝 ⟪V₀.2,T⟫_ℝ):=by
    intro T;simpa [WithLp.prod_inner_apply] using hV (WithLp.toLp 2 ((0:AnnularScalarL2),T))
  refine ⟨φ,Y₀,V₀,hφ,hY,hV,?_,?_⟩
  · intro T
    constructor
    · apply tendsto_nhds_unique (hY T.grad.1)
      exact (hVx T.value).neg.congr' (Eventually.of_forall fun n=>(hweak (φ n) T).1.symm)
    · apply tendsto_nhds_unique (hY T.grad.2)
      exact (hVy T.value).neg.congr' (Eventually.of_forall fun n=>(hweak (φ n) T).2.symm)
  · intro T
    apply tendsto_nhds_unique (hV T.grad)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(horth (φ n) T).symm)

#print axioms actualWeakHarmonicSubsequence
end
end LuRowlettLogPotential
