import SteklovGenericSpectralForm
noncomputable section
open Set Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 2000000
theorem steklov_prefix_extend_compatible (J:E→L[ℝ] F) (hJ:Function.Injective J) (hc:EndoSequentialCompactLinear J)
    {n:ℕ} (P:EndoEigenPrefix J n) (hS:endoResidual P.v≠⊥):
    ∃ Q : EndoEigenPrefix J (n+1), (∀ i : Fin n, Q.v i.castSucc=P.v i) ∧
      (∀ i : Fin n,Q.μ i.castSucc=P.μ i) := by
  obtain ⟨x,q,hq,hx,hxS,hGram,hMax⟩:=endo_residual_top_eigen J hJ hc P.v P.μ P.eigen hS
  have hOrth:∀ i,⟪P.v i,x⟫_ℝ=0:=(endo_residual_mem P.v x).mp hxS
  refine ⟨⟨Fin.snoc P.v x,Fin.snoc P.μ q,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [Fin.snoc_last,inner_self_eq_norm_sq_to_K,hx]
      | cast j => simp [Fin.snoc_last,Fin.snoc_castSucc,Ne.symm (Fin.castSucc_ne_last j),inner_eq_zero_symm.mp (hOrth j)]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [Fin.snoc_last,Fin.snoc_castSucc,Fin.castSucc_ne_last i,hOrth i]
      | cast j => simpa [Fin.snoc_castSucc,Fin.castSucc_inj] using (orthonormal_iff_ite.mp P.orthonormal i j)
  · intro i
    induction i using Fin.lastCases with
    | last=>simpa using hq
    | cast i=>simpa using P.pos i
  · intro i
    induction i using Fin.lastCases with
    | last=>simpa using hGram
    | cast i=>simpa using P.eigen i
  · intro i y hy
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      apply hMax
      apply (endo_residual_mem P.v y).mpr
      intro j
      simpa using hy j.castSucc (Fin.castSucc_lt_last j)
    | cast i =>
      rw [Fin.snoc_castSucc]
      apply P.maximal i y
      intro j hj
      simpa using hy j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj)
  · intro i; change @Fin.snoc n (fun _=>E) P.v x i.castSucc=P.v i; simp
  · intro i; change @Fin.snoc n (fun _=>ℝ) P.μ q i.castSucc=P.μ i; simp

def steklovCoherentPrefix (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) : (n : ℕ)→EndoEigenPrefix J n
  | 0 => Classical.choice (endo_eigen_prefix_nonempty J hi hc hInf 0)
  | n+1 => Classical.choose (steklov_prefix_extend_compatible J hi hc
      (steklovCoherentPrefix J hi hc hInf n) (endo_residual_nonzero_of_infinite _ hInf))
theorem steklov_coherent_prefix_step (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) :
    (∀ i : Fin n,(steklovCoherentPrefix J hi hc hInf (n+1)).v i.castSucc=(steklovCoherentPrefix J hi hc hInf n).v i) ∧
    (∀ i : Fin n,(steklovCoherentPrefix J hi hc hInf (n+1)).μ i.castSucc=(steklovCoherentPrefix J hi hc hInf n).μ i) := by
  exact Classical.choose_spec (steklov_prefix_extend_compatible J hi hc
      (steklovCoherentPrefix J hi hc hInf n) (endo_residual_nonzero_of_infinite _ hInf))
#print axioms steklov_prefix_extend_compatible
#print axioms steklov_coherent_prefix_step
end SharpSteklov
