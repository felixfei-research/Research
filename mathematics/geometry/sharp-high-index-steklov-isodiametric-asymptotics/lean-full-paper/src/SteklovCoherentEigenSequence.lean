import SteklovCoherentEigenPrefix
noncomputable section
open Set Filter Metric ContinuousLinearMap
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 2000000
def steklovEigenVector (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) : E :=
  (steklovCoherentPrefix J hi hc hInf (n+1)).v (Fin.last n)
theorem steklov_coherent_vector_eq (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) (i : Fin n) :
    (steklovCoherentPrefix J hi hc hInf n).v i=steklovEigenVector J hi hc hInf i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast i =>
      rw [(steklov_coherent_prefix_step J hi hc hInf n).1 i]
      exact ih i
theorem steklov_eigenVector_orthonormal (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) :
    Orthonormal ℝ (steklovEigenVector J hi hc hInf) := by
  rw [orthonormal_iff_ite]
  intro i j
  let n:=max i j+1
  let a : Fin n:=⟨i,by dsimp [n];omega⟩
  let b : Fin n:=⟨j,by dsimp [n];omega⟩
  have H:=orthonormal_iff_ite.mp (steklovCoherentPrefix J hi hc hInf n).orthonormal a b
  rw [steklov_coherent_vector_eq,steklov_coherent_vector_eq] at H
  simpa [a,b,Fin.mk.injEq] using H
theorem steklov_eigenVector_eigen (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) :
    endoGram J (steklovEigenVector J hi hc hInf n)=steklovEigenMu J hi hc hInf n • steklovEigenVector J hi hc hInf n := by
  unfold steklovEigenVector
  rw [steklov_eigenMu_eq_prefix J hi hc hInf n (steklovCoherentPrefix J hi hc hInf (n+1))]
  exact (steklovCoherentPrefix J hi hc hInf (n+1)).eigen _
theorem steklov_eigenMu_tendsto_zero (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) :
    Tendsto (steklovEigenMu J hi hc hInf) atTop (𝓝 0) := by
  let v:=steklovEigenVector J hi hc hInf
  let μ:=steklovEigenMu J hi hc hInf
  have hO:=steklov_eigenVector_orthonormal J hi hc hInf
  have hE:=steklov_eigenVector_eigen J hi hc hInf
  have hμ n:=steklov_eigenMu_pos J hi hc hInf n
  have hA:=steklov_eigenMu_antitone J hi hc hInf
  apply tendsto_order.2
  refine ⟨fun a ha=>Eventually.of_forall (fun n=>ha.trans (hμ n)),fun a ha=>?_⟩
  have Hgoal : ∃ n,μ n<a := by
    by_contra! hAll
    obtain ⟨y,φ,hφ,hY⟩:=hc v ⟨1,fun n=>(hO.norm_eq_one n).le⟩
    have hY0 : Tendsto (fun n=>J (v (φ n))) atTop (𝓝 y):=hY
    have hY1 := hY0.comp (tendsto_add_atTop_nat 1)
    have hDiff := hY0.sub hY1
    simp only [sub_self,Function.comp_apply] at hDiff
    have hN := hDiff.norm
    simp only [norm_zero] at hN
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hN (Real.sqrt a) (Real.sqrt_pos.2 ha)
    have hD:=hN N le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] at hD
    have hDist:=norm_sub_sq_real (J (v (φ N))) (J (v (φ (N+1))))
    have hm (n : ℕ) : ‖J (v n)‖^2=μ n := by
      have H:=endo_gram_eigen_mass J (hE n)
      rw [hO.norm_eq_one,one_pow,mul_one] at H
      exact H
    have hOrth : ⟪J (v (φ N)),J (v (φ (N+1)))⟫_ℝ=0 := by
      rw [←endo_gram_inner,hE,real_inner_smul_right,hO.inner_eq_zero (ne_of_lt (hφ (by omega))),mul_zero]
    rw [hm,hm,hOrth,mul_zero,sub_zero] at hDist
    have hSq:=pow_lt_pow_left₀ hD (norm_nonneg _) (by decide : (2:ℕ)≠0)
    rw [Real.sq_sqrt ha.le] at hSq
    nlinarith [hAll (φ N),hAll (φ (N+1))]
  obtain ⟨N,hN⟩:=Hgoal
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hA hn).trans_lt hN
#print axioms steklov_eigenVector_orthonormal
#print axioms steklov_eigenVector_eigen
#print axioms steklov_eigenMu_tendsto_zero
end SharpSteklov
