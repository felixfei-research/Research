import SteklovGenericInfinite
noncomputable section
open Set Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
structure SteklovPhysicalSpectralData (J : E→L[ℝ] F) where
  μ : ℕ→ℝ
  v : ℕ→E
  positive : ∀ n,0<μ n
  upper : ∀ n,μ n≤1
  ordered : Antitone μ
  vanishes : Tendsto μ atTop (𝓝 0)
  orthonormal : Orthonormal ℝ v
  weak : ∀ n u,⟪J (v n),J u⟫_ℝ=μ n*⟪v n,u⟫_ℝ
  complement : ∀ n u,(∀ i : Fin n,⟪J (v i),J u⟫_ℝ=0)→‖J u‖^2≤μ n*‖u‖^2
  complete : ∀ u,(∀ n,⟪J (v n),J u⟫_ℝ=0)→J u=0

def steklovGenericPhysicalSpectrum (J : E→L[ℝ] F) (hC : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ (steklovGenericHarmonic J)) (hN : ∀ u,‖J u‖≤‖u‖) :
    SteklovPhysicalSpectralData J := by
  let T:=steklovGenericTrace J
  let hi:=steklov_generic_trace_injective J
  let hc:=steklov_generic_trace_compact J hC
  let μ:=steklovEigenMu T hi hc hInf
  let v:=steklovEigenVector T hi hc hInf
  have hO:=steklov_eigenVector_orthonormal T hi hc hInf
  have hV:=steklov_eigenVector_eigen T hi hc hInf
  have hPos:=steklov_eigenMu_pos T hi hc hInf
  have hA:=steklov_eigenMu_antitone T hi hc hInf
  have hZ:=steklov_eigenMu_tendsto_zero T hi hc hInf
  have hWeak (n : ℕ) (u : E) : ⟪J (v n).val,J u⟫_ℝ=μ n*⟪(v n).val,u⟫_ℝ :=
    steklov_generic_eigen_weak J (v n) (μ n) (hV n) u
  have hComp (n : ℕ) (u : E) (h : ∀ i : Fin n,⟪J (v i).val,J u⟫_ℝ=0) : ‖J u‖^2≤μ n*‖u‖^2 := by
    let P:=steklovCoherentPrefix T hi hc hInf (n+1)
    have H:=steklov_generic_prefix_complement J P u (fun i=>by
      change ⟪J (P.v i.castSucc).val,J u⟫_ℝ=0
      unfold P
      rw [steklov_coherent_vector_eq]
      exact h i)
    rw [←steklov_eigenMu_eq_prefix T hi hc hInf n P] at H
    exact H
  refine ⟨μ,fun n=>(v n).val,hPos,steklov_eigenMu_le_one T hi hc hInf (fun u=>hN u.val),hA,hZ,?_,hWeak,hComp,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp hO i j
  · intro u h
    by_contra hne
    have hu : u≠0 := by intro hz;rw [hz,map_zero] at hne;exact hne rfl
    have hJ : 0<‖J u‖^2:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    have hη : 0<‖J u‖^2/‖u‖^2:=div_pos hJ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hZ _ hη
    have H:=hN N le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_pos (hPos N)] at H
    exact (not_lt_of_ge (hComp N u (fun i=>h i))) ((lt_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu))).mp H)
#print axioms steklovGenericPhysicalSpectrum
end SharpSteklov
