import SteklovGenericHarmonic
import EndoFiniteSpectralCut
noncomputable section
open Set Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
namespace SharpSteklov
open EndoConnected
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
theorem steklov_prefix_last_compare {J : E→L[ℝ] F} {n m : ℕ}
    (P : EndoEigenPrefix J (n+1)) (Q : EndoEigenPrefix J (m+1)) (h : m≤n) :
    P.μ (Fin.last n)≤Q.μ (Fin.last m) := by
  have HP := endo_spectral_prefix_lower P (fun i=>endo_eigen_prefix_antitone P (Fin.le_last i))
  let q : Fin m→E:=fun i=>Q.v i.castSucc
  obtain ⟨w,hw,hW,hLower⟩:=endo_ceiling_residual (by omega : m<n+1) q HP
  have HU := Q.maximal (Fin.last m) w (fun j hj=>by
    have hJ : j.val<m := hj
    exact (endo_residual_mem q w).mp hW ⟨j.val,hJ⟩)
  exact le_of_mul_le_mul_right (hLower.trans HU) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw))

def steklovEigenPrefix (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) : EndoEigenPrefix J (n+1) :=
  Classical.choice (endo_eigen_prefix_nonempty J hi hc hInf (n+1))
def steklovEigenMu (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) : ℝ :=
  (steklovEigenPrefix J hi hc hInf n).μ (Fin.last n)
theorem steklov_eigenMu_pos (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) :
    0<steklovEigenMu J hi hc hInf n :=
  (steklovEigenPrefix J hi hc hInf n).pos _
theorem steklov_eigenMu_antitone (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) :
    Antitone (steklovEigenMu J hi hc hInf) := by
  intro n m h
  exact steklov_prefix_last_compare _ _ h

theorem steklov_eigenMu_eq_prefix (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (n : ℕ) (P : EndoEigenPrefix J (n+1)) :
    steklovEigenMu J hi hc hInf n=P.μ (Fin.last n) :=
  le_antisymm (steklov_prefix_last_compare _ P le_rfl) (steklov_prefix_last_compare P _ le_rfl)

theorem steklov_eigenMu_le_one (J : E→L[ℝ] F) (hi : Function.Injective J) (hc : EndoSequentialCompactLinear J)
    (hInf : ¬FiniteDimensional ℝ E) (hNorm : ∀ u,‖J u‖≤‖u‖) (n : ℕ) :
    steklovEigenMu J hi hc hInf n≤1 := by
  let P:=steklovEigenPrefix J hi hc hInf n
  let u:=P.v (Fin.last n)
  have H:=endo_gram_eigen_mass J (P.eigen (Fin.last n))
  have hu:‖P.v (Fin.last n)‖=1:=P.orthonormal.norm_eq_one _
  rw [hu,one_pow,mul_one] at H
  have H' := pow_le_pow_left₀ (norm_nonneg _) (hNorm u) 2
  change ‖J (P.v (Fin.last n))‖^2≤‖P.v (Fin.last n)‖^2 at H'
  rw [hu,one_pow,H] at H'
  exact H'

#print axioms steklov_prefix_last_compare
#print axioms steklov_eigenMu_antitone
#print axioms steklov_eigenMu_eq_prefix
#print axioms steklov_eigenMu_le_one
end SharpSteklov
