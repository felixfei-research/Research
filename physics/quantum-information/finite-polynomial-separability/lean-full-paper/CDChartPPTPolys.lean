import AnyPureProductTarget24
import CDStrictSpectralTests
import CDBipLarger

namespace ChenDokovic
open scoped Matrix Matrix.Norms.Elementwise BigOperators ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

def chartPTLinear (S : Finset P) : QMat24 X →ₗ[ℝ] QMat24 X where
  toFun := multiPartialTranspose24 S
  map_add' := multiPT_add24 S
  map_smul' r M := by
    change multiPartialTranspose24 S ((r:ℂ) • M) = (r:ℂ) • multiPartialTranspose24 S M
    exact multiPT_smul24 S _ _

theorem chartPT_herm (S : Finset P) {M : QMat24 X} (hM : M.IsHermitian) :
    (multiPartialTranspose24 S M).IsHermitian := by
  ext i j
  exact congrArg (fun A : QMat24 X=>multiPartialTranspose24 S A i j) hM

def chartPTCoordPoly (Q₀ : QMat24 X) (S : Finset P) (i : CDBipartite.MatrixCoord (FullIdx24 X)) :
    MvPolynomial (DensityChartIdx24 X) ℝ :=
  affineCoordinatePolynomial24 ((CDBipartite.matrixCoordLm i).comp
    ((chartPTLinear S).comp rawChartInclusion24))
    (CDBipartite.coords (multiPartialTranspose24 S Q₀) i)

theorem eval_chartPTCoordPoly (Q₀ : QMat24 X) (S : Finset P)
    (i : CDBipartite.MatrixCoord (FullIdx24 X)) (x : DensityChartIdx24 X→ℝ) :
    MvPolynomial.eval x (chartPTCoordPoly Q₀ S i) =
      CDBipartite.coords (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)) i := by
  rw [chartPTCoordPoly,eval_affineCoordinatePolynomial24]
  change (CDBipartite.matrixCoordLm i) (multiPartialTranspose24 S (rawChartInclusion24 x)) +
    (CDBipartite.matrixCoordLm i) (multiPartialTranspose24 S Q₀) = _
  rw [←map_add,←multiPT_add24]
  rfl

def chartPTTest (Q₀ : QMat24 X) (S : Finset P) (j : ℕ) :
    MvPolynomial (DensityChartIdx24 X) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (chartPTCoordPoly Q₀ S) (CDBipartite.psdTest j)

theorem eval_chartPTTest (Q₀ : QMat24 X) (S : Finset P) (j : ℕ) (x : DensityChartIdx24 X→ℝ) :
    MvPolynomial.eval x (chartPTTest Q₀ S j) =
      MvPolynomial.eval (CDBipartite.coords (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)))
        (CDBipartite.psdTest j) := by
  unfold chartPTTest
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r; simp
  · funext i; exact eval_chartPTCoordPoly Q₀ S i x

theorem chartPTTest_nonneg (Q₀ : QMat24 X) (S : Finset P) (j : ℕ)
    (hj : j<Fintype.card (FullIdx24 X)) (x : DensityChartIdx24 X→ℝ)
    (hx : x∈chartSeparableOpen24 Q₀) : 0≤MvPolynomial.eval x (chartPTTest Q₀ S j) := by
  rw [eval_chartPTTest,CDBipartite.eval_psdTest]
  have h := multiSeparable_pt_psdOpen24 S hx.2
  exact (CDBipartite.hermitian_psd_charpoly_criterion _ h.1).mp h _ hj

theorem chartPTTest_nonzero (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (S : Finset P) (j : ℕ) (hj : j<Fintype.card (FullIdx24 X)) :
    ∃ x, MvPolynomial.eval x (chartPTTest Q₀ S j)≠0 := by
  have hI : normalizedIdentityOpen24 (X:=X) ∈ Set.range (densityChartPoint24 Q₀) := by
    rw [densityChartPoint_image24 hH ht]
    exact ⟨normalizedIdentityOpen_herm24,normalizedIdentityOpen_trace24⟩
  obtain ⟨x,hx⟩ := hI
  refine ⟨x,ne_of_gt ?_⟩
  rw [eval_chartPTTest,hx]
  let a : ℝ := (realTrace24 (1:QMat24 X))⁻¹
  change 0 < MvPolynomial.eval (CDBipartite.coords (multiPartialTranspose24 S ((a:ℂ) • (1:QMat24 X)))) (CDBipartite.psdTest j)
  rw [multiPT_smul24,multiPT_oneOpen24]
  exact CDBipartite.identity_psdTest_positive _ (inv_pos.mpr realTrace_one_posOpen24) _ hj

theorem chartPTTest_strict (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (x : DensityChartIdx24 X→ℝ)
    (h : ∀ S j, j<Fintype.card (FullIdx24 X) → 0<MvPolynomial.eval x (chartPTTest Q₀ S j)) :
    ∀ S, (multiPartialTranspose24 S (densityChartPoint24 Q₀ x)).PosDef := by
  intro S
  apply CDBipartite.strict_psdTest _ (chartPT_herm S (densityChart_hermitianTraceOpen24 Q₀ hH ht x).1)
  intro j hj
  rw [←eval_chartPTTest]
  exact h S j hj

#print axioms chartPTTest_nonneg
#print axioms chartPTTest_nonzero
#print axioms chartPTTest_strict
end
end ChenDokovic
