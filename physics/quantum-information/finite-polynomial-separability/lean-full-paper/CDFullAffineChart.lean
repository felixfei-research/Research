import CDOpenSignPattern
import CDChartPPTPolys

namespace ChenDokovic
open scoped Matrix Matrix.Norms.Elementwise BigOperators Topology ComplexOrder
noncomputable section
variable {P : Type*} [Fintype P] [DecidableEq P] {X : P→Type*}
variable [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

abbrev ActualHermitianTraceOne (X : P→Type*) [∀ i,Fintype (X i)] :=
  {M : QMat24 X // M.IsHermitian ∧ realTrace24 M=1}

def actualFullAffineChart (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1) :
    ChartVec24 X ≃ₜ ActualHermitianTraceOne X where
  toFun x := ⟨densityChartPoint24 Q₀ x,densityChart_hermitianTraceOpen24 Q₀ hH ht x⟩
  invFun M := densityChartCoordinates24 Q₀ hH ht M.val
  left_inv x := densityChartPoint_leftInverse24 hH ht x
  right_inv M := Subtype.ext (densityChart_rightInverse_open24 Q₀ hH ht M.property.1 M.property.2)
  continuous_toFun := (densityChartPoint_continuous24 Q₀).subtype_mk _
  continuous_invFun := by
    letI : Module.Finite ℝ (FullIdx24 X→ℂ) := Module.Finite.pi
    letI : Module.Finite ℝ (QMat24 X) := Module.Finite.pi
    exact (densityChartCoordinates24 Q₀ hH ht).continuous_of_finiteDimensional.comp continuous_subtype_val

def restrictToFullAffine (Q₀ : QMat24 X)
    (p : MvPolynomial (CDBipartite.MatrixCoord (FullIdx24 X)) ℝ) :
    MvPolynomial (DensityChartIdx24 X) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (chartPTCoordPoly Q₀ ∅) p

theorem eval_restrictToFullAffine (Q₀ : QMat24 X)
    (p : MvPolynomial (CDBipartite.MatrixCoord (FullIdx24 X)) ℝ) (x : ChartVec24 X) :
    MvPolynomial.eval x (restrictToFullAffine Q₀ p) =
      MvPolynomial.eval (CDBipartite.coords (densityChartPoint24 Q₀ x)) p := by
  unfold restrictToFullAffine
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r; simp
  · funext i
    change MvPolynomial.eval x (chartPTCoordPoly Q₀ ∅ i) = _
    rw [eval_chartPTCoordPoly,multiPT_empty_actual]

def extendAffineCoord (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (i : DensityChartIdx24 X) : MvPolynomial (CDBipartite.MatrixCoord (FullIdx24 X)) ℝ :=
  ∑ j, MvPolynomial.C
    (densityChartCoordinates24 Q₀ hH ht (CDBipartite.basisOne j) i) * MvPolynomial.X j

theorem eval_extendAffineCoord (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (i : DensityChartIdx24 X) (M : QMat24 X) :
    MvPolynomial.eval (CDBipartite.coords M) (extendAffineCoord Q₀ hH ht i) =
      densityChartCoordinates24 Q₀ hH ht M i := by
  classical
  have hx := CDBipartite.coords_expansion M
  conv_rhs => rw [hx,map_sum]
  simp [extendAffineCoord,map_smul,mul_comm]

def extendFromFullAffine (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (p : MvPolynomial (DensityChartIdx24 X) ℝ) :
    MvPolynomial (CDBipartite.MatrixCoord (FullIdx24 X)) ℝ :=
  MvPolynomial.eval₂ MvPolynomial.C (extendAffineCoord Q₀ hH ht) p

theorem eval_extendFromFullAffine (Q₀ : QMat24 X) (hH : Q₀.IsHermitian) (ht : realTrace24 Q₀=1)
    (p : MvPolynomial (DensityChartIdx24 X) ℝ) (M : QMat24 X) :
    MvPolynomial.eval (CDBipartite.coords M) (extendFromFullAffine Q₀ hH ht p) =
      MvPolynomial.eval (densityChartCoordinates24 Q₀ hH ht M) p := by
  unfold extendFromFullAffine
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext r; simp
  · funext i; exact eval_extendAffineCoord Q₀ hH ht i M

#print axioms actualFullAffineChart
#print axioms eval_restrictToFullAffine
#print axioms eval_extendFromFullAffine
end
end ChenDokovic
