import MakPhysicalDelView
open MeasureTheory Filter Finset
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E] [Countable V] [Countable E]

theorem actual_cut_errors_bound (X : CutEnv (Ω:=Ω) (V:=V) (E:=E))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R D : ℕ) (hD : 0<D) {ε : ℝ} (hε : 0<ε)
    (L A : ℝ) (hL : 0≤L) (hA : 0≤A)
    (hl : (∫⁻ ω,X.longCost R ω ∂μ)≤ENNReal.ofReal L)
    (hi : Integrable (fun ω => (X.degree R ω:ℝ)^2) μ)
    (hd : (∫ ω,(X.degree R ω:ℝ)^2 ∂μ)≤A)
    (hM : (∫⁻ ω,∑' j,X.degreeMass R D ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,X.degreeMass R D ω i (X.o ω) ∂μ)
    (hE : (∫⁻ ω,∑' j,actualDeletedEdgeMass X.N (X.keep R D) ε ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,actualDeletedEdgeMass X.N (X.keep R D) ε ω i (X.o ω) ∂μ) :
    (∫⁻ ω,degreeBad (fun ω i => (X.inc R ω i).card) D ω (X.o ω) ∂μ) ≤
      ENNReal.ofReal (A/D) ∧
    (∫⁻ ω,2*actualIncidentRetainedLoss (X.N ω) (X.keep R D ω) ε (X.o ω) ∂μ) ≤
      ENNReal.ofReal ((4/ε)*(L+2*(A/D))) := by
  classical
  constructor
  · refine (lintegral_mono (g := fun ω => if D<X.degree R ω then (X.degree R ω:ℝ≥0∞) else 0)
      (fun ω => ?_)).trans (high_degree_nonnegative_mean μ (X.degree R) (X.measurable_degree R) D hD A hd hi)
    by_cases h : D<X.degree R ω
    · simp only [degreeBad,CutEnv.degree] at ⊢ h
      rw [if_pos h,if_pos h]
      exact Nat.one_le_cast.mpr (by omega)
    · simp only [degreeBad,CutEnv.degree] at ⊢ h
      rw [if_neg h,if_neg h]
  · rw [lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞)≠∞)]
    have h := actual_expected_edge_deletion_no_loops μ X.o X.N (X.keep R D) hε hE
    have h' := X.physical_budget μ R D hD (2/ε) (by positivity) L A hL hA hl hi hd hM
    have he (x : ℝ) : 2*x/ε = (2/ε)*x := by ring
    simp_rw [he] at h
    refine (mul_le_mul_left' (h.trans h') _).trans_eq ?_
    rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    ring
end MakWindow
