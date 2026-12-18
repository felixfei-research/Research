import GWNoACFibre
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open scoped ENNReal BigOperators
open Set MeasureTheory Finset
noncomputable section
namespace GWNoAC

theorem measurable_vertex {Ω : Type*} [MeasurableSpace Ω] (k : Ω → List ℕ → ℕ)
    (hm : ∀ p, Measurable (fun ω => k ω p)) (p : List ℕ) :
    MeasurableSet {ω | existsVertex (k ω) p} := by
  induction p generalizing k with
  | nil => simp [existsVertex]
  | cons i xs ih =>
    exact (measurableSet_lt measurable_const (hm [])).inter
      (ih (fun ω ys => k ω (i::ys)) (fun p => hm (i::p)))

theorem transfer_diagonal_ac {Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : Measure ℝ) [SigmaFinite V]
    (k : Ω → List ℕ → ℕ) (hm : ∀ p, Measurable (fun ω => k ω p))
    (infinite : List ℕ → Set Ω) (mi : ∀ p, MeasurableSet (infinite p))
    (front back diag : ℝ → Ω → List ℕ → ℂ)
    (mF : ∀ E p, Measurable (fun ω => front E ω p))
    (mDiag : ∀ p, Measurable (fun y : Prod ℝ Ω => diag y.1 y.2 p))
    (ν : ℝ → Measure ℂ)
    (hEnergy : ∀ᵐ E ∂V,
      (∀ᵐ z ∂ν E,z.im=0) ∧
      (∀ p, Measure.map (fun ω => front E ω p) (P.restrict (infinite p)) = P (infinite p) • ν E) ∧
      (∀ᵐ ω ∂P, (∀ p, existsVertex (k ω) p → ω ∉ infinite p → (front E ω p).im=0) ∧
        (∀ p i, existsVertex (k ω) p → i < k ω p →
           (((E:ℂ)+parentContribution (back E ω) p)+∑ j ∈ (range (k ω p)).erase i,front E ω (p++[j])) *
             back E ω (p++[i]) = -1) ∧
        (∀ p, existsVertex (k ω) p →
           (((E:ℂ)+parentContribution (back E ω) p)+∑ j ∈ range (k ω p),front E ω (p++[j])) *
             diag E ω p = -1)))
    (projection : Ω → F →L[ℂ] F) (basisVec : Ω → List ℕ → F)
    (denseBasis : ∀ᵐ ω ∂P, Dense (↑(Submodule.span ℂ {v | ∃ p, existsVertex (k ω) p ∧ basisVec ω p=v}) : Set F))
    (density : ℝ → Ω → List ℕ → ℝ≥0∞)
    (spectralMass : ∀ᵐ ω ∂P, ∀ p, existsVertex (k ω) p →
      ‖projection ω (basisVec ω p)‖^2 = (∫⁻ E, density E ω p ∂V).toReal)
    (spectralDensity : ∀ᵐ ω ∂P, ∀ p, existsVertex (k ω) p →
      ∀ᵐ E ∂V, density E ω p = ENNReal.ofReal ((diag E ω p).im/Real.pi)) :
    ∀ᵐ ω ∂P, projection ω = 0 := by
  have hi : ∀ᵐ E ∂V, ∀ᵐ ω ∂P, ∀ p, existsVertex (k ω) p → (diag E ω p).im=0 := by
    filter_upwards [hEnergy] with E hE
    obtain ⟨hReal,hLaw,hTree⟩ := hE
    have hF : ∀ p, ∀ᵐ ω ∂P, ω∈infinite p → (front E ω p).im=0 :=
      fun p => forward_real_of_annealed_law P (infinite p) (mi p) _ (mF E p) _ hReal (hLaw p)
    filter_upwards [ae_all_iff.mpr hF,hTree] with ω hf htree
    apply full_diagonal_real (k ω) E (front E ω) (back E ω) (diag E ω) _ htree.2.1 htree.2.2
    intro p hp
    by_cases hs : ω∈infinite p
    · exact hf p hs
    · exact htree.1 p hp hs
  have hi' : ∀ p, ∀ᵐ ω ∂P, ∀ᵐ E ∂V, existsVertex (k ω) p → (diag E ω p).im=0 := by
    intro p
    have hm' : MeasurableSet {y : Prod ℝ Ω | existsVertex (k y.2) p → (diag y.1 y.2 p).im=0} := by
      have hSet : {y : Prod ℝ Ω | existsVertex (k y.2) p → (diag y.1 y.2 p).im=0} =
          ((Prod.snd ⁻¹' {ω | existsVertex (k ω) p})ᶜ ∪ {y | (diag y.1 y.2 p).im=0}) := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]
        exact imp_iff_not_or
      rw [hSet]
      exact ((measurable_vertex k hm p).preimage measurable_snd).compl.union
        (measurableSet_eq_fun (Complex.continuous_im.measurable.comp (mDiag p)) measurable_const)
    apply (Measure.ae_ae_comm (μ:=V) (ν:=P) hm').mp
    filter_upwards [hi] with E hE
    filter_upwards [hE] with ω hω
    exact hω p
  filter_upwards [ae_all_iff.mpr hi',denseBasis,spectralMass,spectralDensity] with ω hω hd hm hs
  have he : Set.EqOn (projection ω).toLinearMap (0 : F →ₗ[ℂ] F)
      {v | ∃ p, existsVertex (k ω) p ∧ basisVec ω p=v} := by
    rintro v ⟨p,hp,rfl⟩
    have hz : (fun E => density E ω p) =ᵐ[V] (fun _ => 0) := by
      filter_upwards [hω p,hs p hp] with E hE hEq
      simp [hEq,hE hp]
    have hM := hm p hp
    rw [lintegral_congr_ae hz] at hM
    simpa using hM
  ext v
  exact ((LinearMap.eqOn_span' he).closure (projection ω).continuous continuous_zero)
    (by rw [hd.closure_eq]; exact mem_univ v)

#print axioms transfer_diagonal_ac
end GWNoAC
