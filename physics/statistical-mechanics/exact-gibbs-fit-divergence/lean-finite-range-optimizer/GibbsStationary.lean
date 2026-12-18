import GibbsBinaryFit
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open scoped BigOperators
open Filter Set MeasureTheory
namespace GibbsFit.Binary
abbrev Configuration := ℤ → Bool
def shift (x : Configuration) : Configuration := fun j => x (j+1)
def cut (m : ℕ) (x : Configuration) : Fin m → Bool := fun i => x (i.val : ℤ)
theorem cut_measurable (m : ℕ) : Measurable (cut m) :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply (i.val : ℤ))
noncomputable def cylinderMass {k : ℕ} (ν : Measure Configuration) (b : Block k) : ℝ :=
  ν.real (cut (k+1) ⁻¹' {b})
theorem cylinderMass_is_flow {k : ℕ} (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving shift ν ν) :
    GibbsFit.Flow (@src k) (@dst k) (cylinderMass ν) := by
  classical
  let F := cut (k+1)
  have hm (e : Block k) : MeasurableSet (F ⁻¹' {e}) :=
    (cut_measurable (k+1)) (measurableSet_singleton e)
  refine ⟨(fun e => measureReal_nonneg),?_,?_⟩
  · have h := sum_measureReal_preimage_singleton (μ:=ν) Finset.univ
        (f:=F) (fun b _ => hm b)
    simpa [cylinderMass,F] using h
  · intro v
    have he (z : Block k → Fin k → Bool) :
        outflow z (cylinderMass ν) v = ν.real (F ⁻¹' (z ⁻¹' {v})) := by
      let fs := Finset.univ.filter (fun e : Block k => z e = v)
      have hfs : (↑fs : Set (Block k)) = z ⁻¹' {v} := by
        ext e
        simp [fs]
      have hh := sum_measureReal_preimage_singleton (μ:=ν) fs
          (f:=F) (fun b _ => hm b)
      rw [hfs] at hh
      simpa [outflow,fs,Finset.sum_filter,cylinderMass,F] using hh
    rw [he,he]
    have hs : F ⁻¹' ((@src k) ⁻¹' {v}) = cut k ⁻¹' {v} := rfl
    have ht : F ⁻¹' ((@dst k) ⁻¹' {v}) = shift ⁻¹' (cut k ⁻¹' {v}) := by
      ext x
      change dst (F x) = v ↔ cut k (shift x) = v
      have h : dst (F x) = cut k (shift x) := by
        funext i
        simp [F,cut,shift,dst]
      rw [h]
    rw [hs,ht,hν.measureReal_preimage ((cut_measurable k) (measurableSet_singleton v)).nullMeasurableSet]
theorem exact_fit_full_support_stationary_binary_process {k : ℕ}
    (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving shift ν ν) (hpos : ∀ e : Block k, 0 < cylinderMass ν e)
    (W : Submodule ℝ (Block k → ℝ)) :
    ∃ f : W,
      (∀ g : W, exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) f.val ≤
        exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) g.val) ∧
      ∀ g : W, Tendsto (fun n : ℕ => wordBernoulliLogPartition g.val n /
        ((n+k+1:ℕ):ℝ) + mean (cylinderMass ν) g.val) atTop
        (nhds (exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) g.val)) :=
  exact_binary_fit_of_actual_bernoulli_pressure _ (cylinderMass_is_flow ν hν) hpos W
theorem mean_eq_stationary_expectation {k : ℕ} (ν : Measure Configuration)
    [IsProbabilityMeasure ν] (f : Block k → ℝ) :
    mean (cylinderMass ν) f = ∫ x, f (cut (k+1) x) ∂ν := by
  let F := cut (k+1)
  have hm : Measurable F := cut_measurable (k+1)
  have hi : Integrable f (Measure.map F ν) := Integrable.of_finite
  rw [← integral_map hm.aemeasurable hi.aestronglyMeasurable, integral_fintype f hi]
  unfold mean
  congr 1
  funext e
  simp [smul_eq_mul,cylinderMass,Measure.real,Measure.map_apply hm (measurableSet_singleton e),F]

theorem exact_fit_of_stationary_binary_expectation {k : ℕ}
    (ν : Measure Configuration) [IsProbabilityMeasure ν]
    (hν : MeasurePreserving shift ν ν) (hpos : ∀ e : Block k, 0 < cylinderMass ν e)
    (W : Submodule ℝ (Block k → ℝ)) :
    ∃ f : W,
      (∀ g : W, exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) f.val ≤
        exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) g.val) ∧
      ∀ g : W, Tendsto (fun n : ℕ => wordBernoulliLogPartition g.val n /
        ((n+k+1:ℕ):ℝ) + ∫ x, g.val (cut (k+1) x) ∂ν) atTop
        (nhds (exactBinaryObjective (cylinderMass ν) (cylinderMass_is_flow ν hν) g.val)) := by
  obtain ⟨f,hf,hl⟩ := exact_fit_full_support_stationary_binary_process ν hν hpos W
  refine ⟨f,hf,fun g => ?_⟩
  rw [← mean_eq_stationary_expectation ν g.val]
  exact hl g

theorem literal_bernoulli_log_sum {k : ℕ} (f : Block k → ℝ) (n : ℕ) :
    wordBernoulliLogPartition f n =
      Real.log (((2:ℝ) ^ (n+k+1))⁻¹ *
        ∑ u : Fin (n+k+1) → Bool,
          Real.exp (-(∑ i : Fin (n+1), f (fun j => u ⟨i.val+j.val, by omega⟩)))) := by
  classical
  let z := ∑ u : Fin (n+k+1) → Bool,
    Real.exp (-(∑ i : Fin (n+1), f (fun j => u ⟨i.val+j.val, by omega⟩)))
  have hz : 0 < z := by
    let u : Fin (n+k+1) → Bool := fun _ => false
    exact (Real.exp_pos _).trans_le (Finset.single_le_sum
      (f := fun u : Fin (n+k+1) → Bool =>
        Real.exp (-(∑ i : Fin (n+1), f (fun j => u ⟨i.val+j.val, by omega⟩))))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ u))
  change Real.log (((2:ℝ) ^ (n+k+1))⁻¹) + Real.log z = _
  rw [Real.log_mul (by positivity : (((2:ℝ) ^ (n+k+1))⁻¹) ≠ 0) hz.ne']
#print axioms literal_bernoulli_log_sum
#print axioms exact_fit_full_support_stationary_binary_process
#print axioms exact_fit_of_stationary_binary_expectation
end GibbsFit.Binary
