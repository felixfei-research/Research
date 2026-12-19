import CaflischScalarMark
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Set Finset MeasureTheory Filter
open scoped BigOperators ENNReal
namespace CaflischScalar
variable {ι K Λ : Type*} [DecidableEq ι] [DecidableEq K] [MeasurableSpace Λ]

def acceptedWeight (S : Λ→ι→Bool) (ω : Λ) (j : ι) : ℝ := if S ω j then 1 else 0

def occupancy (S : Λ→ι→Bool) (ω : Λ) (J : Finset ι) : ℝ :=
  ∑ j∈J, acceptedWeight S ω j

def poorMesh (S : Λ→ι→Bool) (cell : K→Finset ι) (k : K) (n : ℝ) : Set Λ :=
  {ω | occupancy S ω (cell k) < n}

lemma good_mesh_mass {μ : Measure Λ} [IsProbabilityMeasure μ]
    (A : Set Λ) (K₀ : Finset K) (B : K→Set Λ) {a e : ℝ≥0∞}
    (ha : a ≤ μ A) (hBad : ∀ k∈K₀, μ (B k)≤e) :
    a - (K₀.card:ℝ≥0∞)*e ≤ μ (A \ ⋃ k ∈ K₀, B k) := by
  have hu : μ (⋃ k ∈ K₀, B k) ≤ (K₀.card:ℝ≥0∞)*e := by
    calc
      _ ≤ ∑ k∈K₀, μ (B k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k∈K₀,e := Finset.sum_le_sum hBad
      _ = _ := by simp [nsmul_eq_mul]
  have hUnion : μ A ≤ μ (A \ ⋃ k ∈ K₀, B k) + μ (⋃ k ∈ K₀, B k) :=
    (measure_mono (by
      intro x hx
      by_cases h : x∈⋃ k∈K₀, B k
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩)).trans (measure_union_le _ _)
  exact tsub_le_iff_right.mpr (ha.trans (hUnion.trans (add_le_add_left hu _)))

lemma occupied_plateau_pointwise (S : Λ→ι→Bool) (ω : Λ) (J M : Finset ι)
    (G : Λ→ι→ℝ) {a n : ℝ} (ha : 0≤a) (hM : M ⊆ J)
    (hOcc : n≤occupancy S ω M) (hG : ∀ j∈J,0≤G ω j)
    (hPlateau : ∀ j∈M, S ω j=true → a≤G ω j) :
    a*n≤∑ j∈J,acceptedWeight S ω j*G ω j := by
  have hPt j (hj : j∈M) : a*acceptedWeight S ω j≤ acceptedWeight S ω j*G ω j := by
    by_cases h : S ω j=true
    · simp [acceptedWeight,h,hPlateau j hj h]
    · simp [acceptedWeight,h]
  have hSum : (∑ j∈M, acceptedWeight S ω j*G ω j) ≤
      ∑ j∈J, acceptedWeight S ω j*G ω j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hM
    intro j hj _
    exact mul_nonneg (by unfold acceptedWeight; split <;> norm_num) (hG j hj)
  have hh : a*occupancy S ω M≤∑ j∈M,acceptedWeight S ω j*G ω j := by
    simpa only [occupancy,Finset.mul_sum] using Finset.sum_le_sum hPt
  exact (mul_le_mul_of_nonneg_left hOcc ha).trans (hh.trans hSum)

/-- On the good-count event *every* candidate coarse cube is occupied.
The choice of the ball where the physical Green function is high is allowed
to depend on all the same marks. This proves the shell contribution without
a spurious independence assumption between Green values and occupancy. -/
theorem common_environment_plateau_expectation
    {μ : Measure Λ} [IsProbabilityMeasure μ] (A : Set Λ)
    (S : Λ→ι→Bool) (J : Finset ι) (K₀ : Finset K) (cell : K→Finset ι)
    (G : Λ→ι→ℝ) {a n ρ : ℝ} (ha : 0≤a) (hn : 0≤n)
    (hGood : MeasurableSet (A \ ⋃ k∈K₀, poorMesh S cell k n))
    (hMass : ρ ≤ μ.real (A \ ⋃ k∈K₀, poorMesh S cell k n))
    (hInt : Integrable (A.indicator (fun ω=>∑ j∈J,acceptedWeight S ω j*G ω j)) μ)
    (hG : ∀ ω∈A, ∀ j∈J,0≤G ω j)
    (hPlateau : ∀ ω∈A,∃ k∈K₀, cell k ⊆ J ∧ ∀ j∈cell k, S ω j=true → a≤G ω j) :
    ρ*(a*n)≤∫ ω, A.indicator (fun ω=>∑ j∈J,acceptedWeight S ω j*G ω j) ω ∂μ := by
  let good := A \ ⋃ k∈K₀, poorMesh S cell k n
  have hPt (ω : Λ) : good.indicator (fun _=>a*n) ω≤
      A.indicator (fun ω=>∑ j∈J,acceptedWeight S ω j*G ω j) ω := by
    by_cases hw : ω∈good
    · have hωA := hw.1
      obtain ⟨k,hk,hSub,hHigh⟩ := hPlateau ω hωA
      have hk' : ω∉poorMesh S cell k n := fun h=>hw.2 (mem_iUnion₂.mpr ⟨k,hk,h⟩)
      simp only [indicator_of_mem hw,indicator_of_mem hωA]
      apply occupied_plateau_pointwise S ω J (cell k) G ha hSub _ (hG ω hωA) hHigh
      exact le_of_not_gt hk'
    · rw [indicator_of_notMem hw]
      by_cases hω : ω∈A
      · rw [indicator_of_mem hω]
        exact sum_nonneg fun j hj=>mul_nonneg (by unfold acceptedWeight; split <;> norm_num) (hG ω hω j hj)
      · rw [indicator_of_notMem hω]
  have h := integral_mono ((integrable_const (a*n)).indicator hGood) hInt hPt
  rw [integral_indicator hGood,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
  exact (mul_le_mul_of_nonneg_right hMass (mul_nonneg ha hn)).trans h

end CaflischScalar
