import LiebActualConfigurationWeakGraph

/-! Exact finite Slater determinants and differentiated columns on
the actual full-particle Euclidean configuration. Compact-C1 orbital
approximations yield the genuine physical weak graph and strong L²
limits of the determinant and every particle-coordinate derivative. -/
set_option maxHeartbeats 3200000
noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal BigOperators
namespace LiebFiniteSpinSewing

theorem actual_column_slater_memLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] {N : ℕ}
    (u : Fin N→Fin N→X→ℂ)
    (huM : ∀ j k,Measurable (u j k)) (hu : ∀ j k,MemLp (u j k) 2 μ) :
    MemLp (columnSlater u) 2 (Measure.pi (fun _=>μ)) := by
  classical
  let ν : Measure (Fin N→X) := Measure.pi (fun _=>μ)
  let F (σ : Equiv.Perm (Fin N)) (x : Fin N→X) := permSignC σ*(∏ j,u j (σ j) (x j))
  have hF (σ) : MemLp (F σ) 2 ν := by
    have hM := actual_tensor_product_measurable (fun j=>u j (σ j)) (fun j=>huM j (σ j))
    have hI := actual_tensor_product_squared_integrable μ (fun j=>u j (σ j))
      (fun j=>(memLp_two_iff_integrable_sq_norm (hu j (σ j)).aestronglyMeasurable).mp (hu j (σ j)))
    have hp : MemLp (fun x=>∏ j,u j (σ j) (x j)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr hI
    exact hp.const_mul _
  have h := memLp_finset_sum Finset.univ (fun σ _=>hF σ)
  have he : columnSlater u=(fun x=>∑ σ,F σ x) := by
    funext x
    unfold columnSlater
    rw [Matrix.det_apply']
    simp [F,permSignC]
  rw [he]
  exact h

variable {N d : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

def actualConfigurationSlaterJet (u : Fin (N+1)→E→ℂ)
    (du : Fin (d+1)→Fin (N+1)→E→ℂ) (i : I) : X→ℂ :=
  changedColumnSlater i.1 u (du i.2)

theorem actual_configuration_slater_C1_weak_graph
    (u : Fin (N+1)→E→ℂ) (du : Fin (d+1)→Fin (N+1)→E→ℂ)
    (hu : ∀ k,Continuous (u k)) (hdu : ∀ j k,Continuous (du j k))
    (hKu : ∀ k,HasCompactSupport (u k)) (hKdu : ∀ j k,HasCompactSupport (du j k))
    (hDer : ∀ j k z t,HasDerivAt (fun s=>u k (j.insertNth s z)) (du j k (j.insertNth t z)) t) :
    ActualComplexConfigurationWeakGraph (rawSlater u) (actualConfigurationSlaterJet u du) := by
  apply actual_compact_C1_complex_configuration_weak_graph
  · exact actual_column_slater_continuous (fun _ k=>u k) (fun _ k=>hu k)
  · intro i
    unfold actualConfigurationSlaterJet changedColumnSlater
    apply actual_column_slater_continuous
    intro j k
    by_cases h : j=i.1 <;> simp [h,hu,hdu]
  · exact actual_column_slater_compact_support (fun _ k=>u k) (fun _ k=>hKu k)
  · intro i
    unfold actualConfigurationSlaterJet changedColumnSlater
    apply actual_column_slater_compact_support
    intro j k
    by_cases h : j=i.1 <;> simp [h,hKu,hKdu]
  · intro i Y z t
    have h := actual_slater_any_particle_derivative i.1 u (fun s=>i.2.insertNth s z) t
      (fun k=>du i.2 k (i.2.insertNth t z)) Y (fun k=>hDer i.2 k z t)
    convert h using 1
    unfold actualConfigurationSlaterJet changedColumnSlater columnSlater
    congr 1
    ext k j
    simp only [Matrix.of_apply]
    by_cases he : j=i.1
    · subst j; simp
    · simp [he]

theorem actual_configuration_slater_memLp
    (u : Fin (N+1)→E→ℂ) (du : Fin (d+1)→Fin (N+1)→E→ℂ)
    (huM : ∀ k,Measurable (u k)) (hduM : ∀ j k,Measurable (du j k))
    (hu : ∀ k,MemLp (u k) 2) (hdu : ∀ j k,MemLp (du j k) 2) :
    MemLp (rawSlater u) 2 ∧ ∀ i,MemLp (actualConfigurationSlaterJet u du i) 2 := by
  refine ⟨actual_column_slater_memLp volume (fun _ k=>u k) (fun _ k=>huM k) (fun _ k=>hu k),?_⟩
  intro i
  unfold actualConfigurationSlaterJet changedColumnSlater
  apply actual_column_slater_memLp
  · intro j k
    by_cases h : j=i.1 <;> simp [h,huM,hduM]
  · intro j k
    by_cases h : j=i.1 <;> simp [h,hu,hdu]

theorem actual_configuration_slater_complete_weak_graph
    (U : ℕ→Fin (N+1)→E→ℂ) (DU : ℕ→Fin (d+1)→Fin (N+1)→E→ℂ)
    (u : Fin (N+1)→E→ℂ) (du : Fin (d+1)→Fin (N+1)→E→ℂ)
    (hU : ∀ l k,Continuous (U l k)) (hDU : ∀ l j k,Continuous (DU l j k))
    (hKU : ∀ l k,HasCompactSupport (U l k)) (hKDU : ∀ l j k,HasCompactSupport (DU l j k))
    (hDer : ∀ l j k z t,HasDerivAt (fun s=>U l k (j.insertNth s z)) (DU l j k (j.insertNth t z)) t)
    (huM : ∀ k,Measurable (u k)) (hduM : ∀ j k,Measurable (du j k))
    (hu : ∀ k,MemLp (u k) 2) (hdu : ∀ j k,MemLp (du j k) 2)
    (hS : ∀ k,Tendsto (fun l=>∫ x,‖U l k x-u k x‖^2) atTop (𝓝 0))
    (hSd : ∀ j k,Tendsto (fun l=>∫ x,‖DU l j k x-du j k x‖^2) atTop (𝓝 0)) :
    MemLp (rawSlater u) 2 ∧ (∀ i,MemLp (actualConfigurationSlaterJet u du i) 2) ∧
    ActualComplexConfigurationWeakGraph (rawSlater u) (actualConfigurationSlaterJet u du) ∧
    Tendsto (fun l=>∫ x,‖rawSlater (U l) x-rawSlater u x‖^2) atTop (𝓝 0) ∧
    (∀ i,Tendsto (fun l=>∫ x,‖actualConfigurationSlaterJet (U l) (DU l) i x-
      actualConfigurationSlaterJet u du i x‖^2) atTop (𝓝 0)) := by
  have hUM (l k) : MemLp (U l k) 2 := (hU l k).memLp_of_hasCompactSupport (hKU l k)
  have hDUM (l j k) : MemLp (DU l j k) 2 := (hDU l j k).memLp_of_hasCompactSupport (hKDU l j k)
  have hU' (l) := actual_configuration_slater_memLp (U l) (DU l)
    (fun k=>(hU l k).measurable) (fun j k=>(hDU l j k).measurable) (hUM l) (hDUM l)
  have hu' := actual_configuration_slater_memLp u du huM hduM hu hdu
  have hI (l k) := (memLp_two_iff_integrable_sq_norm (hUM l k).aestronglyMeasurable).mp (hUM l k)
  have hi (k) := (memLp_two_iff_integrable_sq_norm (hu k).aestronglyMeasurable).mp (hu k)
  have hDI (l j k) := (memLp_two_iff_integrable_sq_norm (hDUM l j k).aestronglyMeasurable).mp (hDUM l j k)
  have hdi (j k) := (memLp_two_iff_integrable_sq_norm (hdu j k).aestronglyMeasurable).mp (hdu j k)
  have hStrong := actual_raw_slater_strong volume U u (fun l k=>(hU l k).measurable) huM hI hi hS
  have hDStrong (i : I) := actual_changed_column_slater_strong volume i.1 U (fun l=>DU l i.2) u (du i.2)
    (fun l k=>(hU l k).measurable) huM (fun l k=>(hDU l i.2 k).measurable) (hduM i.2)
    hI hi (fun l k=>hDI l i.2 k) (hdi i.2) hS (hSd i.2)
  refine ⟨hu'.1,hu'.2,?_,hStrong,hDStrong⟩
  exact actual_complex_configuration_graph_strong_limit (fun l=>rawSlater (U l))
    (fun l=>actualConfigurationSlaterJet (U l) (DU l)) (rawSlater u) (actualConfigurationSlaterJet u du)
    (fun l=>(hU' l).1) (fun l=>(hU' l).2) hu'.1 hu'.2 hStrong hDStrong
    (fun l=>actual_configuration_slater_C1_weak_graph (U l) (DU l) (hU l) (hDU l) (hKU l) (hKDU l) (hDer l))

#print axioms actual_column_slater_memLp
#print axioms actual_configuration_slater_C1_weak_graph
#print axioms actual_configuration_slater_memLp
#print axioms actual_configuration_slater_complete_weak_graph
end LiebFiniteSpinSewing
