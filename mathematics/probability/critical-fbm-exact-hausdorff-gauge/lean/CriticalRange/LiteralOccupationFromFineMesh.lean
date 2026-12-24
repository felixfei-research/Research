import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.MetricSpace.Bounded

/-! Deterministic local occupation comparison from fine parameter
meshes and their actual image masses. For every open target set,
take cells whose entire images lie inside it. Their unions need
not be monotone; every relevant point is eventually captured, so
continuity from below applied to the tail intersections gives the
comparison. No supplied local measure equality or injectivity. -/

open Set Filter Function MeasureTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

private theorem measure_le_of_eventual_mesh_cover
    {T : Type} [MeasurableSpace T] (μ : Measure T) (E : Set T)
    (U : ℕ → Set T) (H : ℝ≥0∞) (hU : ∀ n, μ (U n) ≤ H)
    (hCover : ∀ t ∈ E, ∃ n : ℕ, ∀ j ≥ n, t ∈ U j) : μ E ≤ H := by
  let W (n : ℕ) : Set T := ⋂ j : ℕ, ⋂ _ : n≤j, U j
  have hMono : Monotone W := by
    intro i j hij x hx
    exact mem_iInter.mpr fun k => mem_iInter.mpr fun hjk =>
      mem_iInter.mp (mem_iInter.mp hx k) (hij.trans hjk)
  have hSub : E ⊆ ⋃ n, W n := by
    intro t ht
    obtain ⟨n,hn⟩ := hCover t ht
    exact mem_iUnion.mpr ⟨n,mem_iInter.mpr fun k => mem_iInter.mpr fun hk => hn k hk⟩
  have hEach (n : ℕ) : μ (W n)≤H := by
    have hW : W n⊆U n := fun _ h => mem_iInter.mp (mem_iInter.mp h n) le_rfl
    exact (measure_mono hW).trans (hU n)
  exact (measure_mono hSub).trans (by rw [hMono.measure_iUnion]; exact iSup_le hEach)

/-- Local restricted Hausdorff measure equals the scaled actual
pushforward on one compact parameter set, provided the explicit fine
mesh cells have the actual masses and null overlaps. The open-cell
capture premise expresses vanishing mesh, not any measure equality. -/
theorem occupation_local_measure_of_ae_disjoint_fine_mesh
    {T X : Type} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure T) (η : Measure X) (f : T → X) (hf : Continuous f)
    (J : Set T) (hJ : IsCompact J)
    (I : ℕ → Type) [∀ n, Fintype (I n)]
    (U : (n : ℕ) → I n → Set T) (hC : ∀ n i, IsCompact (U n i))
    (hCover : ∀ n, (⋃ i, U n i) = J)
    (hFine : ∀ t ∈ J, ∀ V : Set T, IsOpen V → t ∈ V →
      ∃ n : ℕ, ∀ j ≥ n, ∀ i, t ∈ U j i → U j i ⊆ V)
    (hμ : ∀ n, Pairwise (AEDisjoint μ on U n))
    (hη : ∀ n, Pairwise (AEDisjoint η on (fun i : I n => f '' U n i)))
    (c : ℝ≥0∞)
    (hMass : ∀ n i, η (f '' U n i) = c*μ (U n i))
    (hFin : η (f '' J) ≠ ∞) :
    η.restrict (f '' J) = c • Measure.map f (μ.restrict J) := by
  classical
  have hUsub (n : ℕ) (i : I n) : U n i ⊆ J := by
    rw [← hCover n]
    exact subset_iUnion (U n) i
  have hOpen (V : Set X) (hV : IsOpen V) :
      η (V ∩ f '' J) = c*μ (f ⁻¹' V ∩ J) := by
    let Good (n : ℕ) := {i : I n // f '' U n i ⊆ V}
    let C (n : ℕ) : Set T := ⋃ i : Good n, U n i
    let D (n : ℕ) : Set X := ⋃ i : Good n, f '' U n i
    have hD (n : ℕ) : D n = f '' C n := by
      change (⋃ i : Good n, f '' U n i) = f '' (⋃ i : Good n, U n i)
      rw [image_iUnion]
    have hCsub (n : ℕ) : C n ⊆ f ⁻¹' V ∩ J := by
      intro t ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp ht
      exact ⟨i.property ⟨t,hi,rfl⟩,hUsub n i hi⟩
    have hDsub (n : ℕ) : D n ⊆ V ∩ f '' J := by
      intro y hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact ⟨i.property hi,image_mono (hUsub n i) hi⟩
    have hCEv (t : T) (ht : t ∈ f ⁻¹' V ∩ J) :
        ∃ n : ℕ, ∀ j ≥ n, t ∈ C j := by
      obtain ⟨n,hn⟩ := hFine t ht.2 (f ⁻¹' V) (hV.preimage hf) ht.1
      refine ⟨n,fun j hj => ?_⟩
      have hU : t ∈ ⋃ i, U j i := (hCover j).symm ▸ ht.2
      obtain ⟨i,hi⟩ := mem_iUnion.mp hU
      have hg : f '' U j i ⊆ V := by
        rintro y ⟨p,hp,rfl⟩
        exact (hn j hj i hi) hp
      exact mem_iUnion.mpr ⟨⟨i,hg⟩,hi⟩
    have hDEv (y : X) (hy : y ∈ V ∩ f '' J) :
        ∃ n : ℕ, ∀ j ≥ n, y ∈ D j := by
      obtain ⟨t,ht,htf⟩ := hy.2
      have htV : t ∈ f ⁻¹' V := by
        change f t ∈ V
        rw [htf]
        exact hy.1
      obtain ⟨n,hn⟩ := hCEv t ⟨htV,ht⟩
      refine ⟨n,fun j hj => ?_⟩
      rw [hD]
      exact ⟨t,hn j hj,htf⟩
    have hEqual (n : ℕ) : η (D n) = c*μ (C n) := by
      have h₁ : Pairwise (AEDisjoint μ on (fun i : Good n => U n i)) :=
        fun i j hij => hμ n (fun he => hij (Subtype.ext he))
      have h₂ : Pairwise (AEDisjoint η on (fun i : Good n => f '' U n i)) :=
        fun i j hij => hη n (fun he => hij (Subtype.ext he))
      have h₃ (i : Good n) : NullMeasurableSet (U n i) μ :=
        (hC n i).isClosed.measurableSet.nullMeasurableSet
      have h₄ (i : Good n) : NullMeasurableSet (f '' U n i) η :=
        ((hC n i).image hf).isClosed.measurableSet.nullMeasurableSet
      have hSumC : μ (C n) = ∑ i : Good n, μ (U n i) := by
        change μ (⋃ i : Good n, U n i) = _
        rw [measure_iUnion₀ h₁ h₃,tsum_fintype]
      have hSumD : η (D n) = ∑ i : Good n, η (f '' U n i) := by
        change η (⋃ i : Good n, f '' U n i) = _
        rw [measure_iUnion₀ h₂ h₄,tsum_fintype]
      rw [hSumC,hSumD,Finset.mul_sum]
      simp only [hMass]
    apply le_antisymm
    · exact measure_le_of_eventual_mesh_cover η _ D _ (fun n =>
        (hEqual n).trans_le (mul_le_mul_left' (measure_mono (hCsub n)) c)) hDEv
    · change (c • μ) (f ⁻¹' V ∩ J) ≤ η (V ∩ f '' J)
      exact measure_le_of_eventual_mesh_cover (c • μ) _ C _ (fun n => by
        change c*μ (C n) ≤ η (V ∩ f '' J)
        rw [← hEqual n]
        exact measure_mono (hDsub n)) hCEv
  have hWhole : (⋃ _n : ℕ, (univ : Set X)) = univ :=
    eq_univ_iff_forall.mpr (fun y => mem_iUnion.mpr ⟨0,mem_univ y⟩)
  refine Measure.ext_of_generateFrom_of_iUnion {V : Set X | IsOpen V} (fun _ => univ)
    BorelSpace.measurable_eq isPiSystem_isOpen hWhole (fun _ => isOpen_univ) ?_ ?_
  · intro n
    rwa [Measure.restrict_apply_univ]
  · intro V hV
    rw [Measure.restrict_apply hV.measurableSet,Measure.smul_apply,smul_eq_mul,
      Measure.map_apply hf.measurable hV.measurableSet,
      Measure.restrict_apply (hf.measurable hV.measurableSet)]
    exact hOpen V hV

end
end CriticalRange
