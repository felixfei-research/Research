import ZwartTailProbability
open Finset Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

def gridCoeffBad (X : Trace I) (b er D : ℝ) (G : Finset ℝ) : Prop :=
  ∃ g ∈ G, D < |X.truncMass b g - er * ((X.active g).card : ℝ)|

def bigMassBad (X : Trace I) (b T B : ℝ) : Prop :=
  ∃ t ∈ Icc 0 T, B < X.bigMass b t

theorem finite_grid_probability (μ : Measure Ω) (X : Ω → Trace I) (b er D T : ℝ)
    (G : Finset ℝ) (M : ℕ) {p : ℝ≥0∞}
    (h : ∀ g ∈ G, μ {x | capped (X x) T M ∧
        D < |(X x).truncMass b g - er * (((X x).active g).card : ℝ)|} ≤ p) :
    μ {x | capped (X x) T M ∧ gridCoeffBad (X x) b er D G} ≤ (G.card : ℝ≥0∞) * p := by
  let S (g : ℝ) := {x | capped (X x) T M ∧
        D < |(X x).truncMass b g - er * (((X x).active g).card : ℝ)|}
  have hsub : {x | capped (X x) T M ∧ gridCoeffBad (X x) b er D G} ⊆ ⋃ g ∈ G, S g := by
    rintro x ⟨hc, g, hg, hx⟩
    exact mem_iUnion.2 ⟨g, mem_iUnion.2 ⟨hg, hc, hx⟩⟩
  calc
    _ ≤ ∑ g ∈ G, μ (S g) := by
      exact (measure_mono hsub).trans (measure_biUnion_finset_le G S)
    _ ≤ ∑ g ∈ G, p := sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

theorem stationary_continuous_time_bound (μ : Measure Ω) (X : Ω → Trace I)
    {e er b D B T T' ω A : ℝ} (M : ℕ) (G : Finset ℝ)
    (he : 0 ≤ e) (hb : 0 ≤ b) (her : er ≤ e)
    (hcover : ∀ t ∈ Icc 0 T, ∃ s ∈ G, ∃ u ∈ G,
      s ∈ Icc 0 T' ∧ u ∈ Icc 0 T' ∧ s ≤ t ∧ t ≤ u)
    (control : Ω → Prop)
    (hcontrol : ∀ x, control x → ∀ s ∈ G, ∀ u ∈ G,
      ∀ t ∈ Icc 0 T, s ≤ t → t ≤ u →
      |(X x).workload t - (X x).workload s| ≤ ω ∧
      |(X x).workload t - (X x).workload u| ≤ ω ∧
      (((X x).arrivals s u).card : ℝ) ≤ A)
    {pc pb pg pt : ℝ≥0∞}
    (hc : μ {x | ¬ capped (X x) T' M} ≤ pc)
    (hbig : μ {x | bigMassBad (X x) b T' B} ≤ pb)
    (hgrid : ∀ g ∈ G, μ {x | capped (X x) T' M ∧
      D < |(X x).truncMass b g - er * (((X x).active g).card : ℝ)|} ≤ pg)
    (hctl : μ {x | ¬ control x} ≤ pt) :
    μ {x | ∃ t ∈ Icc 0 T, D+B+(e-er)*M+ω+e*A <
      |(X x).workload t - e * (((X x).active t).card : ℝ)|} ≤
      pc + pb + (G.card : ℝ≥0∞)*pg + pt := by
  let C := {x | ¬ capped (X x) T' M}
  let B' := {x | bigMassBad (X x) b T' B}
  let G' := {x | capped (X x) T' M ∧ gridCoeffBad (X x) b er D G}
  let L := {x | ¬ control x}
  have hsub : {x | ∃ t ∈ Icc 0 T, D+B+(e-er)*M+ω+e*A <
      |(X x).workload t - e * (((X x).active t).card : ℝ)|} ⊆ C ∪ B' ∪ G' ∪ L := by
    rintro x ⟨t, ht, h⟩
    by_contra! hx
    simp only [mem_union, not_or] at hx
    have hc' : capped (X x) T' M := Classical.byContradiction hx.1.1.1
    have hB : ¬ bigMassBad (X x) b T' B := hx.1.1.2
    have hG : ¬ gridCoeffBad (X x) b er D G := fun h => hx.1.2 ⟨hc', h⟩
    have hL : control x := Classical.byContradiction hx.2
    obtain ⟨s, hs, u, hu, hsT, huT, hst, htu⟩ := hcover t ht
    have grid : ∀ g ∈ G, ∀ hg : g ∈ Icc 0 T',
      |(X x).workload g - e * (((X x).active g).card : ℝ)| ≤ D+B+(e-er)*M := by
      intro g hg hh
      apply grid_endpoint_error (X x) hb (sub_nonneg.mpr her)
      · exact le_of_not_gt (fun hw => hG ⟨g, hg, hw⟩)
      · exact_mod_cast hc' g hh
      · exact le_of_not_gt (fun hw => hB ⟨g, hh, hw⟩)
    obtain ⟨hwS, hwU, ha⟩ := hcontrol x hL s hs u hu t ht hst htu
    exact h.not_ge (grid_error (X x) he hst htu (grid s hs hsT) (grid u hu huT) hwS hwU ha)
  calc
    _ ≤ μ (C ∪ B' ∪ G' ∪ L) := measure_mono hsub
    _ ≤ μ C + μ B' + μ G' + μ L :=
      (measure_union_le _ _).trans (add_le_add_right
        ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)) _)
    _ ≤ _ := add_le_add (add_le_add (add_le_add hc hbig)
      (finite_grid_probability μ X b er D T' G M hgrid)) hctl

end ZwartStationary
