import SteklovActualAttainment
import SteklovActualClassicalFamily
import SteklovActualSaturatedGeometry
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_actual_high_index_isodiametric_sharp :
    Tendsto (fun n : ℕ => actualConvexDiameterOneSteklovSupremum steklovActualEigenvalue n/(n:ℝ))
        atTop (𝓝 (Real.pi/stripAlpha)) ∧
    Tendsto (fun n : ℕ => steklovActualEigenvalue (extremalPhysicalNormalizedRectangle n) n/(n:ℝ))
        atTop (𝓝 (Real.pi/stripAlpha)) := by
  let c := Real.pi/stripAlpha
  have hU {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,∀ K : DiameterAlignedBody,steklovActualEigenvalue K n≤(c+δ)*(n:ℝ) := by
    filter_upwards [DiameterAlignedBody.actual_convex_uniform_high_index_upper_of_classical_complement hδ,
      eventually_ge_atTop (1:ℕ)] with n hN h1
    exact fun K => hN K (steklovActualEigenvalue K n) (steklov_actual_classical_family.positive K n (zero_lt_one.trans_le h1))
      (steklov_actual_classical_family.lowerComplement K n)
  have hUF {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,actualConvexDiameterOneSteklovSupremum steklovActualEigenvalue n≤(c+δ)*(n:ℝ) := by
    filter_upwards [hU hδ] with n h
    unfold actualConvexDiameterOneSteklovSupremum
    have hNon : (Set.range (fun K : DiameterAlignedBody => steklovActualEigenvalue K n)).Nonempty :=
      ⟨steklovActualEigenvalue (extremalPhysicalNormalizedRectangle n) n,
        ⟨extremalPhysicalNormalizedRectangle n, rfl⟩⟩
    refine csSup_le hNon ?_
    rintro _ ⟨K,rfl⟩
    exact h K
  have hR {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,(c-δ)*(n:ℝ)≤steklovActualEigenvalue (extremalPhysicalNormalizedRectangle n) n :=
    steklov_actual_rectangles_attain_upper_slope hδ
  have hRL {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,(c-δ)*(n:ℝ)≤actualConvexDiameterOneSteklovSupremum steklovActualEigenvalue n := by
    filter_upwards [hR hδ,hU (show (0:ℝ)<1 from zero_lt_one)] with n hL hTop
    have hB : BddAbove (Set.range (fun K : DiameterAlignedBody => steklovActualEigenvalue K n)) := by
      refine ⟨(c+1)*(n:ℝ),?_⟩
      rintro _ ⟨K,rfl⟩
      exact hTop K
    exact hL.trans (le_csSup hB ⟨extremalPhysicalNormalizedRectangle n,rfl⟩)
  have hResult (g : ℕ → ℝ)
      (hLower : ∀ δ:ℝ,0<δ → ∀ᶠ n:ℕ in atTop,(c-δ)*(n:ℝ)≤g n)
      (hUpper : ∀ δ:ℝ,0<δ → ∀ᶠ n:ℕ in atTop,g n≤(c+δ)*(n:ℝ)) :
      Tendsto (fun n : ℕ => g n/(n:ℝ)) atTop (𝓝 c) := by
    apply tendsto_order.2
    constructor
    · intro t ht
      let δ := (c-t)/2
      have hδ : 0<δ := div_pos (sub_pos.mpr ht) (by norm_num)
      filter_upwards [hLower δ hδ,eventually_ge_atTop (1:ℕ)] with n hL hn
      have hN : (0:ℝ)<n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
      exact (lt_div_iff₀ hN).2 ((mul_lt_mul_of_pos_right (by dsimp only [δ]; linarith only [ht]) hN).trans_le hL)
    · intro t ht
      let δ := (t-c)/2
      have hδ : 0<δ := div_pos (sub_pos.mpr ht) (by norm_num)
      filter_upwards [hUpper δ hδ,eventually_ge_atTop (1:ℕ)] with n hU h1
      have hN : (0:ℝ)<n := Nat.cast_pos.mpr (zero_lt_one.trans_le h1)
      exact (div_lt_iff₀ hN).2 (hU.trans_lt
        (mul_lt_mul_of_pos_right (by dsimp only [δ]; linarith only [ht]) hN))
  exact ⟨hResult _ (fun _ hδ => hRL hδ) (fun _ hδ => hUF hδ),
    hResult _ (fun _ hδ => hR hδ) (fun _ hδ => (hU hδ).mono fun n h => h (extremalPhysicalNormalizedRectangle n))⟩


theorem steklov_original_diameter_product_limit :
    Tendsto (fun n : ℕ =>
      sSup (Set.range fun K : ActualPlanarConvexBody => Metric.diam K.carrier*steklovPhysicalEigenvalue K.carrier n)/(n:ℝ))
      atTop (𝓝 (Real.pi/stripAlpha)) := by
  have hE (n : ℕ) : sSup (Set.range fun K : ActualPlanarConvexBody=>Metric.diam K.carrier*steklovPhysicalEigenvalue K.carrier n)=
      actualConvexDiameterOneSteklovSupremum steklovActualEigenvalue n := by
    unfold actualConvexDiameterOneSteklovSupremum
    rw [actual_diameter_product_range_eq_normalized (fun K n=>steklovPhysicalEigenvalue K.carrier n)
      steklovActualEigenvalue steklov_actual_body_scaling n]
  simpa only [hE] using steklov_actual_high_index_isodiametric_sharp.1

theorem steklov_original_saturated_geometry
    (K : ℕ→DiameterAlignedBody)
    (hRate : Tendsto (fun n : ℕ=>steklovActualEigenvalue (K n) n/(n:ℝ)) atTop (𝓝 (Real.pi/stripAlpha))) :
    Tendsto (fun n : ℕ => hausdorffDist (K n).carrier actualDiameterSegment) atTop (𝓝 0) ∧
    (∀ e : ℝ,0<e → e<1/2 → ∀ d : ℝ,0<d →
      ∀ᶠ n : ℕ in atTop,∀ x∈Icc e (1-e),|(n:ℝ)*(K n).width x-2*stripAlpha/Real.pi|<d) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*(K n).actualMaximumWidth) atTop (𝓝 (2*stripAlpha/Real.pi)) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*((volume:Measure Plane) (K n).carrier).toReal)
      atTop (𝓝 (2*stripAlpha/Real.pi)) :=
  DiameterAlignedBody.actual_saturating_convex_geometry_of_classical_complement K
    (fun n=>steklovActualEigenvalue (K n) n) (Eventually.of_forall (fun n=>steklov_actual_lower_complement (K n) n)) hRate

#print axioms steklov_actual_high_index_isodiametric_sharp
#print axioms steklov_original_diameter_product_limit
#print axioms steklov_original_saturated_geometry
end SharpSteklov
