import SteklovActualGlobalUpper
import SteklovActualRectangleAttainment

/-!
The exact normalized supremum and sharp attaining rectangles. The
external inputs are the standard classical Steklov lower complement
on the genuine Euclidean body, the published separated multiplicity
classification for rectangles, and the classical similarity covariance.
Neither the supremum bound, the lower sharp constant, the shape, nor
any counting asymptotic is a hypothesis.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace SharpSteklov

/-- Classical spectral interface for the genuine Euclidean form and
Hausdorff-1 boundary mass. The zero index is allowed to have the
constant zero eigenvalue; positivity is only at positive indices. -/
structure ClassicalPlanarSteklovSpectralFamily (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ) : Prop where
  positive : ∀ K : DiameterAlignedBody,∀ n : ℕ,0<n → 0<normalizedSpectrum K n
  lowerComplement : ∀ K : DiameterAlignedBody,∀ n : ℕ,K.ActualSteklovLowerComplement (normalizedSpectrum K n) n

def actualConvexDiameterOneSteklovSupremum (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range fun K : DiameterAlignedBody => normalizedSpectrum K n)

theorem actual_convex_high_index_isodiametric_sharp
    (normalizedSpectrum : DiameterAlignedBody → ℕ → ℝ) (σ : ℝ → ℝ → ℕ → ℝ)
    (hConvex : ClassicalPlanarSteklovSpectralFamily normalizedSpectrum)
    (hSep : ∀ a h,0<h → h<a → ClassicalRectangleSeparatedSpectrum a h (σ a h))
    (hScale : ClassicalRectangleNormalizationScaling normalizedSpectrum σ) :
    Tendsto (fun n : ℕ => actualConvexDiameterOneSteklovSupremum normalizedSpectrum n/(n:ℝ))
        atTop (𝓝 (Real.pi/stripAlpha)) ∧
    Tendsto (fun n : ℕ => normalizedSpectrum (extremalPhysicalNormalizedRectangle n) n/(n:ℝ))
        atTop (𝓝 (Real.pi/stripAlpha)) := by
  let c := Real.pi/stripAlpha
  have hU {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,∀ K : DiameterAlignedBody,normalizedSpectrum K n≤(c+δ)*(n:ℝ) := by
    filter_upwards [DiameterAlignedBody.actual_convex_uniform_high_index_upper_of_classical_complement hδ,
      eventually_ge_atTop (1:ℕ)] with n hN h1
    exact fun K => hN K (normalizedSpectrum K n) (hConvex.positive K n (zero_lt_one.trans_le h1))
      (hConvex.lowerComplement K n)
  have hUF {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,actualConvexDiameterOneSteklovSupremum normalizedSpectrum n≤(c+δ)*(n:ℝ) := by
    filter_upwards [hU hδ] with n h
    unfold actualConvexDiameterOneSteklovSupremum
    have hNon : (Set.range (fun K : DiameterAlignedBody => normalizedSpectrum K n)).Nonempty :=
      ⟨normalizedSpectrum (extremalPhysicalNormalizedRectangle n) n,
        ⟨extremalPhysicalNormalizedRectangle n, rfl⟩⟩
    refine csSup_le hNon ?_
    rintro _ ⟨K,rfl⟩
    exact h K
  have hR {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,(c-δ)*(n:ℝ)≤normalizedSpectrum (extremalPhysicalNormalizedRectangle n) n :=
    actual_rectangles_attain_upper_slope_from_classical_separation normalizedSpectrum σ hSep hScale hδ
  have hRL {δ : ℝ} (hδ : 0<δ) :
      ∀ᶠ n : ℕ in atTop,(c-δ)*(n:ℝ)≤actualConvexDiameterOneSteklovSupremum normalizedSpectrum n := by
    filter_upwards [hR hδ,hU (show (0:ℝ)<1 from zero_lt_one)] with n hL hTop
    have hB : BddAbove (Set.range (fun K : DiameterAlignedBody => normalizedSpectrum K n)) := by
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

#print axioms actual_convex_high_index_isodiametric_sharp
end SharpSteklov
