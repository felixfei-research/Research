import WassersteinShear

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

def interiorSquare : Set (ℝ×ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

theorem commutator_fixed_outside_inner
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (s δ M : ℝ) (hδ : 0<δ) (hM : |s| * M ≤ δ/2)
    (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M)
    (hfs : ∀ x ∉ Ioo δ (1-δ), f x=0) (hgs : ∀ x ∉ Ioo δ (1-δ), g x=0)
    (z : ℝ×ℝ) (hz : z ∉ Icc (δ/2) (1-δ/2) ×ˢ Icc (δ/2) (1-δ/2)) :
    commutator f g hf hg s z = z := by
  rcases z with ⟨x,y⟩
  have hfstep u : |s*f u| ≤ δ/2 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hfM u) (abs_nonneg _)).trans hM
  have hgstep u : |s*g u| ≤ δ/2 := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hgM u) (abs_nonneg _)).trans hM
  have hmove {w v : ℝ} (hw : w ∉ Icc (δ/2) (1-δ/2)) (hv : |v| ≤ δ/2) :
      w+v ∉ Ioo δ (1-δ) := by
    intro H
    have H' := abs_le.mp hv
    apply hw
    exact ⟨by linarith [H.1,H'.2],by linarith [H.2,H'.1]⟩
  rw [commutator_coordinates]
  by_cases hx : x ∈ Icc (δ/2) (1-δ/2)
  · have hy : y ∉ Icc (δ/2) (1-δ/2) := fun hy => hz ⟨hx,hy⟩
    have hfy : f y = 0 := hfs y (by simpa only [add_zero] using hmove hy (show |(0:ℝ)| ≤ δ/2 by rw [abs_zero]; positivity))
    have hfys : f (y+s*g x) = 0 := hfs _ (hmove hy (hgstep x))
    simp [hfy,hfys]
  · have hgx : g x = 0 := hgs x (by simpa only [add_zero] using hmove hx (show |(0:ℝ)| ≤ δ/2 by rw [abs_zero]; positivity))
    have hgxs : g (x+s*f y)=0 := hgs _ (hmove hx (hfstep y))
    simp [hgx,hgxs]

theorem commutator_preserves_square
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (s δ M : ℝ) (hδ : 0<δ) (hM : |s| * M ≤ δ/2)
    (hfM : ∀ x, |f x| ≤ M) (hgM : ∀ x, |g x| ≤ M)
    (hfs : ∀ x ∉ Ioo δ (1-δ), f x=0) (hgs : ∀ x ∉ Ioo δ (1-δ), g x=0) :
    MeasurePreserving (commutator f g hf hg s) uniform2 uniform2 := by
  let e := commutator f g hf hg s
  have hc : Icc (δ/2) (1-δ/2) ×ˢ Icc (δ/2) (1-δ/2) ⊆ interiorSquare := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
  have hE : e ⁻¹' interiorSquare = interiorSquare := by
    ext z
    change e z ∈ interiorSquare ↔ z ∈ interiorSquare
    constructor
    · intro hz
      by_contra H
      have he := commutator_fixed_outside_inner f g hf hg s δ M hδ hM hfM hgM hfs hgs z (fun h => H (hc h))
      exact H (he ▸ hz)
    · intro hz
      by_contra H
      have he := commutator_fixed_outside_inner f g hf hg s δ M hδ hM hfM hgM hfs hgs (e z) (fun h => H (hc h))
      have eq : z=e z := e.injective he.symm
      exact H (eq ▸ hz)
  have hp := (commutator_preserves_volume f g hf hg s).restrict_preimage_emb e.measurableEmbedding interiorSquare
  rw [hE] at hp
  simpa [interiorSquare,planeVolume,uniform2,unif01,Measure.prod_restrict] using hp

end HermiteGap
