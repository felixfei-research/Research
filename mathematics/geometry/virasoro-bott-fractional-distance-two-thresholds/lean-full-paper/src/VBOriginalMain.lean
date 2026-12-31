import VBAllBase
import IntrinsicCriticalAllThreshold

open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance VirasoroCircleLift

/-- The critical base vanishing assertion on the actual embedded circle with
the same independently defined finite-piece smooth length infimum as the paper. -/
theorem original_virasoro_base_low (s : ℝ) (f g : Circle→Circle)
    (hf : EmbeddedCircleDiffeo f) (hg : EmbeddedCircleDiffeo g)
    (hs : s≤1/2) : intrinsicBaseDistance s f g=0 := by
  obtain ⟨a,rfl⟩ := embedded_circle_diffeo_has_lift hf
  obtain ⟨b,rfl⟩ := embedded_circle_diffeo_has_lift hg
  rw [intrinsic_base_infimum]
  exact vb_all_base_low _ _ hs

theorem original_virasoro_bott_low (s : ℝ) (f g : Circle→Circle) (A B : ℝ)
    (hf : EmbeddedCircleDiffeo f) (hg : EmbeddedCircleDiffeo g)
    (hs₀ : 0≤s) (hs : s≤1/2) :
    intrinsicBottDistance s (f,A) (g,B)=0 := by
  rw [actual_embedded_circle_bott_distance s f g A B hf hg hs₀ (by linarith)]
  exact original_virasoro_base_low s f g hf hg hs

theorem original_virasoro_intermediate (s : ℝ) (f g : Circle→Circle) (A B : ℝ)
    (hf : EmbeddedCircleDiffeo f) (hg : EmbeddedCircleDiffeo g)
    (hs₁ : 1/2<s) (hs₂ : s<3/2) :
    intrinsicBottDistance s (f,A) (g,B)=intrinsicBaseDistance s f g ∧
      (intrinsicBottDistance s (f,A) (g,B)=0 ↔ f=g) := by
  refine ⟨actual_embedded_circle_bott_distance s f g A B hf hg (by linarith) hs₂,?_⟩
  obtain ⟨a,ha⟩ := embedded_circle_diffeo_has_lift hf
  obtain ⟨b,hb⟩ := embedded_circle_diffeo_has_lift hg
  have heA : projectCenter (a,A)=(f,A) := Prod.ext ha rfl
  have heB : projectCenter (b,B)=(g,B) := Prod.ext hb rfl
  rw [←heA,←heB,intrinsic_bott_infimum,actual_smooth_intermediate_central_fibers _ _ _ _ _ hs₁ hs₂,
    endpoint_eq_iff_actual_eq,ha,hb]

theorem original_virasoro_critical_high (s : ℝ) (f g : Circle→Circle) (A B : ℝ)
    (hf : EmbeddedCircleDiffeo f) (hg : EmbeddedCircleDiffeo g)
    (hs : 3/2≤s) (hne : (f,A)≠(g,B)) :
    0 < intrinsicBottDistance s (f,A) (g,B) :=
  VirasoroCritical.actual_embedded_circle_critical_point_separation f g hf hg A B s hs hne

/-- All three regimes of the original manuscript theorem, with the genuine
intrinsic embedded-circle paths, full range of exponents, and actual center. -/
theorem original_virasoro_bott_two_thresholds (s : ℝ) (hs : 0≤s)
    (f g : Circle→Circle) (hf : EmbeddedCircleDiffeo f) (hg : EmbeddedCircleDiffeo g) (A B : ℝ) :
    (s≤1/2 → intrinsicBottDistance s (f,A) (g,B)=0) ∧
    (1/2<s → s<3/2 →
      intrinsicBottDistance s (f,A) (g,B)=intrinsicBaseDistance s f g ∧
      (intrinsicBottDistance s (f,A) (g,B)=0 ↔ f=g)) ∧
    (3/2≤s → (f,A)≠(g,B) → 0 < intrinsicBottDistance s (f,A) (g,B)) :=
  ⟨original_virasoro_bott_low s f g A B hf hg hs,
    original_virasoro_intermediate s f g A B hf hg,
    original_virasoro_critical_high s f g A B hf hg⟩

#print axioms original_virasoro_base_low
#print axioms original_virasoro_bott_low
#print axioms original_virasoro_intermediate
#print axioms original_virasoro_critical_high
#print axioms original_virasoro_bott_two_thresholds
end VirasoroFull
