import RobinEnergyBilinear
import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000

def WeakRobinEigen (K : CenteredRegion dim) (β lam : ℝ) (u : H1 K.region) : Prop :=
  ∀ w : H1 K.region, robinBilinear K β u w=
    lam*⟪H1Mass K.region u,H1Mass K.region w⟫_ℝ

theorem interior_smooth_trace_zero (K : CenteredRegion dim) {φ : Point dim→ℝ}
    (hφ : ContDiff ℝ 1 φ) (hD : tsupport φ⊆K.region.carrier) :
    H1Trace K (H1SmoothValue K.region φ hφ)=0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [H1_smooth_trace_ae K φ hφ,radial_surface_supported K] with z hz hZ
  rw [hz]
  apply Function.notMem_support.mp
  intro h
  have H := hD (subset_tsupport _ h)
  exact hZ.2 (by rwa [K.region.open_carrier.interior_eq])

theorem partial_smooth_inf {φ : Point dim→ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin dim) :
    ContDiff ℝ ∞ (bulkPartial i φ) := by
  unfold bulkPartial
  have H : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact H.clm_apply contDiff_const

theorem partial_support {φ : Point dim→ℝ} (i : Fin dim) :
    tsupport (bulkPartial i φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro z hz
  by_contra hn
  exact hz (by simp [bulkPartial,fderiv_of_notMem_tsupport ℝ hn])

def bulkLap (φ : Point dim→ℝ) (z : Point dim) := ∑ i : Fin dim,bulkPartial i (bulkPartial i φ) z

theorem interior_weak_helmholtz (K : CenteredRegion dim) {β lam : ℝ} {u : H1 K.region}
    (hu : WeakRobinEigen K β lam u) {φ : Point dim→ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hC : HasCompactSupport φ) (hD : tsupport φ⊆K.region.carrier) :
    (∑ i : Fin dim, ∫ z in K.region.carrier, bulkPartial i (bulkPartial i φ) z * H1Mass K.region u z)
      = -lam * ∫ z in K.region.carrier,φ z * H1Mass K.region u z := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let w := H1SmoothValue K.region φ hφ1
  have H := hu w
  rw [robinBilinear,interior_smooth_trace_zero K hφ1 hD,inner_zero_right,mul_zero,add_zero] at H
  have hg (i : Fin dim) : ⟪partialMap K.region.carrier i u.val,partialMap K.region.carrier i w.val⟫_ℝ =
      -(∫ z in K.region.carrier,bulkPartial i (bulkPartial i φ) z * H1Mass K.region u z) := by
    have h1 : ContDiff ℝ 1 (bulkPartial i φ) := (partial_smooth_inf hφ i).of_le (by norm_num)
    have W := graph_weak K.region u i (bulkPartial i φ) h1
      (hC.fderiv_apply ℝ (EuclideanSpace.single i (1:ℝ))) ((partial_support i).trans hD)
    rw [bulk_pair_integral,bulk_pair_integral] at W
    rw [MeasureTheory.L2.inner_def]
    apply Eq.trans _ W
    apply integral_congr_ae
    filter_upwards [H1_smooth_partial_ae K.region φ hφ1 i] with z hz
    change partialMap K.region.carrier i w.val z=bulkPartial i φ z at hz
    simp [hz,mul_comm]
  have hm : ⟪H1Mass K.region u,H1Mass K.region w⟫_ℝ =
      ∫ z in K.region.carrier,φ z*H1Mass K.region u z := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H1_smooth_mass_ae K.region φ hφ1] with z hz
    change H1Mass K.region w z=φ z at hz
    simp [hz,mul_comm]
  simp_rw [hg] at H
  rw [hm,Finset.sum_neg_distrib] at H
  linarith
#print axioms interior_smooth_trace_zero
#print axioms interior_weak_helmholtz
end RobinFull
