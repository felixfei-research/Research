import RobinPlaneFubini
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
set_option maxHeartbeats 800000
def planarFluxField (K : Region 2) (u v : H1 K) (z : Point 2) : ℝ :=
  H1Mass K u z*partialMap K.carrier 0 v.val z-H1Mass K v z*partialMap K.carrier 0 u.val z
def planarOverlapField (K : Region 2) (u v : H1 K) (z : Point 2) : ℝ :=
  H1Mass K u z*H1Mass K v z

theorem planar_flux_field_integrable (K : Region 2) (u v : H1 K) :
    Integrable (planarFluxField K u v) (BulkMeasure K.carrier) :=
  ((Lp.memLp (H1Mass K u)).integrable_mul (q:=2) (Lp.memLp (partialMap K.carrier 0 v.val))).sub
    ((Lp.memLp (H1Mass K v)).integrable_mul (q:=2) (Lp.memLp (partialMap K.carrier 0 u.val)))
theorem planar_overlap_field_integrable (K : Region 2) (u v : H1 K) :
    Integrable (planarOverlapField K u v) (BulkMeasure K.carrier) :=
  (Lp.memLp (H1Mass K u)).integrable_mul (q:=2) (Lp.memLp (H1Mass K v))

def planarFlux (K : Region 2) (u v : H1 K) : ℝ→ℝ := planarSliceIntegral K (planarFluxField K u v)
def planarOverlap (K : Region 2) (u v : H1 K) : ℝ→ℝ := planarSliceIntegral K (planarOverlapField K u v)

theorem planar_flux_integrable (K : Region 2) (u v : H1 K) : Integrable (planarFlux K u v) volume :=
  planar_slice_integrable K (planar_flux_field_integrable K u v)
theorem planar_overlap_integrable (K : Region 2) (u v : H1 K) : Integrable (planarOverlap K u v) volume :=
  planar_slice_integrable K (planar_overlap_field_integrable K u v)

theorem planar_slice_weak_flux (K : CenteredRegion 2) {β lam₁ lam₂ : ℝ} {u v : H1 K.region}
    (hu : WeakRobinEigen K β lam₁ u) (hv : WeakRobinEigen K β lam₂ v)
    (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f)
    (C : ℝ) (hC : 0≤C) (h0 : ∀ t, |f t|≤C) (h1 : ∀ t, |deriv f t|≤C) :
    (∫ x,deriv f x*planarFlux K.region u v x)=(lam₂-lam₁)*(∫ x,f x*planarOverlap K.region u v x) := by
  have H := robin_axial_weak_flux K 0 hu hv f hf C hC h0 h1
  have HF := planar_slice_test K.region (planar_flux_field_integrable K.region u v) (deriv f)
    (hf.continuous_deriv (by norm_num)).measurable C h1
  have HG := planar_slice_test K.region (planar_overlap_field_integrable K.region u v) f hf.continuous.measurable C h0
  have H' : (∫ z,deriv f (z 0)*planarFluxField K.region u v z ∂BulkMeasure K.region.carrier)=
      (lam₂-lam₁)*(∫ z,f (z 0)*planarOverlapField K.region u v z ∂BulkMeasure K.region.carrier) := by
    change _ = _
    rw [show (fun z=>f (z 0)*planarOverlapField K.region u v z)=(fun z=>f (z 0)*H1Mass K.region u z*H1Mass K.region v z) by
      funext z; unfold planarOverlapField; ring]
    exact H
  exact HF.symm.trans (H'.trans (congrArg (fun t : ℝ=>(lam₂-lam₁)*t) HG))
#print axioms planar_flux_field_integrable
#print axioms planar_overlap_field_integrable
#print axioms planar_flux_integrable
#print axioms planar_overlap_integrable
#print axioms planar_slice_weak_flux
end RobinFull
