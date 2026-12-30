import IwaniecActualDegreeProjection
import IwaniecActualSchwartzLinearImage
set_option maxHeartbeats 2600000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped ENNReal SchwartzMap FourierTransform
namespace IwaniecMartin
variable {n:ℕ}
local notation "I" => Fin (n+1)
local notation "W" => ActualComplexExteriorSpace I
local notation "V" => EuclideanSpace ℝ I
local notation "S" => 𝓢(V,W)

theorem actual_Lp_comp_Schwartz_linear_image (p:ℝ≥0∞) (L:W→L[ℂ]W) (f:S) :
    L.compLp (f.toLp p volume)=(actualSchwartzLinearImage L f).toLp p volume := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLp' (f.toLp p volume),f.coeFn_toLp p volume,
    (actualSchwartzLinearImage L f).coeFn_toLp p volume] with x h1 h2 h3
  rw [h1,h2,h3,actual_schwartz_linear_image_apply]

theorem actual_L2_Fourier_comp_commutes (L:W→L[ℂ]W) (f:Lp W 2 (volume:Measure V)) :
    actualL2Fourier (L.compLp f)=L.compLp (actualL2Fourier f) := by
  have hD:DenseRange (fun s:S=>s.toLp 2 (volume:Measure V)):=actual_schwartz_dense_Lp 2 (by simp)
  let F : Lp W 2 (volume:Measure V) ≃ₗᵢ[ℂ] Lp W 2 (volume:Measure V):=actualL2Fourier
  have hA:Continuous (fun f:Lp W 2 (volume:Measure V)=>actualL2Fourier (L.compLp f)):=
    F.continuous.comp (L.compLpL 2 volume).continuous
  have hB:Continuous (fun f:Lp W 2 (volume:Measure V)=>L.compLp (actualL2Fourier f)):=
    (L.compLpL 2 volume).continuous.comp F.continuous
  apply hD.induction_on (p:=fun g=>actualL2Fourier (L.compLp g)=L.compLp (actualL2Fourier g)) f (isClosed_eq hA hB)
  intro s
  rw [actual_Lp_comp_Schwartz_linear_image,actual_L2Fourier_schwartz,actual_L2Fourier_schwartz,actual_Lp_comp_Schwartz_linear_image]
  apply Lp.ext
  filter_upwards [(SchwartzMap.fourierTransformCLM ℂ (actualSchwartzLinearImage L s)).coeFn_toLp 2 volume,
    (actualSchwartzLinearImage L (SchwartzMap.fourierTransformCLM ℂ s)).coeFn_toLp 2 volume] with x h1 h2
  rw [h1,h2,actual_schwartz_linear_image_apply]
  exact actual_fourier_schwartz_linear_image L s x

theorem actual_Lp_degree_projection_fixed_iff (p:ℝ≥0∞) (k:ℕ) (f:Lp W p (volume:Measure V)) :
    (actualDegreeProjection k).compLp f=f ↔ ∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f x) := by
  constructor
  · intro h
    have hA: (actualDegreeProjection k).compLp f=ᵐ[volume] fun x=>actualDegreeProjection k (f x):=
      (actualDegreeProjection k).coeFn_compLp' f
    rw [h] at hA
    filter_upwards [hA] with x hx
    exact (actual_degree_projection_fixed k (f x)).mp hx.symm
  · intro h
    apply Lp.ext
    filter_upwards [(actualDegreeProjection k).coeFn_compLp' f,h] with x h1 h2
    rw [h1,(actual_degree_projection_fixed k (f x)).mpr h2]

theorem actual_L2_Fourier_degree_iff (k:ℕ) (f:Lp W 2 (volume:Measure V)) :
    (∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (actualL2Fourier f x)) ↔
      ∀ᵐ x:V ∂volume,ActualComplexExteriorDegree k (f x) := by
  rw [←actual_Lp_degree_projection_fixed_iff,←actual_Lp_degree_projection_fixed_iff,←actual_L2_Fourier_comp_commutes]
  exact actualL2Fourier.injective.eq_iff

#print axioms IwaniecMartin.actual_Lp_comp_Schwartz_linear_image
#print axioms IwaniecMartin.actual_L2_Fourier_comp_commutes
#print axioms IwaniecMartin.actual_Lp_degree_projection_fixed_iff
#print axioms IwaniecMartin.actual_L2_Fourier_degree_iff
end IwaniecMartin
