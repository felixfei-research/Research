import NeutralFrohlichActualLocalizedHardy
import Mathlib.MeasureTheory.Function.LocallyIntegrable
/-! Physical Euclidean integrated localization in §5.1, with one-center
Hardy as the only locality-specific analytic input. The common operator
norm form can be obtained from the usual Hilbert/spinor kinetic form by
a fixed dimension factor; no particle-number constant is introduced. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace NeutralFrohlichGram
open NeutralFrohlichSplit NeutralFrohlichLT
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def OneCenterHardy (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (H : ℝ) : Prop :=
  ∀ a : PhysSpace, ∀ u : PhysSpace → E, ContDiff ℝ 1 u → HasCompactSupport u →
    Integrable (fun x => (dist x a)⁻¹^2*physicalMassDensity u x) volume ∧
    (∫ x, (dist x a)⁻¹^2*physicalMassDensity u x) ≤
      H*(∫ x,physicalKineticDensity u x)

omit [NormedSpace ℝ E] in
theorem physical_mass_compactSupport (u : PhysSpace → E) (hc : HasCompactSupport u) :
    HasCompactSupport (physicalMassDensity u) :=
  hc.norm.comp_left (g := fun y : ℝ => y^2) (by norm_num)

omit [NormedSpace ℝ E] in
theorem physical_mass_integrable (u : PhysSpace → E) (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (physicalMassDensity u) volume :=
  (hu.norm.pow 2).integrable_of_hasCompactSupport (physical_mass_compactSupport u hc)

theorem physical_kinetic_integrable (u : PhysSpace → E) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    Integrable (physicalKineticDensity u) volume := by
  have hm : HasCompactSupport (physicalKineticDensity u) :=
    (hc.fderiv ℝ).norm.comp_left (g := fun y : ℝ => y^2) (by norm_num)
  exact ((contDiff_one_iff_fderiv.mp hu).2.norm.pow 2).integrable_of_hasCompactSupport hm

omit [NormedSpace ℝ E] in
theorem physical_mass_LiebThirring_integrable (u : PhysSpace → E)
    (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun x => physicalMassDensity u x ^ (5/3:ℝ)) volume := by
  exact ((hu.norm.pow 2).rpow_const (p := (5/3:ℝ)) (by intro x; right; norm_num)).integrable_of_hasCompactSupport
    ((physical_mass_compactSupport u hc).rpow_const (by norm_num))

theorem actual_voronoi_weight_measurable {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ) :
    Measurable (actualVoronoiWeight a s) := by
  unfold actualVoronoiWeight
  apply Finset.measurable_sum
  intro i _
  apply Measurable.indicator _ (actual_voronoi_measurable a i)
  unfold capWeight
  fun_prop

theorem nearest_anchor_weight_measurable {n : ℕ} (a : Fin n → PhysSpace) :
    Measurable (nearestAnchorWeight a) := by
  unfold nearestAnchorWeight
  apply Finset.measurable_sum
  intro i _
  exact Measurable.indicator (by fun_prop) (actual_voronoi_measurable a i)

theorem actual_voronoi_weight_global_bound {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (hs : ∀ i, 0<s i) (x : PhysSpace) :
    actualVoronoiWeight a s x ≤ ∑ i,(s i)⁻¹^2 := by
  unfold actualVoronoiWeight
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : x∈actualVoronoi a i
  · rw [indicator_of_mem h]
    unfold capWeight
    have h' : (max (s i) ‖x-a i‖)⁻¹ ≤ (s i)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (hs i) (le_max_left (s i) ‖x-a i‖)
    exact pow_le_pow_left₀ (inv_nonneg.mpr ((hs i).le.trans (le_max_left _ _))) h' 2
  · rw [indicator_of_notMem h]
    positivity

theorem physical_voronoi_mixed_integrable {n : ℕ} (a : Fin n → PhysSpace) (s : Fin n → ℝ)
    (hs : ∀ i, 0<s i) (u : PhysSpace → E) (hu : Continuous u) (hc : HasCompactSupport u) :
    Integrable (fun x => actualVoronoiWeight a s x*physicalMassDensity u x) volume := by
  apply ((physical_mass_integrable u hu hc).const_mul (∑ i,(s i)⁻¹^2)).mono'
  · apply Measurable.aestronglyMeasurable
    exact (actual_voronoi_weight_measurable a s).mul (hu.norm.pow 2).measurable
  · apply Eventually.of_forall
    intro x
    have hρ : 0 ≤ physicalMassDensity u x := sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (voronoi_weight_nonneg a s x) hρ)]
    exact mul_le_mul_of_nonneg_right (actual_voronoi_weight_global_bound a s hs x) (sq_nonneg _)

theorem physical_nearest_integrated_localization {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (H : ℝ) (hH : 0≤H)
    (hOne : OneCenterHardy E H) :
    Integrable (fun x => nearestAnchorWeight a x*physicalMassDensity u x) volume ∧
    (∫ x,nearestAnchorWeight a x*physicalMassDensity u x) ≤
      8*H*(∫ x,physicalKineticDensity u x) +
      (128*H+4)*(∫ x,actualVoronoiWeight a (anchorScale a) x*physicalMassDensity u x) := by
  classical
  let W := actualVoronoiWeight a (anchorScale a)
  let ρ := physicalMassDensity u
  let B := fun x => W x*ρ x
  let K := ∫ x,physicalKineticDensity u x
  let M := ∫ x,B x
  have hmix : Integrable B volume :=
    physical_voronoi_mixed_integrable a (anchorScale a)
      (fun i => div_pos (nearestSeparation_pos a ha i) (by norm_num)) u hu.continuous hc
  have hK : Integrable (physicalKineticDensity u) volume := physical_kinetic_integrable u hu hc
  have hLoc : ∀ i, ContDiff ℝ 1 (localizedProbe a u i) := localized_probe_contDiff a u hu
  have hCpt : ∀ i, HasCompactSupport (localizedProbe a u i) := localized_probe_compactSupport a ha u hu
  have hKi : ∀ i, Integrable (physicalKineticDensity (localizedProbe a u i)) volume :=
    fun i => physical_kinetic_integrable _ (hLoc i) (hCpt i)
  have hI1 : ∀ i, Integrable (oneCenterMass a u i) volume := fun i =>
    (hOne (a i) _ (hLoc i) (hCpt i)).1
  have hOneBound : ∀ i, (∫ x,oneCenterMass a u i x) ≤
      H*(∫ x,physicalKineticDensity (localizedProbe a u i) x) := fun i =>
    (hOne (a i) _ (hLoc i) (hCpt i)).2
  have hS1 := integrable_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ => hI1 i)
  have hS2 := integrable_finset_sum (Finset.univ : Finset (Fin n)) (fun i _ => hKi i)
  have hInear : Integrable (fun x => nearestAnchorWeight a x*ρ x) volume := by
    apply ((hS1.const_mul 4).add (hmix.const_mul 4)).mono'
    · exact ((nearest_anchor_weight_measurable a).mul (hu.continuous.norm.pow 2).measurable).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      have hρ : 0 ≤ ρ x := sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (nearest_anchor_weight_nonneg a x) hρ)]
      simpa only [B,W,ρ,Pi.add_apply,mul_assoc] using nearest_mass_cutoff_pointwise a ha u x
  refine ⟨hInear,?_⟩
  have hKsum := integral_mono hS2 ((hK.const_mul 2).add (hmix.const_mul 32)) (fun x => by
    simpa only [B,W,ρ,mul_assoc] using localized_kinetic_sum_pointwise a ha u hu x)
  change (∫ x,∑ i,physicalKineticDensity (localizedProbe a u i) x) ≤ (∫ x,2*physicalKineticDensity u x+32*B x) at hKsum
  rw [integral_finset_sum _ (fun i _ => hKi i),
    integral_add (hK.const_mul 2) (hmix.const_mul 32),
    integral_const_mul,integral_const_mul] at hKsum
  have hNearSum := integral_mono hInear ((hS1.const_mul 4).add (hmix.const_mul 4)) (fun x => by
    simpa only [B,W,ρ,mul_assoc] using nearest_mass_cutoff_pointwise a ha u x)
  change (∫ x,nearestAnchorWeight a x*ρ x) ≤ (∫ x,4*(∑ i,oneCenterMass a u i x)+4*B x) at hNearSum
  rw [integral_add (hS1.const_mul 4) (hmix.const_mul 4),
    integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _ => hI1 i)] at hNearSum
  have hSumHardy := Finset.sum_le_sum (fun i (_:i ∈ (Finset.univ : Finset (Fin n))) => hOneBound i)
  rw [← Finset.mul_sum] at hSumHardy
  change _ ≤ 2*K+32*M at hKsum
  change _ ≤ 4*(∑ i,∫ x,oneCenterMass a u i x)+4*M at hNearSum
  calc
    _ ≤ 4*(∑ i,∫ x,oneCenterMass a u i x)+4*M := hNearSum
    _ ≤ 4*(H*(∑ i,∫ x,physicalKineticDensity (localizedProbe a u i) x))+4*M := by linarith
    _ ≤ 4*(H*(2*K+32*M))+4*M := by
      have hh := mul_le_mul_of_nonneg_left hKsum hH
      linarith
    _ = 8*H*K+(128*H+4)*M := by ring

/-- Actual cutoff estimate, now no nearest-anchor Hardy cutoff assumption.
T is any physical kinetic energy dominating the operator-norm kinetic
integral (in particular the usual Hilbert-Schmidt kinetic form). -/
theorem physical_nearest_Hardy_cutoff {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (H b T : ℝ)
    (hH : 0<H) (hb : 0≤b) (hbSmall : b≤1/(16*H))
    (hOne : OneCenterHardy E H) (hT : (∫ x,physicalKineticDensity u x) ≤ T) :
    (1/2:ℝ)*T-(128*H+4)*b*(∫ x,actualVoronoiWeight a (anchorScale a) x*physicalMassDensity u x)
    ≤ T-b*(∫ x,nearestAnchorWeight a x*physicalMassDensity u x) := by
  have h := (physical_nearest_integrated_localization a ha u hu hc H hH.le hOne).2
  have hSmall : b*(8*H) ≤ 1/2 := by
    have hb' := (le_div_iff₀ (show 0<16*H by positivity)).mp hbSmall
    nlinarith only [hb']
  have h0 : 0 ≤ T := (integral_nonneg (fun x => sq_nonneg _)).trans hT
  have h1 := mul_le_mul_of_nonneg_left h hb
  have h2 := mul_le_mul_of_nonneg_left hT (show 0≤b*(8*H) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hSmall h0
  linarith only [h1,h2,h3]

/-- Physical smooth compactly supported conditional probe theorem, with
actual nearest-anchor weight, true density, and both cap and cutoff
derived. The standard one-centre Hardy and spin-sensitive kinetic LT
inequality are now the separate remaining analytical inputs. -/
theorem physical_conditional_probe_from_oneCenter_and_LT {n : ℕ} [Nontrivial (Fin n)]
    (a : Fin n → PhysSpace) (ha : Function.Injective a) (u : PhysSpace → E)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (H K q b T : ℝ) (hH : 0<H) (hK : 0<K) (hq : 0<q) (hb : 0≤b)
    (hbSmall : b≤1/(16*H)) (hOne : OneCenterHardy E H)
    (hT : (∫ x,physicalKineticDensity u x) ≤ T)
    (hLT : (K/q^(2/3:ℝ))*(∫ x,physicalMassDensity u x^(5/3:ℝ)) ≤ T) :
    b*(∫ x,nearestAnchorWeight a x*physicalMassDensity u x) -
      (conditionalCapConstant K (128*H+4)*physicalCapConstant)*q*b^(5/2:ℝ)*
       (∑ i,(nearestSeparation a i)⁻¹^2) ≤ T := by
  apply actual_conditional_probe_from_voronoi_and_LT a ha (physicalMassDensity u)
    K q (128*H+4) b T _ hK hq (by positivity) hb
  · exact fun x => sq_nonneg _
  · exact physical_mass_LiebThirring_integrable u hu.continuous hc
  · exact physical_voronoi_mixed_integrable a (anchorScale a)
      (fun i => div_pos (nearestSeparation_pos a ha i) (by norm_num)) u hu.continuous hc
  · exact physical_nearest_Hardy_cutoff a ha u hu hc H b T hH hb hbSmall hOne hT
  · exact hLT

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.physical_mass_integrable
#print axioms NeutralFrohlichGram.physical_kinetic_integrable
#print axioms NeutralFrohlichGram.physical_mass_LiebThirring_integrable
#print axioms NeutralFrohlichGram.actual_voronoi_weight_measurable
#print axioms NeutralFrohlichGram.nearest_anchor_weight_measurable
#print axioms NeutralFrohlichGram.actual_voronoi_weight_global_bound
#print axioms NeutralFrohlichGram.physical_voronoi_mixed_integrable
#print axioms NeutralFrohlichGram.physical_nearest_integrated_localization
#print axioms NeutralFrohlichGram.physical_nearest_Hardy_cutoff
#print axioms NeutralFrohlichGram.physical_conditional_probe_from_oneCenter_and_LT
