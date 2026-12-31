import SemidiskEssentialSupremum
import SemidiskSobolevNormalTrace
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2400000

def firstJ1Root:ℝ:=Classical.choose exists_first_positive_j1_zero

theorem firstJ1Root_spec:0<firstJ1Root ∧ j1 firstJ1Root=0 ∧
    ∀ r∈Ioo 0 firstJ1Root,0<j1 r:=Classical.choose_spec exists_first_positive_j1_zero

def sharpSemidiskConstant:ℝ:=1/(Real.sqrt Real.pi*firstJ1Root*|j0 firstJ1Root|)

theorem sharpSemidiskConstant_pos:0<sharpSemidiskConstant:=by
  unfold sharpSemidiskConstant
  exact one_div_pos.mpr (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) firstJ1Root_spec.1)
    (abs_pos.mpr (j0_nonzero_at_firstRoot firstJ1Root_spec.1 firstJ1Root_spec.2.1 firstJ1Root_spec.2.2)))

def IsSemidisk (Ω:Set Point):Prop :=
  ∃ R>0,∃ o:Point,∃ n∈UnitNormals,Ω=spatialToLocal o n ⁻¹' domain R

theorem actual_semidisk_midpoint {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hN:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u)
    {R:ℝ} (hR:0<R) (o n:Point) (hn:n∈UnitNormals) (hΩ:Ω=spatialToLocal o n ⁻¹' domain R):
    let k:=Real.sqrt (firstLambda Ω)
    Tendsto (fun t:ℝ=>interiorRep u (o+t•n)/t) (𝓝[>] 0)
      (𝓝 (k/(2*normFactor k firstJ1Root))) := by
  let j:=firstJ1Root
  let k:=j/R
  have hj:0<j:=firstJ1Root_spec.1
  have hk:0<k:=div_pos hj hR
  have hz:j1 j=0:=firstJ1Root_spec.2.1
  have hFirst:∀ r∈Ioo 0 j,0<j1 r:=firstJ1Root_spec.2.2
  have hEq:j/k=R:=by dsimp [k];field_simp
  have hΩ':Ω=spatialToLocal o n ⁻¹' domain (j/k):=hEq.symm ▸ hΩ
  have hΛ:k^2=firstLambda Ω:=le_antisymm (actual_rigid_firstLambda_lower ho hb hN o n hn hk hFirst hΩ')
    (actual_rigid_firstLambda_upper ho hN o n hn hk hj hz hFirst hΩ')
  have hK:Real.sqrt (firstLambda Ω)=k:=by rw [←hΛ,Real.sqrt_sq hk.le]
  dsimp only
  rw [hK,actual_rigid_ground_rep ho hb hN hconv u hu o n hn hk hj hz hFirst hΩ']
  have H:=model_flat_ratio_limit hk hj hz hFirst (x:=0) (by simpa using div_pos hj hk)
  rw [diameterFlux_at_midpoint] at H
  refine H.congr ?_
  intro t
  have he:localToSpatial o n (0,t)=o+t•n:=by
    rw [localToSpatial_normal_axis o n 0 t]
    simp [localToSpatial]
  rw [←he]
  simp only [rigidMode,to_from_spatial_inverse o n (0,t) hn]

/-- Complete original theorem, with the literal L∞ norm of the physical
Sobolev normal trace on the Euclidean Hausdorff boundary, normalized by the
actual first Dirichlet eigenvalue. -/
theorem original_semidisk_peak_heat_flux {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hN:Ω.Nonempty) (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u):
    let σ:=euclideanBoundaryMeasure Ω
    let g:=actualNormalFlux ho hb hN hconv u hu
    IsInwardSobolevTrace u g ∧ (∀ᵐ p ∂σ,0≤g p) ∧
    (((eLpNorm g ⊤ σ).toReal)/(firstLambda Ω)≤sharpSemidiskConstant) ∧
    (((eLpNorm g ⊤ σ).toReal)/(firstLambda Ω)=sharpSemidiskConstant ↔ IsSemidisk Ω) := by
  let σ:=euclideanBoundaryMeasure Ω
  let g:=actualNormalFlux ho hb hN hconv u hu
  let j:=firstJ1Root
  let k:=Real.sqrt (firstLambda Ω)
  have hΛ:0<firstLambda Ω:=firstLambda_positive ho hb hN
  have hk:0<k:=Real.sqrt_pos.mpr hΛ
  have hK:k^2=firstLambda Ω:=Real.sq_sqrt hΛ.le
  have hj:0<j:=firstJ1Root_spec.1
  have hz:j1 j=0:=firstJ1Root_spec.2.1
  have hFirst:∀ r∈Ioo 0 j,0<j1 r:=firstJ1Root_spec.2.2
  obtain ⟨hBound,hRigid⟩:=actual_sharp_semidisk_forward ho hb hN hconv u hu hk hj hK hz hFirst
  have hG:∀ p,0≤g p:=(actualNormalFlux_spec ho hb hN hconv u hu).2.1
  have hG':∀ᵐ p ∂σ,0≤g p/k^2:=ae_of_all _ (fun p=>div_nonneg (hG p) (sq_nonneg _))
  have hC:∀ᵐ p ∂σ,g p/k^2≤sharpSemidiskConstant:=hBound
  have hNrm:((eLpNorm g ⊤ σ).toReal)/(firstLambda Ω)=(eLpNormEssSup (fun p=>g p/k^2) σ).toReal:=by
    rw [actual_flux_norm_div (sq_pos_of_pos hk),hK]
  have hLE:=nonneg_essentialSup_le hG' hC
  have hNrmLE:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hLE
  rw [ENNReal.toReal_ofReal sharpSemidiskConstant_pos.le] at hNrmLE
  refine ⟨actual_sobolev_normal_trace ho hb hN hconv u hu,ae_of_all _ hG,hNrm ▸ hNrmLE,?_⟩
  rw [hNrm,positive_cap_essentialSup_iff sharpSemidiskConstant_pos hG' hC]
  constructor
  · intro H
    obtain ⟨o,ho',n,hn,hΩ⟩:=hRigid H
    exact ⟨j/k,div_pos hj hk,o,n,hn,hΩ⟩
  · rintro ⟨R,hR,o,n,hn,hΩ⟩
    let k':=j/R
    have hk':0<k':=div_pos hj hR
    have he:j/k'=R:=by dsimp [k'];field_simp
    have hΩ':Ω=spatialToLocal o n ⁻¹' domain (j/k'):=he.symm ▸ hΩ
    have hΛ':k'^2=firstLambda Ω:=le_antisymm (actual_rigid_firstLambda_lower ho hb hN o n hn hk' hFirst hΩ')
      (actual_rigid_firstLambda_upper ho hN o n hn hk' hj hz hFirst hΩ')
    have hKK:k'=k:=(sq_eq_sq₀ hk'.le hk.le).mp (hΛ'.trans hK.symm)
    have H:=actual_rigid_sharp_attainment ho hb hN hconv u hu o n hn hk' hj hz hFirst hΩ'
    rwa [hKK] at H

theorem original_semidisk_ground_exists_unique {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hN:Ω.Nonempty) (hconv:Convex ℝ Ω):
    ∃! u:H10 Ω,WeakGround u := by
  obtain ⟨u,hu⟩:=weakGround_exists ho hb hN
  exact ⟨u,hu,fun v hv=>weakGround_unique ho hb hN hconv v u hv hu⟩

#print axioms firstJ1Root_spec
#print axioms sharpSemidiskConstant_pos
#print axioms actual_semidisk_midpoint
#print axioms original_semidisk_peak_heat_flux
#print axioms original_semidisk_ground_exists_unique
end SemidiskPhysical
