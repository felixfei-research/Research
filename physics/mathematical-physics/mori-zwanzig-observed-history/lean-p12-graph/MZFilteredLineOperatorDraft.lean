import MZFilteredCausalBoundedDraft

open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix.Norms.Elementwise
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

def filteredLineMap
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v)
    (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)

    (f : L2) : L2 :=
  (filtered_l2_response_exists (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ f).choose

theorem filteredLineMap_ae 
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v)
    (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)
    (f : L2) :
    ∀ᵐ ξ : ℝ ∂volume,
      (MZVectorLine.FourierL2 (filteredLineMap (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ f)) ξ =
        (filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          ((MZVectorLine.FourierL2 f) ξ) :=
  (filtered_l2_response_exists (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ f).choose_spec

theorem filteredLineMap_unique 
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v)
    (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)
    (f p : L2)
    (hp : ∀ᵐ ξ : ℝ ∂volume, (MZVectorLine.FourierL2 p) ξ =
      (filteredMatrix (actualG U J (linePoint a ξ)) (linePoint a ξ) ρ).toEuclideanLin
          ((MZVectorLine.FourierL2 f) ξ)) :
    p=filteredLineMap (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ f := by
  apply (MZVectorLine.FourierL2 (I:=I)).injective
  apply Lp.ext
  filter_upwards [hp, filteredLineMap_ae (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ f] with ξ h1 h2
  exact h1.trans h2.symm

set_option maxHeartbeats 500000 in
theorem filteredLineMap_lipschitz 
    (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hU : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hUc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hUs : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (hU0 : ∀ v,U 0 v=v)
    (a ρ : ℝ) (ha : 0<a) (hρ : 0<ρ)
    :
    LipschitzWith ⟨1/ρ, by positivity⟩ (filteredLineMap (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  let A : L2 → L2 := filteredLineMap (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ
  let L := MZVectorLine.FourierL2 (I:=I)
  change dist (A f) (A g)≤(1/ρ)*dist f g
  rw [dist_eq_norm,dist_eq_norm,← L.norm_map (A f-A g), ← L.norm_map (f-g)]
  have hbound : ‖L (A f-A g)‖ ≤ ‖(1/ρ:ℝ) • L (f-g)‖ := by
    rw [L.map_sub,L.map_sub]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (L (A f)) (L (A g)), Lp.coeFn_sub (L f) (L g),
      Lp.coeFn_smul (1/ρ:ℝ) (L f-L g),filteredLineMap_ae (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ f,
      filteredLineMap_ae (I:=I) (H:=H) U J hU hUc hUs hU0 a ρ ha hρ g] with ξ h1 h2 h3 h4 h5
    simp only [Pi.sub_apply,Pi.smul_apply] at h1 h2 h3
    change (L (A f)) ξ = _ at h4
    change (L (A g)) ξ = _ at h5
    rw [h1,h3,h2,h4,h5,← map_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0≤1/ρ)]
    exact filtered_action_bound U J hU hUc hUs hU0 (linePoint a ξ) (by simpa) ρ hρ _
  simpa only [norm_smul,Real.norm_of_nonneg (by positivity : 0≤1/ρ)] using hbound

#print axioms filteredLineMap_lipschitz
end MZResidue
