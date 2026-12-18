import ReuleauxCongruence
namespace TruncatedCircumradius
open Set Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem planar_constantWidth_minimizer_iff
    (h₂ : Module.finrank ℝ V=2) {Ω : Set V} (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    {D : ℝ} (hD : 0<D) (hw : ConstantWidth (closure Ω) D) :
    spectralPrincipal Ω = diameterEigenMinimum V D ↔
      ∃ a b c : V, ‖b-a‖=D ∧ ‖c-a‖=D ∧ ‖b-c‖=D ∧ Ω=interior (threeDisks a b c D) := by
  constructor
  · intro h
    obtain ⟨a,b,c,hab,hac,hbc,H⟩ :=
      planar_constantWidth_minimizer_is_reuleaux h₂ ho hc hne hb hD hw h
    refine ⟨a,b,c,hab,hac,hbc,?_⟩
    rw [← H,hc.interior_closure_eq_interior_of_nonempty_interior (by simpa [ho.interior_eq]),
      ho.interior_eq]
  · rintro ⟨a,b,c,hab,hac,hbc,rfl⟩
    exact (reuleaux_open_is_minimizer h₂ hD hab hac hbc).2.2.2.2.2.2.2

theorem planar_reuleaux_unique_up_to_congruence
    (h₂ : Module.finrank ℝ V=2) {Ω Ω' : Set V} {D : ℝ} (hD : 0<D)
    (h : IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      ConstantWidth (closure Ω) D ∧ spectralPrincipal Ω = diameterEigenMinimum V D)
    (h' : IsOpen Ω' ∧ Convex ℝ Ω' ∧ Ω'.Nonempty ∧ Bornology.IsBounded Ω' ∧
      ConstantWidth (closure Ω') D ∧ spectralPrincipal Ω' = diameterEigenMinimum V D) :
    ∃ E : V ≃ᵃⁱ[ℝ] V, E '' Ω = Ω' := by
  obtain ⟨ho,hc,hn,hb,hw,hm⟩ := h
  obtain ⟨ho',hc',hn',hb',hw',hm'⟩ := h'
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ :=
    (planar_constantWidth_minimizer_iff h₂ ho hc hn hb hD hw).1 hm
  obtain ⟨a',b',c',hab',hac',hbc',rfl⟩ :=
    (planar_constantWidth_minimizer_iff h₂ ho' hc' hn' hb' hD hw').1 hm'
  obtain ⟨E,ha,hb,hc⟩ := equilateral_affine_isometry h₂ hD hab hac hbc hab' hac' hbc'
  refine ⟨E,?_⟩
  calc
    E '' interior (threeDisks a b c D) = interior (E '' threeDisks a b c D) :=
      E.toHomeomorph.image_interior _
    _ = interior (threeDisks a' b' c' D) := by rw [map_threeDisks ha hb hc]

end
end TruncatedCircumradius
