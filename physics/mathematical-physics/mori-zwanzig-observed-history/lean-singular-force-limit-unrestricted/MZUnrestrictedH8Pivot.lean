import MZUnrestrictedH8Actual

open Set Filter MeasureTheory MZResidue
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace MZFeedbackUnrestricted
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Both actual (H.8) limits plus their identification against every original
adjoint-graph test. The compression closure is assumed to generate S as in the
original corollary; the feedback family is constructed, not supplied. -/
theorem h8_unrestricted_original_pivot_and_hidden_orbit
    (L : H→ₗ.[ℂ] H) (U : ℝ→H→L[ℂ] H) (K : Submodule ℂ H) [CompleteSpace K] [K.HasOrthogonalProjection]
    (hU : MZRawDyson.SemigroupOnPositive U) (hc : ∀ t≥0,∀ v, ‖U t v‖≤‖v‖)
    (hG : MZRawDyson.GeneratedBy L U)
    (hA : (MZYosida.rawCompression K L).IsClosable)
    (S : ℝ→K→L[ℂ] K) (hS : MZRawDyson.SemigroupOnPositive S)
    (hsg : MZRawDyson.GeneratedBy (MZYosida.rawCompression K L).closure S)
    (T : ℝ) (hT : 0<T) (g : K) :
    ∃ (F : ∀ a : Friction, UnrestrictedH8Feedback K U a) (q : Friction → ℝ →ᵇ H)
      (r : Friction → Lp (Kᗮ : Type _) 2 (volume : Measure ℝ)),
      (∀ a,∀ t≥0,q a t=((F a).S t g:H)) ∧
      (∀ a, OriginalFeedbackHistory U (J K) a.1 (g:H) 0 (r a : ℝ → (Kᗮ : Type _)) (q a)) ∧
      let B := singularEmbedding U hU hc
      let w := fun t=>(S t g:H)
      let f := singularForceCoordinate B w (g:H)
      let fρ := fun a : Friction => fun t => B ((J K) ((a.1:ℂ) •
        MZRaw.prim (r a:ℝ→(Kᗮ : Type _)) t))
      (∀ ε>0,∀ᶠ u : ℝ in atTop,∀ t∈Icc 0 T, ‖(F (datumFriction u)).S t g-S t g‖<ε) ∧
      (∀ ε>0,∀ᶠ u : ℝ in atTop,∀ t∈Icc 0 T, ‖fρ (datumFriction u) t-f t‖<ε) ∧
      (∀ t y z, (y,z)∈L.adjoint.graph →
        inner ℂ (f t) (y-z)=inner ℂ (MZRaw.prim w t) z-inner ℂ (w t-(g:H)) y) ∧
      (∀ y z, (y,z)∈L.adjoint.graph → ∀ ε>0,∀ᶠ u : ℝ in atTop,∀ t∈Icc 0 T,
        ‖inner ℂ (fρ (datumFriction u) t) (y-z) -
          (inner ℂ (MZRaw.prim w t) z-inner ℂ (w t-(g:H)) y)‖<ε) := by
  obtain ⟨F,q,r,hq,hr,hOrb,hLim⟩ :=
    h8_unrestricted_actual_hidden_and_singular_force_uniform L U K hU hc hG hA S hS hsg T hT g
  let B := singularEmbedding U hU hc
  let w := fun t=>(S t g:H)
  let f := singularForceCoordinate B w (g:H)
  have hTest (t y z) (hyz : (y,z)∈L.adjoint.graph) :
      inner ℂ (f t) (y-z)=inner ℂ (MZRaw.prim w t) z-inner ℂ (w t-(g:H)) y :=
    singular_extrapolation_on_original_adjoint_test L U hU hc hG w (g:H) t y z hyz
  refine ⟨F,q,r,hq,hr,hOrb,hLim,hTest,?_⟩
  dsimp only
  intro y z hyz ε hε
  let C := ‖y-z‖+1
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [hLim (ε/C) (div_pos hε hC)] with ρ hh t ht
  rw [← hTest t y z hyz,←inner_sub_left]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  have hd := hh t ht
  have hx : ‖y-z‖≤C := le_add_of_nonneg_right (by norm_num)
  exact ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hd hC)).trans_eq (div_mul_cancel₀ _ hC.ne')

#print axioms h8_unrestricted_original_pivot_and_hidden_orbit
end MZFeedbackUnrestricted
