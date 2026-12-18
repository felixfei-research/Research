import CircleInfima

open Real Set Function
open scoped ContDiff ENNReal
noncomputable section
namespace VirasoroCircleLift
open VirasoroDistance (SmoothLift)

/-- The actual circle map is a positive diffeomorphism in the smooth structure
tested by the standard angular covering of the embedded unit circle. -/
def EmbeddedCircleDiffeo (f : Circle → Circle) : Prop :=
  ∃ g : Circle → Circle,
    SmoothCircleFamily (fun _ : ℝ => f) (fun _ : ℝ => g)

theorem embedded_circle_diffeo_has_lift {f : Circle → Circle} (hf : EmbeddedCircleDiffeo f) :
    ∃ A : SmoothLift, projectedMap A = f := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨a,b,ha,hb,hL,hR,hp,hf,hg,hd⟩ := (actual_circle_smooth_family_iff_lifts _ _).mp hg
  let A : SmoothLift := {
    f := fun x => a (0,x), inv := fun x => b (0,x)
    leftInv := hL 0, rightInv := hR 0
    smooth := ha.comp (contDiff_const.prodMk contDiff_id)
    smoothInv := hb.comp (contDiff_const.prodMk contDiff_id)
    jacPos := fun x => by rw [(spacePartial_hasDerivAt ha 0 x).deriv]; exact hd 0 x
    equivariant := hp 0 }
  refine ⟨A,?_⟩
  funext z
  unfold projectedMap
  change Circle.exp (a (0,Complex.arg (z:ℂ))) = f z
  rw [hf 0,Circle.exp_arg]

/-- Equality of the independently defined intrinsic finite-piece smooth
Bott and base length infima, for genuine maps of the embedded unit circle.
No Fréchet mapping-space notion of smoothness is used. -/
theorem actual_embedded_circle_bott_distance (s : ℝ) (f g : Circle → Circle)
    (a b : ℝ) (hf : EmbeddedCircleDiffeo f) (hg : EmbeddedCircleDiffeo g)
    (hs₀ : 0≤s) (hs : s<3/2) :
    intrinsicBottDistance s (f,a) (g,b) = intrinsicBaseDistance s f g := by
  obtain ⟨A,rfl⟩ := embedded_circle_diffeo_has_lift hf
  obtain ⟨B,rfl⟩ := embedded_circle_diffeo_has_lift hg
  exact actual_intrinsic_smooth_circle_distance_equality s A B a b hs₀ hs

#print axioms embedded_circle_diffeo_has_lift
#print axioms actual_embedded_circle_bott_distance
end VirasoroCircleLift
