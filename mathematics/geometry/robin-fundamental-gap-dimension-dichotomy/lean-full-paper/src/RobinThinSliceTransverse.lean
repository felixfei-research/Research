import RobinCrossCutSmallRobin
import RobinRobinLowerScale
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open RobinThin
set_option maxHeartbeats 800000
def RobinFormLower {dim : ℕ} [Nontrivial (Point dim)] (K : CenteredRegion dim) (β L : ℝ) : Prop :=
  ∀ u : H1 K.region,L*‖H1Mass K.region u‖^2≤robinActualQ K β u
theorem thin_slice_uniform_form_pred (k : ℕ) :
    ∃ B C : ℝ,0<B ∧ 0≤C ∧ ∀ (D ε x : ℝ) (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (β : ℝ),
      0≤β→ε*β≤B→RobinFormLower (thinSliceCentered k D ε x hD hε hx) β
        ((β/ε)*RobinGap.ratio (k+2) (shape D x)-C*β^2) := by
  obtain ⟨B,C,hB,hC,H⟩:=cross_cut_uniform_form k
  refine ⟨B,C,hB,hC,?_⟩
  intro D ε x hD hε hx β hβ hβB
  let a:=shape D x
  let K:=crossCutCentered k a (shape_bounds hD hx.le).2
  let p:=RobinGap.ratio (k+2) a
  have H0 : RobinFormLower K (ε*β) ((ε*β)*p-C*(ε*β)^2) :=
    H a (shape_bounds hD hx.le).1 (shape_bounds hD hx.le).2 (ε*β) (mul_nonneg hε.le hβ) hβB
  have H' : RobinFormLower (scaledCentered K ε hε) β (ε⁻¹^2*((ε*β)*p-C*(ε*β)^2)) :=
    robin_lower_scale K ε hε (by omega) β _ H0
  have hp : ε⁻¹^2*((ε*β)*p-C*(ε*β)^2)=β/ε*p-C*β^2 := by field_simp <;> ring
  rw [hp] at H'
  have hK : thinSliceCentered k D ε x hD hε hx=scaledCentered K ε hε :=
    thin_slice_centered_scale k hD hε hx
  exact hK.symm ▸ H'
theorem thin_slice_uniform_form (k : ℕ) :
    ∃ B C : ℝ,0<B ∧ 0≤C ∧ ∀ (D ε x : ℝ) (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2) (β : ℝ),
      0≤β→ε*β≤B→∀ u : H1 (thinSliceCentered k D ε x hD hε hx).region,
      ((β/ε)*RobinGap.ratio (k+2) (shape D x)-C*β^2)*
        ‖H1Mass (thinSliceCentered k D ε x hD hε hx).region u‖^2≤
        robinActualQ (thinSliceCentered k D ε x hD hε hx) β u :=
  thin_slice_uniform_form_pred k
#print axioms thin_slice_uniform_form_pred
#print axioms thin_slice_uniform_form
end RobinFull
