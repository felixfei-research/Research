import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic

/-!
Polarity commutes with a Lagrangian reduction of the actual gauge unit
body. The reduced body consists of points with genuine unit lifts. The
extension used in the reverse inclusion starts on the submitted
subspace and is dominated by the ambient gauge itself.
-/

noncomputable section
open Set
open LinearMap (BilinForm)

namespace EHZQuarterTurn
section PolarReduction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One-sided symplectic polar, with the submitted alternating form in
the order appropriate for symplectic polarity. -/
def gaugeSymplecticPolar (B : BilinForm ℝ E) (X : Set E) : Set E :=
  {u | ∀ x ∈ X, B x u ≤ 1}

/-- The actual set reduction, not the projection of the entire body and
not a closure of an infimal quotient sublevel set. -/
def lagrangianReducedBody (W : Submodule ℝ E) {F : Submodule ℝ E}
    (V : Submodule ℝ F) (X : Set E) : Set W :=
  {w | ∃ v : V, (w : E) + (((v : F) : E)) ∈ X}

/-- The annihilator of the sum of a subspace and an embedded Lagrangian
of its symplectic orthogonal is exactly that embedded Lagrangian. -/
theorem polarReduction_sum_orthogonal (B : BilinForm ℝ E) (W : Submodule ℝ E)
    (V : Submodule ℝ (B.orthogonal W))
    (hV : V = (B.restrict (B.orthogonal W)).orthogonal V) :
    B.orthogonal (W ⊔ V.map (B.orthogonal W).subtype) = V.map (B.orthogonal W).subtype := by
  let F := B.orthogonal W
  let Vₑ : Submodule ℝ E := V.map F.subtype
  change B.orthogonal (W ⊔ Vₑ) = Vₑ
  ext z
  constructor
  · intro hz
    have hzW : z ∈ F := by
      intro w hw
      have hWJoin : W ≤ W ⊔ Vₑ := le_sup_left
      exact hz w (hWJoin hw)
    let zF : F := ⟨z, hzW⟩
    have hzF : zF ∈ (B.restrict F).orthogonal V := by
      intro v hv
      have hvE : (v : E) ∈ Vₑ := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
      have hVJoin : Vₑ ≤ W ⊔ Vₑ := le_sup_right
      exact hz (v : E) (hVJoin hvE)
    have hzV : zF ∈ V := by
      rw [hV]
      exact hzF
    exact Submodule.mem_map.mpr ⟨zF, hzV, rfl⟩
  · intro hz
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hz
    have hvOrth : v ∈ (B.restrict F).orthogonal V := by
      rw [← hV]
      exact hv
    intro u hu
    obtain ⟨w, hw, x, hx, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨xF, hxF, rfl⟩ := Submodule.mem_map.mp hx
    have h₁ : B w (v : E) = 0 := v.property w hw
    have h₂ : B (xF : E) (v : E) = 0 := hvOrth xF hxF
    change B (w + (xF : E)) (v : E) = 0
    rw [LinearMap.BilinForm.add_left, h₁, h₂, add_zero]

/-- Exact set-level polarity and reduction commute. The reverse inclusion
uses algebraic Hahn--Banach on `W ⊔ V` and produces a genuine polar lift,
without an attainment assumption on a quotient gauge. -/
theorem symplectic_polar_reduction_commutes_of_gauge_unit_body [FiniteDimensional ℝ E]
    (B : BilinForm ℝ E) (hAlt : B.IsAlt) (hB : B.Nondegenerate)
    (g : E → ℝ) (hNN : ∀ x, 0 ≤ g x) (hDef : ∀ x, g x = 0 → x = 0)
    (hHom : ∀ (r : ℝ) x, g (r • x) = |r| * g x)
    (hSub : ∀ x y, g (x + y) ≤ g x + g y)
    (W : Submodule ℝ E) (V : Submodule ℝ (B.orthogonal W))
    (hV : V = (B.restrict (B.orthogonal W)).orthogonal V) :
    lagrangianReducedBody W V (gaugeSymplecticPolar B {x | g x ≤ 1}) =
      gaugeSymplecticPolar (B.restrict W) (lagrangianReducedBody W V {x | g x ≤ 1}) := by
  let F := B.orthogonal W
  let Vₑ : Submodule ℝ E := V.map F.subtype
  let P : Submodule ℝ E := W ⊔ Vₑ
  let X : Set E := {x | g x ≤ 1}
  have hAnn : B.orthogonal P = Vₑ := polarReduction_sum_orthogonal B W V hV
  have hCross (w : W) (v : V) : B (w : E) (((v : F) : E)) = 0 :=
    (v : F).property (w : E) w.property
  have hFlip (v : V) (w : W) : B (((v : F) : E)) (w : E) = 0 := by
    have ha := hAlt.neg_eq (w : E) (((v : F) : E))
    rw [hCross w v, neg_zero] at ha
    exact ha.symm
  have hIso (v v' : V) : B (((v : F) : E)) (((v' : F) : E)) = 0 := by
    have hv' : (v' : F) ∈ (B.restrict F).orthogonal V := by
      rw [← hV]
      exact v'.property
    exact hv' (v : F) v.property
  change lagrangianReducedBody W V (gaugeSymplecticPolar B X) =
    gaugeSymplecticPolar (B.restrict W) (lagrangianReducedBody W V X)
  ext y
  constructor
  · intro hy
    obtain ⟨v, hv⟩ := hy
    intro x hx
    obtain ⟨w, hw⟩ := hx
    have hb : B ((x : E) + (((w : F) : E))) ((y : E) + (((v : F) : E))) ≤ 1 :=
      hv _ hw
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      hCross x v, hFlip w y, hIso w v, add_zero, zero_add] at hb
    exact hb
  · intro hy
    have hDomUnit (u : E) (hu : u ∈ P) (hg : g u ≤ 1) : B u (y : E) ≤ 1 := by
      obtain ⟨w, hw, a, ha, hsum⟩ := Submodule.mem_sup.mp hu
      obtain ⟨v, hv, hLift⟩ := Submodule.mem_map.mp ha
      let w₀ : W := ⟨w, hw⟩
      let v₀ : V := ⟨v, hv⟩
      have hsum₀ : (w₀ : E) + (((v₀ : F) : E)) = u := by
        change w + (v : E) = u
        have hLiftE : (v : E) = a := hLift
        exact (congrArg (fun e : E => w + e) hLiftE).trans hsum
      have hw₀ : w₀ ∈ lagrangianReducedBody W V X := by
        refine ⟨v₀, ?_⟩
        change g ((w₀ : E) + (((v₀ : F) : E))) ≤ 1
        rw [hsum₀]
        exact hg
      rw [← hsum₀, LinearMap.BilinForm.add_left, hFlip v₀ y, add_zero]
      exact hy w₀ hw₀
    let p : E →ₗ.[ℝ] ℝ := ⟨P, (B.flip (y : E)).comp P.subtype⟩
    have hp (u : p.domain) : p u ≤ g (u : E) := by
      change B (u : E) (y : E) ≤ g (u : E)
      by_cases hz : g (u : E) = 0
      · have he : (u : E) = 0 := hDef _ hz
        rw [he, LinearMap.BilinForm.zero_left]
        exact hNN _
      · have hpos : 0 < g (u : E) := lt_of_le_of_ne (hNN _) (fun h => hz h.symm)
        have hm : (g (u : E))⁻¹ • (u : E) ∈ P := P.smul_mem _ u.property
        have hunit : g ((g (u : E))⁻¹ • (u : E)) = 1 := by
          rw [hHom, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
        have hu := hDomUnit _ hm hunit.le
        rw [LinearMap.BilinForm.smul_left] at hu
        have h := mul_le_mul_of_nonneg_left hu hpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at h
        exact h
    obtain ⟨t, htP, ht⟩ := exists_extension_of_le_sublinear p g
      (fun c hc x => by rw [hHom, abs_of_pos hc]) hSub hp
    let z₀ := (B.toDual hB).symm t
    let z : E := -z₀
    have hzPair (u : E) : B u z = t u := by
      have h₀ : B z₀ u = t u := LinearMap.BilinForm.apply_toDual_symm_apply t u
      change B u (-z₀) = t u
      rw [LinearMap.BilinForm.neg_right]
      exact (hAlt.neg_eq u z₀).trans h₀
    have hzPol : z ∈ gaugeSymplecticPolar B X := by
      intro u hu
      exact (hzPair u).le.trans ((ht u).trans hu)
    have hzDiff : z - (y : E) ∈ B.orthogonal P := by
      intro u hu
      have h := htP ⟨u, hu⟩
      change t u = B u (y : E) at h
      change B u (z - (y : E)) = 0
      rw [LinearMap.BilinForm.sub_right, hzPair, h, sub_self]
    rw [hAnn] at hzDiff
    obtain ⟨v, hv, hLift⟩ := Submodule.mem_map.mp hzDiff
    let v₀ : V := ⟨v, hv⟩
    refine ⟨v₀, ?_⟩
    have he : (y : E) + (((v₀ : F) : E)) = z := by
      change (y : E) + (v : E) = z
      have hLiftE : (v : E) = z - (y : E) := hLift
      calc
        (y : E) + (v : E) = (y : E) + (z - (y : E)) :=
          congrArg (fun e : E => (y : E) + e) hLiftE
        _ = z := by abel
    rw [he]
    exact hzPol

end PolarReduction
end EHZQuarterTurn

#print axioms EHZQuarterTurn.polarReduction_sum_orthogonal
#print axioms EHZQuarterTurn.symplectic_polar_reduction_commutes_of_gauge_unit_body
