import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
Algebraic gauge reconstruction in the EHZ planar-reduction argument.
The dominating functional is supplied by algebraic Hahn–Banach for the
actual gauge, not by replacing the ambient Euclidean norm. A Lagrangian
containing its symplectic dual over the submitted orthogonal complement
is constructed by extension to a maximal isotropic subspace. The resulting
maximum reconstruction is literal and attained over Lagrangian choices.
-/

noncomputable section
open Set
open LinearMap (BilinForm)

namespace EHZQuarterTurn
section Reconstruction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A symplectic gauge term as a Hahn–Banach supremum with a genuine
norming linear form, obtained by extending from its actual line. -/
theorem exists_linear_gauge_norming_at (g : E → ℝ)
    (hNN : ∀ x, 0 ≤ g x) (hHom : ∀ (r : ℝ) x, g (r • x) = |r| * g x)
    (hSub : ∀ x y, g (x + y) ≤ g x + g y) (w : E) :
    ∃ f : E →ₗ[ℝ] ℝ, f w = g w ∧ ∀ x, f x ≤ g x := by
  by_cases hz : w = 0
  · have hg0 : g 0 = 0 := by
      simpa only [zero_smul, abs_zero, zero_mul] using hHom 0 (0 : E)
    refine ⟨0, ?_, ?_⟩
    · simpa only [hz, LinearMap.zero_apply, hg0]
    · intro x
      exact hNN x
  · let hSpan : ∀ c : ℝ, c • w = 0 → c • g w = 0 := fun c h =>
      (smul_eq_zero.mp h).elim (fun hc => by rw [hc, zero_smul]) (fun hw => absurd hw hz)
    let p : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' w (g w) hSpan
    have hp (u : p.domain) : p u ≤ g u := by
      have hu : (u : E) ∈ (ℝ ∙ w : Submodule ℝ E) := u.property
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hu
      have hmem : r • w ∈ p.domain := hr.symm ▸ u.property
      have hEq : u = ⟨r • w, hmem⟩ := Subtype.ext hr.symm
      rw [hEq]
      change p ⟨r • w, hmem⟩ ≤ g (r • w)
      have hVal : p ⟨r • w, hmem⟩ = r * g w := by
        simpa only [smul_eq_mul] using
          (LinearPMap.mkSpanSingleton'_apply w (g w) hSpan r hmem)
      rw [hVal, hHom]
      exact mul_le_mul_of_nonneg_right (le_abs_self r) (hNN w)
    obtain ⟨f, hfp, hfg⟩ := exists_extension_of_le_sublinear p g
      (fun c hc x => by rw [hHom, abs_of_pos hc]) hSub hp
    refine ⟨f, ?_, hfg⟩
    let w₀ : p.domain := ⟨w, Submodule.mem_span_singleton_self w⟩
    exact (hfp w₀).trans (LinearPMap.mkSpanSingleton'_apply_self w (g w) hSpan w₀.property)

/-- Literal isotropy for the two arguments of the actual alternating
symplectic bilinear form. -/
def GaugeIsotropic (B : BilinForm ℝ E) (V : Submodule ℝ E) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, B x y = 0

private theorem gaugeIsotropic_span_singleton (B : BilinForm ℝ E) (hB : B.IsAlt) (x : E) :
    GaugeIsotropic B (ℝ ∙ x) := by
  intro u hu v hv
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB.self_eq_zero,
    mul_zero]

/-- Every isotropic subspace extends to one equal to its symplectic orthogonal.
The upper bound for a chain is its directed supremum. An orthogonal vector
not already present can be added while keeping the subspace isotropic. -/
theorem gauge_exists_lagrangian_extending (B : BilinForm ℝ E) (hB : B.IsAlt)
    (U : Submodule ℝ E) (hU : GaugeIsotropic B U) :
    ∃ V : Submodule ℝ E, U ≤ V ∧ V = B.orthogonal V := by
  classical
  let I : Set (Submodule ℝ E) := {V | GaugeIsotropic B V}
  have hChain : ∀ c ⊆ I, IsChain (· ≤ ·) c →
      ∀ y ∈ c, ∃ ub ∈ I, ∀ z ∈ c, z ≤ ub := by
    intro c hc ch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    change GaugeIsotropic B (sSup c)
    intro x hx z hz
    obtain ⟨V, hVc, hxV⟩ := (Submodule.mem_sSup_of_directed hne ch.directedOn).mp hx
    obtain ⟨W, hWc, hzW⟩ := (Submodule.mem_sSup_of_directed hne ch.directedOn).mp hz
    obtain ⟨L, hLc, hVL, hWL⟩ := ch.directedOn V hVc W hWc
    exact hc hLc x (hVL hxV) z (hWL hzW)
  obtain ⟨V, hUV, hV⟩ := zorn_le_nonempty₀ I hChain U hU
  have hIso : GaugeIsotropic B V := hV.1
  refine ⟨V, hUV, le_antisymm ?_ ?_⟩
  · intro x hx y hy
    exact hIso y hy x hx
  · intro x hx
    let W : Submodule ℝ E := V ⊔ ℝ ∙ x
    have hW : W ∈ I := by
      change GaugeIsotropic B (V ⊔ ℝ ∙ x)
      intro u hu v hv
      rcases Submodule.mem_sup.mp hu with ⟨u₀, hu₀, u₁, hu₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨v₀, hv₀, v₁, hv₁, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
      have huX : B u₀ x = 0 := hx u₀ hu₀
      have hvX : B v₀ x = 0 := hx v₀ hv₀
      have hXv : B x v₀ = 0 := by
        have h := hB.neg_eq v₀ x
        rw [hvX, neg_zero] at h
        exact h.symm
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hIso u₀ hu₀ v₀ hv₀,
        huX, hXv, hB.self_eq_zero, mul_zero, add_zero]
    have hWV : W ≤ V := hV.2 hW le_sup_left
    have hxW : x ∈ W := by
      have hxSpan : x ∈ (ℝ ∙ x : Submodule ℝ E) :=
        Submodule.mem_span_singleton_self x
      have hSpanW : (ℝ ∙ x : Submodule ℝ E) ≤ W := by
        change (ℝ ∙ x : Submodule ℝ E) ≤ V ⊔ ℝ ∙ x
        exact le_sup_right
      exact hSpanW hxSpan
    exact hWV hxW

/-- The exact infimum that computes the quotient gauge on the slice by V. -/
def lagrangianReducedGauge (g : E → ℝ) {F : Submodule ℝ E} (V : Submodule ℝ F)
    (w : E) : ℝ :=
  sInf (Set.range (fun v : V => g (w + (((v : F) : E)))))

/-- Exact reconstruction (in maximum form) over all Lagrangian subspaces
of a supplied nondegenerate restricted symplectic complement F. No
particular quotient lift or choice common to multiple w is assumed. -/
theorem gauge_reconstruction_over_lagrangian_reductions [FiniteDimensional ℝ E]
    (B : BilinForm ℝ E) (hB : B.IsAlt)
    (F : Submodule ℝ E) (hF : (B.restrict F).Nondegenerate)
    (g : E → ℝ) (hNN : ∀ x, 0 ≤ g x)
    (hHom : ∀ (r : ℝ) x, g (r • x) = |r| * g x)
    (hSub : ∀ x y, g (x + y) ≤ g x + g y) (w : E) :
    IsGreatest {z : ℝ | ∃ V : Submodule ℝ F, V = (B.restrict F).orthogonal V ∧
      z = lagrangianReducedGauge g V w} (g w) := by
  classical
  let fvals (V : Submodule ℝ F) : Set ℝ := Set.range (fun v : V => g (w + (((v : F) : E))))
  have hIn (V : Submodule ℝ F) : g w ∈ fvals V := by
    refine ⟨(0 : V), ?_⟩
    simp
  have hb (V : Submodule ℝ F) : BddBelow (fvals V) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hNN _
  have hLe (V : Submodule ℝ F) : lagrangianReducedGauge g V w ≤ g w :=
    csInf_le (hb V) (hIn V)
  obtain ⟨f, hw, hf⟩ := exists_linear_gauge_norming_at g hNN hHom hSub w
  let L : Module.Dual ℝ F := f.comp F.subtype
  let a : F := ((B.restrict F).toDual hF).symm L
  have ha (v : F) : (B.restrict F) a v = f (v : E) :=
    LinearMap.BilinForm.apply_toDual_symm_apply L v
  have hAltF : (B.restrict F).IsAlt := fun v => hB.self_eq_zero (v : E)
  obtain ⟨V, haV, hV⟩ := gauge_exists_lagrangian_extending (B.restrict F) hAltF (ℝ ∙ a)
    (gaugeIsotropic_span_singleton _ hAltF a)
  have ham : a ∈ V := haV (Submodule.mem_span_singleton_self a)
  have hv0 (v : V) : f (((v : F) : E)) = 0 := by
    have hvOrtho : (v : F) ∈ (B.restrict F).orthogonal V := by
      rw [← hV]
      exact v.property
    exact (ha v).symm.trans (hvOrtho a ham)
  have hGe : g w ≤ lagrangianReducedGauge g V w := by
    change g w ≤ sInf (fvals V)
    refine le_csInf ⟨g w, hIn V⟩ ?_
    rintro _ ⟨v, rfl⟩
    have h := hf (w + (((v : F) : E)))
    rw [map_add, hw, hv0 v, add_zero] at h
    exact h
  refine ⟨⟨V, hV, le_antisymm hGe (hLe V)⟩, ?_⟩
  rintro _ ⟨W, _, rfl⟩
  exact hLe W

end Reconstruction
end EHZQuarterTurn

#print axioms EHZQuarterTurn.exists_linear_gauge_norming_at
#print axioms EHZQuarterTurn.gauge_exists_lagrangian_extending
#print axioms EHZQuarterTurn.gauge_reconstruction_over_lagrangian_reductions
