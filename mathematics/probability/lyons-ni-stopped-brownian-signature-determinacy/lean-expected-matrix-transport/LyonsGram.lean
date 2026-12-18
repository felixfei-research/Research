import LyonsExpectation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace LyonsTransport
section
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y]

def pairedSpan (u : I → X) (v : I → Y) : Submodule ℂ (X × Y) :=
  Submodule.span ℂ (Set.range fun a => (u a,v a))
abbrev closedPair (u : I → X) (v : I → Y) := (pairedSpan u v).topologicalClosure

theorem paired_inner (u : I → X) (v : I → Y)
    (h : ∀ a b, ⟪u a,u b⟫_ℂ = ⟪v a,v b⟫_ℂ) {x y : X × Y}
    (hx : x ∈ pairedSpan u v) (hy : y ∈ pairedSpan u v) :
    ⟪x.1,y.1⟫_ℂ = ⟪x.2,y.2⟫_ℂ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,rfl⟩ := hy
      exact h a b
    | zero => simp
    | add x y _ _ hx hy => simp [inner_add_right,hx,hy]
    | smul c x _ hx => simp [inner_smul_right,hx]
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_left,hx,hy]
  | smul c x _ hx => simp [inner_smul_left,hx]

theorem closedPair_eq_norm (u : I → X) (v : I → Y)
    (h : ∀ a b, ⟪u a,u b⟫_ℂ = ⟪v a,v b⟫_ℂ) (x : closedPair u v) :
    ‖x.val.1‖ = ‖x.val.2‖ := by
  have hclosed : IsClosed {z : X × Y | ‖z.1‖ = ‖z.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  apply closure_minimal _ hclosed x.property
  intro z hz
  change ‖z.1‖ = ‖z.2‖
  -- use the real part of the self inner product before taking square roots
  have hh := paired_inner u v h hz hz
  have hn := congrArg Complex.re hh
  change RCLike.re (K:=ℂ) ⟪z.1,z.1⟫_ℂ = RCLike.re (K:=ℂ) ⟪z.2,z.2⟫_ℂ at hn
  simp only [inner_self_eq_norm_sq] at hn
  nlinarith [norm_nonneg z.1, norm_nonneg z.2]

end
section
variable {X Y I : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℂ X] [InnerProductSpace ℂ Y]
variable (u : I → X) (v : I → Y)
variable (h : ∀ a b, ⟪u a,u b⟫_ℂ = ⟪v a,v b⟫_ℂ)
include h

def pairFst : closedPair u v →ₗᵢ[ℂ] X where
  toLinearMap := (LinearMap.fst ℂ X Y).comp (closedPair u v).subtype
  norm_map' x := by
    change ‖x.val.1‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [← closedPair_eq_norm u v h x, max_self]

def pairSnd : closedPair u v →ₗᵢ[ℂ] Y where
  toLinearMap := (LinearMap.snd ℂ X Y).comp (closedPair u v).subtype
  norm_map' x := by
    change ‖x.val.2‖ = max ‖x.val.1‖ ‖x.val.2‖
    rw [closedPair_eq_norm u v h x, max_self]

def pairFstEquiv : closedPair u v ≃ₗᵢ[ℂ] LinearMap.range (pairFst u v h).toLinearMap :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (pairFst u v h).toLinearMap.rangeRestrict
      norm_map' := (pairFst u v h).norm_map } (by rintro ⟨x,y,hy⟩; exact ⟨y,Subtype.ext hy⟩)

end
#print axioms pairFstEquiv
