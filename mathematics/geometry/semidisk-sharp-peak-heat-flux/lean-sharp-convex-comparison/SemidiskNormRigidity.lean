import SemidiskSharpPair
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology

theorem normalized_overlap_rigidity
    (U V : Point→ℝ) (hU : Continuous U) (hV : Continuous V)
    (iU : Integrable (fun p=>(U p)^2)) (iV : Integrable (fun p=>(V p)^2))
    (iUV : Integrable (fun p=>U p*V p))
    (nU : (∫ p,(U p)^2)=1) (nV : (∫ p,(V p)^2)=1) :
    (∫ p,U p*V p) ≤ 1 ∧ ((∫ p,U p*V p)=1 → U=V) := by
  let E (p : Point) := (U p-V p)^2
  have e p : E p=(U p)^2+(V p)^2-2*(U p*V p) := by unfold E; ring
  have iE : Integrable E := by
    rw [show E=(fun p=>(U p)^2+(V p)^2-2*(U p*V p)) from funext e]
    exact (iU.add iV).sub (iUV.const_mul 2)
  have hE : (∫ p,E p)=2-2*(∫ p,U p*V p) := by
    simp_rw [e]
    have hI : Integrable (fun p=>(U p)^2+(V p)^2) := iU.add iV
    rw [integral_sub hI (iUV.const_mul 2),integral_add iU iV,integral_const_mul,nU,nV]
    norm_num
  have hn : 0≤ ∫ p,E p := integral_nonneg fun p=>sq_nonneg _
  constructor
  · linarith only [hE,hn]
  · intro h
    rw [h] at hE
    have hz : (∫ p,E p)=0 := by linarith only [hE]
    have hEq : ∀ᵐ p ∂(volume : Measure Point), E p=0 :=
      (integral_eq_zero_iff_of_nonneg (fun p=>sq_nonneg _) iE).1 hz
    have hAE : U =ᵐ[volume] V := by
      filter_upwards [hEq] with p hp
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 hp)
    exact Measure.eq_of_ae_eq (μ:=volume) hAE hU hV

theorem rigid_shape_of_normalized_overlap
    (U V : Point→ℝ) (hU : Continuous U) (hV : Continuous V)
    (iU : Integrable (fun p=>(U p)^2)) (iV : Integrable (fun p=>(V p)^2))
    (iUV : Integrable (fun p=>U p*V p))
    (nU : (∫ p,(U p)^2)=1) (nV : (∫ p,(V p)^2)=1)
    (Ω B : Set Point) (hΩ : ∀ p,0<U p ↔ p∈Ω) (hB : ∀ p,0<V p ↔ p∈B)
    (h : 1≤∫ p,U p*V p) : Ω=B := by
  have hUV := normalized_overlap_rigidity U V hU hV iU iV iUV nU nV
  have he := hUV.2 (le_antisymm hUV.1 h)
  ext p
  rw [← hΩ,← hB,he]

#print axioms rigid_shape_of_normalized_overlap
end SemidiskModel
