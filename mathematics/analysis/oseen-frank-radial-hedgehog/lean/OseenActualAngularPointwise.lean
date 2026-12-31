import OseenActualTangentField
import OseenActualTangentDecomposition
import OseenActualVectorHardy
open MeasureTheory Set Filter BigOperators
noncomputable section
namespace OseenStability
def tangentCore (v:V→V) : Prop := compactCore v ∧ ∀ x,dot (radial x) (v x)=0
def D (v:V→V) (x:V) := tr (jet v x)
def C (v:V→V) (x:V) := dot (radial x) (curl (jet v x))
def B (v:V→V) (x:V) := dot (cross (radial x) (curl (jet v x))) (cross (radial x) (curl (jet v x)))
def T (v:V→V) (x:V) := ct (jet v x) (trans (jet v x))
def A (v:V→V) (x:V) := tangentBlock (radial x) (v x) (jet v x) (radius x)

theorem actual_tangent_block (v:V→V) (h:tangentCore v) (x:V) (hx:x≠0) :
    matVec (A v x) (radial x)=0 ∧ matVec (trans (A v x)) (radial x)=0 ∧
      dot (radial x) (W v x)=0 := by
  have hd:=funext (tangent_derivative v (fun i=>(h.1.1 i).of_le (by norm_num)) h.2 x hx)
  exact ⟨tangentBlock_right _ _ _ _ (radial_unit x hx) (h.2 x),
    tangentBlock_left _ _ _ _ (radial_unit x hx) (h.2 x) hd,
    tangentBlock_w_tangent _ _ _ _ (h.2 x) hd⟩

theorem actual_A_trace (v:V→V) (h:tangentCore v) (x:V) (hx:x≠0) :
    tr (A v x)=D v x := by
  have hr:radius x≠0:=(radius_pos x hx).ne'
  have hh:=tangentJet_trace (radial x) (v x) (W v x) (A v x) (radius x) (h.2 x) (actual_tangent_block v h x hx).2.2 hr
  change tr (tangentJet (radial x) (v x) (matVec (jet v x) (radial x)) (tangentBlock (radial x) (v x) (jet v x) (radius x)) (radius x))=tr (A v x) at hh
  rw [tangentBlock_reconstruct] at hh
  exact hh.symm

theorem actual_A_curl (v:V→V) (x:V) : dot (radial x) (curl (A v x))=C v x := by
  have hh:=tangentJet_radial_curl (radial x) (v x) (W v x) (A v x) (radius x)
  change dot (radial x) (curl (tangentJet (radial x) (v x) (matVec (jet v x) (radial x)) (tangentBlock (radial x) (v x) (jet v x) (radius x)) (radius x)))=_ at hh
  rw [tangentBlock_reconstruct] at hh
  exact hh.symm

theorem actual_A_trace_square (v:V→V) (h:tangentCore v) (x:V) (hx:x≠0) :
    ct (A v x) (trans (A v x)) = T v x+2*dot (W v x) (Z v x) := by
  obtain ⟨hR,hL,hw⟩:=actual_tangent_block v h x hx
  have hr:radius x≠0:=(radius_pos x hx).ne'
  have hh:=tangentJet_trace_square (radial x) (v x) (W v x) (A v x) (radius x) (radial_unit x hx) (h.2 x) hw hR hL hr
  change ct (tangentJet (radial x) (v x) (matVec (jet v x) (radial x)) (tangentBlock (radial x) (v x) (jet v x) (radius x)) (radius x)) (trans (tangentJet (radial x) (v x) (matVec (jet v x) (radial x)) (tangentBlock (radial x) (v x) (jet v x) (radius x)) (radius x)))=_ at hh
  rw [tangentBlock_reconstruct] at hh
  have he : dot (W v x) (Z v x)=dot (v x) (W v x)/radius x := by
    simp [Z,radialQuotient,dot,div_eq_mul_inv];ring
  rw [he]
  unfold T
  rw [hh]
  ring

theorem actual_angular_pointwise (v:V→V) (h:tangentCore v) (x:V) (hx:x≠0) :
    2*((D v x)^2-T v x-2*dot (W v x) (Z v x)) ≤ (D v x)^2+(C v x)^2 := by
  obtain ⟨hR,hL,hw⟩:=actual_tangent_block v h x hx
  have hh:=angular_trace_curl_lower (radial x) (A v x) (radial_unit x hx) hR hL
  rw [actual_A_trace v h x hx,actual_A_curl v x,actual_A_trace_square v h x hx] at hh
  linarith

theorem actual_bend_pointwise (v:V→V) (h:tangentCore v) (x:V) (hx:x≠0) :
    B v x=dot (fun i=>W v x i+Z v x i) (fun i=>W v x i+Z v x i) := by
  obtain ⟨hR,hL,hw⟩:=actual_tangent_block v h x hx
  have hh:=cross_tangent_jet (radial x) (v x) (W v x) (A v x) (radius x) (radial_unit x hx) (h.2 x) hw hR hL
  change dot (cross (radial x) (curl (tangentJet (radial x) (v x) (matVec (jet v x) (radial x)) (tangentBlock (radial x) (v x) (jet v x) (radius x)) (radius x)))) (cross (radial x) (curl (tangentJet (radial x) (v x) (matVec (jet v x) (radial x)) (tangentBlock (radial x) (v x) (jet v x) (radius x)) (radius x)))) = _ at hh
  rw [tangentBlock_reconstruct] at hh
  exact hh

#print axioms actual_angular_pointwise
#print axioms actual_bend_pointwise
end OseenStability
