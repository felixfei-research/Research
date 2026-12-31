import OseenActualTangentJetAlgebra
noncomputable section
namespace OseenStability
def tangentBlock (e v : V) (J:M) (r:ℝ) : M :=
  fun i j=>J i j-matVec J e i*e j+e i*v j/r

theorem tangentBlock_reconstruct (e v : V) (J:M) (r:ℝ) :
    tangentJet e v (matVec J e) (tangentBlock e v J r) r=J := by
  funext i j;unfold tangentJet tangentBlock;ring

theorem dot_matVec_trans (e w:V) (A:M) :
    dot e (matVec A w)=dot w (matVec (trans A) e) := by
  simp [dot,matVec,trans];ring

theorem tangentBlock_w_tangent (e v:V) (J:M) (r:ℝ)
    (hv:dot e v=0) (hJ:matVec (trans J) e=fun i=>-v i/r) :
    dot e (matVec J e)=0 := by
  rw [dot_matVec_trans,hJ]
  simp [dot,div_eq_mul_inv] at *
  linear_combination -(r⁻¹)*hv

theorem tangentBlock_right (e v:V) (J:M) (r:ℝ)
    (he:dot e e=1) (hv:dot e v=0) :
    matVec (tangentBlock e v J r) e=0 := by
  funext i
  simp [matVec,tangentBlock,dot,div_eq_mul_inv] at *
  linear_combination -(J i 0*e 0+J i 1*e 1+J i 2*e 2)*he+e i*r⁻¹*hv

theorem tangentBlock_left (e v:V) (J:M) (r:ℝ)
    (he:dot e e=1) (hv:dot e v=0)
    (hJ:matVec (trans J) e=fun i=>-v i/r) :
    matVec (trans (tangentBlock e v J r)) e=0 := by
  have hw:=tangentBlock_w_tangent e v J r hv hJ
  funext i
  have hh:=congrFun hJ i
  simp [matVec,trans,tangentBlock,dot,div_eq_mul_inv] at *
  linear_combination hh-e i*hw+v i*r⁻¹*he

theorem cross_tangent_jet (e v w:V) (A:M) (r:ℝ)
    (he:dot e e=1) (hv:dot e v=0) (hw:dot e w=0)
    (hR:matVec A e=0) (hL:matVec (trans A) e=0) :
    dot (cross e (curl (tangentJet e v w A r)))
      (cross e (curl (tangentJet e v w A r))) =
      dot (fun i=>w i+v i/r) (fun i=>w i+v i/r) := by
  have h0:cross e (curl A)=0:=by rw [cross_curl,hR,hL];funext i;simp
  have hs : dot e (fun i=>w i+v i/r)=0 := by
    simp [dot,div_eq_mul_inv] at *
    linear_combination hw+r⁻¹*hv
  have htr : cross e (curl (tangentJet e v w A r)) =
      fun i=>cross e (curl A) i+cross e (cross e (fun j=>w j+v j/r)) i := by
    rw [tangentJet_curl]
    funext i;fin_cases i <;> simp [cross] <;> ring
  rw [htr,h0]
  simp only [Pi.zero_apply,zero_add]
  have hd:=cross_square e (cross e (fun j=>w j+v j/r))
  rw [he,one_mul,dot_cross_self,zero_pow (by decide),sub_zero] at hd
  rw [hd,cross_square,he,one_mul,hs,zero_pow (by decide),sub_zero]

#print axioms tangentBlock_reconstruct
#print axioms tangentBlock_w_tangent
#print axioms tangentBlock_right
#print axioms tangentBlock_left
#print axioms cross_tangent_jet
end OseenStability
