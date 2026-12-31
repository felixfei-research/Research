import OseenActualStabilityAlgebra
noncomputable section
namespace OseenStability
def outer (u v : V) : M := fun i j=>u i*v j
def tangentJet (e v w : V) (A:M) (r:ℝ) : M :=
  fun i j=>A i j + w i*e j-e i*v j/r

theorem dot_cross_self (e z:V) : dot e (cross e z)=0 := by
  simp [dot,cross];ring

theorem cross_curl (e:V) (A:M) :
    cross e (curl A) = fun i=>matVec (trans A) e i-matVec A e i := by
  funext i; fin_cases i <;> simp [cross,curl,matVec,trans,dot] <;> ring

theorem cross_square (e z:V) :
    dot (cross e z) (cross e z)=dot e e*dot z z-(dot e z)^2 := by
  simp [cross,dot];ring

theorem angular_curl_sq (e:V) (A:M) (he:dot e e=1)
    (hR:matVec A e=0) (hL:matVec (trans A) e=0) :
    (dot e (curl A))^2=fsq A-ct A (trans A) := by
  have hz:cross e (curl A)=0 := by rw [cross_curl,hR,hL];funext i;simp
  have hs:=cross_square e (curl A)
  rw [he,one_mul,hz,curl_fsq] at hs
  simp [dot] at hs
  unfold dot
  linarith only [hs]

theorem angular_trace_curl_lower (e:V) (A:M) (he:dot e e=1)
    (hR:matVec A e=0) (hL:matVec (trans A) e=0) :
    2*((tr A)^2-ct A (trans A)) ≤ (tr A)^2+(dot e (curl A))^2 := by
  rw [angular_curl_sq e A he hR hL]
  have hh:=tangent_rank_two_trace e A he hR
  linarith

theorem tangentJet_trace (e v w : V) (A:M) (r:ℝ)
    (hv:dot e v=0) (hw:dot e w=0) (hr:r≠0) :
    tr (tangentJet e v w A r)=tr A := by
  unfold tr tangentJet dot at *
  field_simp [hr]
  linear_combination r*hw-hv

theorem tangentJet_curl (e v w : V) (A:M) (r:ℝ) :
    curl (tangentJet e v w A r) =
      fun i=>curl A i+cross e (fun j=>w j+v j/r) i := by
  funext i;fin_cases i <;> simp [curl,tangentJet,cross,div_eq_mul_inv] <;> ring

theorem tangentJet_radial_curl (e v w:V) (A:M) (r:ℝ) :
    dot e (curl (tangentJet e v w A r)) =dot e (curl A) := by
  rw [tangentJet_curl]
  simp [dot,cross,div_eq_mul_inv]
  ring

theorem tangentJet_trace_square (e v w : V) (A:M) (r:ℝ)
    (he:dot e e=1) (hv:dot e v=0) (hw:dot e w=0)
    (hR:matVec A e=0) (hL:matVec (trans A) e=0) (hr:r≠0) :
    ct (tangentJet e v w A r) (trans (tangentJet e v w A r)) =
      ct A (trans A)-2*dot v w/r := by
  have hR0:=congrFun hR 0;have hR1:=congrFun hR 1;have hR2:=congrFun hR 2
  have hL0:=congrFun hL 0;have hL1:=congrFun hL 1;have hL2:=congrFun hL 2
  simp [matVec,trans,dot] at hR0 hR1 hR2 hL0 hL1 hL2
  simp [ct,trans,tangentJet,dot] at *
  field_simp [hr]
  linear_combination (2*r^2*w 0)*hL0+(2*r^2*w 1)*hL1+(2*r^2*w 2)*hL2-
    (2*r*v 0)*hR0-(2*r*v 1)*hR1-(2*r*v 2)*hR2+
    r^2*(e 0*w 0+e 1*w 1+e 2*w 2)*hw+
    (e 0*v 0+e 1*v 1+e 2*v 2)*hv-
    2*r*(v 0*w 0+v 1*w 1+v 2*w 2)*he

#print axioms angular_trace_curl_lower
#print axioms tangentJet_trace
#print axioms tangentJet_curl
#print axioms tangentJet_radial_curl
#print axioms tangentJet_trace_square
end OseenStability
