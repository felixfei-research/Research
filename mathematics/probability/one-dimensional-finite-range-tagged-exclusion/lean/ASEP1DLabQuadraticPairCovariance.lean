import ASEP1DLabCenteredBernoulli
import ASEP1DLineCylinderIndependence
import ASEP1DGapCylinderIndependence
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labCenteredOcc_support (ρ:ℝ) (x:ℤ):
    orderCylinderSupport ({x}:Finset ℤ) (fun η=>labCenteredOcc ρ η x):=by
  intro η ξ h
  change labCenteredOcc ρ η x=labCenteredOcc ρ ξ x
  unfold labCenteredOcc labOccReal
  rw [h x (by simp)]
theorem labCenteredOcc_sq_support (ρ:ℝ) (x:ℤ):
    orderCylinderSupport ({x}:Finset ℤ) (fun η=>labCenteredOcc ρ η x ^ 2):=by
  intro η ξ h
  change labCenteredOcc ρ η x ^ 2=labCenteredOcc ρ ξ x ^ 2
  exact congrArg (fun r:ℝ=>r^2) (labCenteredOcc_support ρ x η ξ h)

theorem labCenteredOcc_unique_fourth_zero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (x y z w:ℤ)
    (hxy:x≠y) (hxz:x≠z) (hxw:x≠w):
    (∫η,labCenteredOcc ρ η x*(labCenteredOcc ρ η y*labCenteredOcc ρ η z*labCenteredOcc ρ η w) ∂palmMeasure ρ hρ hρ1)=0:=by
  let F:=fun η=>labCenteredOcc ρ η x
  let G:=fun η=>labCenteredOcc ρ η y*labCenteredOcc ρ η z*labCenteredOcc ρ η w
  have hF:Measurable F:=labCenteredOcc_measurable ρ x
  have hG:Measurable G:=((labCenteredOcc_measurable ρ y).mul (labCenteredOcc_measurable ρ z)).mul (labCenteredOcc_measurable ρ w)
  have hGS:orderCylinderSupport ({y,z,w}:Finset ℤ) G:=by
    intro η ξ h
    unfold G labCenteredOcc labOccReal
    rw [h y (by simp),h z (by simp),h w (by simp)]
  have hdis:Disjoint ({x}:Finset ℤ) {y,z,w}:=by simp [hxy.symm,hxz.symm,hxw.symm]
  have H:=lineCylinder_disjointIndep ρ hρ hρ1 _ _ hdis F G hF hG (labCenteredOcc_support ρ x) hGS
  change (∫η,F η*G η ∂palmMeasure ρ hρ hρ1)=0
  rw [indepFun_integral_mul_real _ F G hF hG H]
  unfold F
  rw [labCenteredOcc_mean ρ hρ hρ1 x,zero_mul]
theorem labCenteredOcc_pair_sq_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (i j:ℤ) (hij:i≠j):
    (∫η,labCenteredOcc ρ η i ^ 2*labCenteredOcc ρ η j ^ 2 ∂palmMeasure ρ hρ hρ1)=(ρ*(1-ρ))^2:=by
  let F:=fun η=>labCenteredOcc ρ η i ^ 2
  let G:=fun η=>labCenteredOcc ρ η j ^ 2
  have hF:Measurable F:=(labCenteredOcc_measurable ρ i).pow_const 2
  have hG:Measurable G:=(labCenteredOcc_measurable ρ j).pow_const 2
  have hdis:Disjoint ({i}:Finset ℤ) {j}:=by simp [hij.symm]
  have H:=lineCylinder_disjointIndep ρ hρ hρ1 _ _ hdis F G hF hG (labCenteredOcc_sq_support ρ i) (labCenteredOcc_sq_support ρ j)
  change (∫η,F η*G η ∂palmMeasure ρ hρ hρ1)=_
  rw [indepFun_integral_mul_real _ F G hF hG H]
  unfold F G
  rw [labCenteredOcc_sq_mean ρ hρ hρ1 i,labCenteredOcc_sq_mean ρ hρ hρ1 j,pow_two]

theorem labCenteredOcc_pairCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (i j k l:ℤ) (hij:i≠j) (hkl:k≠l):
    (∫η,(labCenteredOcc ρ η i*labCenteredOcc ρ η j)*(labCenteredOcc ρ η k*labCenteredOcc ρ η l) ∂palmMeasure ρ hρ hρ1)=
      if (i=k∧j=l)∨(i=l∧j=k) then (ρ*(1-ρ))^2 else 0:=by
  split_ifs with h
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show (fun η=>labCenteredOcc ρ η i*labCenteredOcc ρ η j*(labCenteredOcc ρ η i*labCenteredOcc ρ η j))=(fun η=>labCenteredOcc ρ η i ^ 2*labCenteredOcc ρ η j ^ 2) from by funext η;ring]
      exact labCenteredOcc_pair_sq_mean ρ hρ hρ1 i j hij
    · rw [show (fun η=>labCenteredOcc ρ η i*labCenteredOcc ρ η j*(labCenteredOcc ρ η j*labCenteredOcc ρ η i))=(fun η=>labCenteredOcc ρ η i ^ 2*labCenteredOcc ρ η j ^ 2) from by funext η;ring]
      exact labCenteredOcc_pair_sq_mean ρ hρ hρ1 i j hij
  · by_cases E:i=k∨i=l
    · have hjk:j≠k:=by rcases E with E|E<;>intro H;exact hij (E.trans H.symm);exact h (Or.inr ⟨E,H⟩)
      have hjl:j≠l:=by rcases E with E|E<;>intro H;exact h (Or.inl ⟨E,H⟩);exact hij (E.trans H.symm)
      rw [show (fun η=>labCenteredOcc ρ η i*labCenteredOcc ρ η j*(labCenteredOcc ρ η k*labCenteredOcc ρ η l))=(fun η=>labCenteredOcc ρ η j*(labCenteredOcc ρ η i*labCenteredOcc ρ η k*labCenteredOcc ρ η l)) from by funext η;ring]
      exact labCenteredOcc_unique_fourth_zero ρ hρ hρ1 j i k l hij.symm hjk hjl
    · push_neg at E
      rw [show (fun η=>labCenteredOcc ρ η i*labCenteredOcc ρ η j*(labCenteredOcc ρ η k*labCenteredOcc ρ η l))=(fun η=>labCenteredOcc ρ η i*(labCenteredOcc ρ η j*labCenteredOcc ρ η k*labCenteredOcc ρ η l)) from by funext η;ring]
      exact labCenteredOcc_unique_fourth_zero ρ hρ hρ1 i j k l hij E.1 E.2
#print axioms labCenteredOcc_support
#print axioms labCenteredOcc_sq_support
#print axioms labCenteredOcc_unique_fourth_zero
#print axioms labCenteredOcc_pair_sq_mean
#print axioms labCenteredOcc_pairCovariance
end
end ASEP1D
