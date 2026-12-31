import SteklovPerimeterTrim
import SteklovRoofLengthBudget
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace SharpSteklov
set_option maxHeartbeats 3000000

theorem steklov_perimeter_mesh_approx (K : DiameterAlignedBody) {η A : ℝ}
    (hη : 0<η) (hη' : η≤1/4)
    (hA : A*(1+2*η)<steklovPerimeter K.carrier) :
    ∃ C : SteklovWindowMesh,C.η=η ∧ A<C.length K+C.length K.actualMirroredBody := by
  let P:=steklovPerimeter K.carrier
  let ε:=(P-A*(1+2*η))/4
  have hε : 0<ε:=div_pos (sub_pos.mpr hA) (by norm_num)
  obtain ⟨e,he,he',hTrim⟩:=steklov_trimmed_perimeter_approx K hε
  let B:=1+2/e
  have hB : 0<B:=by dsimp [B];positivity
  let ρ:=min (1/8:ℝ) (ε/(8*B))
  have hρ : 0<ρ:=lt_min (by norm_num) (div_pos hε (by positivity))
  have hρ' : ρ<1/4:=(min_le_left _ _).trans_lt (by norm_num)
  let V:=2+8/(e*η)
  have hV : 0<V:=by dsimp [V];positivity
  obtain ⟨m,hm⟩:=exists_nat_gt (4*B*V/ε)
  let C : SteklovWindowMesh:=⟨e,η,ρ,m,he,he',hη,hη',hρ,hρ'⟩
  have hSmall : B*C.step*V≤ε/4 := by
    have H := (div_lt_iff₀ hε).mp hm
    have Hm : 0<(m:ℝ)+2:=by positivity
    have H1 : C.step≤1/((m:ℝ)+2) := by
      change (1-2*e)/((m:ℝ)+2)≤1/((m:ℝ)+2)
      exact div_le_div_of_nonneg_right (by linarith) Hm.le
    have H2 : B*(1/((m:ℝ)+2))*V≤ε/4 := by
      rw [mul_one_div,div_mul_eq_mul_div]
      apply (div_le_iff₀ Hm).2
      nlinarith only [H,hε]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H1 hB.le) hV.le).trans H2
  have hTrimSmall : 2*B*ρ≤ε/4 := by
    have H : ρ≤ε/(8*B):=min_le_right _ _
    have H1 := (le_div_iff₀ (show 0<8*B by positivity)).mp H
    nlinarith only [H1]
  have hStepM : C.step*(m:ℝ)≤1 := by
    change (1-2*e)/((m:ℝ)+2)*(m:ℝ)≤1
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<(m:ℝ)+2)).2
    have H:0≤e*(m:ℝ):=by positivity
    nlinarith only [H]
  have hErr : B*C.step*(2+8/(e*η)+2*ρ*(m:ℝ))≤ε/2 := by
    have H := mul_le_mul_of_nonneg_left hStepM (show 0≤2*B*ρ by positivity)
    nlinarith only [H,hSmall,hTrimSmall]
  have H1:=C.trimmed_length_budget K
  have H2:=C.trimmed_length_budget K.actualMirroredBody
  change _≤(1+2*η)*C.length K+B*C.step*(2+8/(e*η)+2*ρ*(m:ℝ)) at H1
  change _≤(1+2*η)*C.length K.actualMirroredBody+B*C.step*(2+8/(e*η)+2*ρ*(m:ℝ)) at H2
  refine ⟨C,rfl,?_⟩
  by_contra! hNot
  have H3:=mul_le_mul_of_nonneg_left hNot (show 0≤1+2*η by positivity)
  change steklovPerimeter K.carrier-ε<_+_ at hTrim
  have HE : 4*ε=P-A*(1+2*η):=by dsimp [ε];ring
  nlinarith only [H1,H2,H3,hErr,hTrim,HE,hε]
#print axioms steklov_perimeter_mesh_approx
end SharpSteklov
