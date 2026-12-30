import ASEP1DLabQuadraticCylinderDual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def labBlockCenteredCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (i j:ℤ):LineCylinderSpace:=
  ((V.card:ℝ)*((V.card:ℝ)-1))⁻¹ • (∑x∈V,∑y∈V.erase x,(labQuadraticCylinder ρ hρ hρ1 i j-labQuadraticCylinder ρ hρ hρ1 x y))
theorem labBlockCenteredCylinder_apply (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ) (i j:ℤ) (hV:2≤V.card) (η:ℤ→Bool):
    (labBlockCenteredCylinder ρ hρ hρ1 V i j).1 η=
      labCenteredOcc ρ η i*labCenteredOcc ρ η j-labBlockQuadraticAverage ρ V η:=by
  let N:ℝ:=V.card
  have hN:2≤N:=by unfold N;exact_mod_cast hV
  have hN0:N≠0:=by linarith
  have hN1:N-1≠0:=by linarith
  let Q:=labCenteredOcc ρ η i*labCenteredOcc ρ η j
  unfold labBlockCenteredCylinder
  simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_sub,Pi.sub_apply]
  change (N*(N-1))⁻¹*(∑x∈V,∑y∈V.erase x,(Q-labCenteredOcc ρ η x*labCenteredOcc ρ η y))=_
  have H(x:ℤ)(hx:x∈V):(∑y∈V.erase x,(Q-labCenteredOcc ρ η x*labCenteredOcc ρ η y))=(N-1)*Q-∑y∈V.erase x,labCenteredOcc ρ η x*labCenteredOcc ρ η y:=by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hx,Nat.cast_sub (by omega)]
    simp [N]
  rw [Finset.sum_congr rfl H,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold labBlockQuadraticAverage
  change (N*(N-1))⁻¹*(N*((N-1)*Q)-∑x∈V,∑y∈V.erase x,labCenteredOcc ρ η x*labCenteredOcc ρ η y)=Q-(∑x∈V,∑y∈V.erase x,labCenteredOcc ρ η x*labCenteredOcc ρ η y)/(N*(N-1))
  field_simp
  <;> ring
theorem labBlockCentered_localDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (a b i j:ℤ) (hi:i∈Finset.Icc a b) (hj:j∈Finset.Icc a b) (hij:i≠j) (hV:2≤(Finset.Icc a b).card):
    |inner ℝ (lineCylinderToLp ρ hρ hρ1 (labBlockCenteredCylinder ρ hρ hρ1 (Finset.Icc a b) i j))
      (lineCylinderToLp ρ hρ hρ1 F)|≤4*(ρ*(1-ρ))*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z:=by
  let V:=Finset.Icc a b
  let N:ℝ:=V.card
  have hN:2≤N:=by unfold N V;exact_mod_cast hV
  have hN0:0<N:=by linarith
  have hN1:0<N-1:=by linarith
  let D:=4*(ρ*(1-ρ))*∑z∈Finset.Ico a b,labAdjacentDistance ρ hρ hρ1 F z
  let A:=lineCylinderToLp ρ hρ hρ1
  let H:=fun x y:ℤ=>inner ℝ (A (labQuadraticCylinder ρ hρ hρ1 i j-labQuadraticCylinder ρ hρ hρ1 x y)) (A F)
  unfold labBlockCenteredCylinder
  simp only [map_smul,real_inner_smul_left,map_sum,sum_inner]
  change |(N*(N-1))⁻¹*(∑x∈V,∑y∈V.erase x,H x y)|≤D
  have hd:0≤(N*(N-1))⁻¹:=by positivity
  rw [abs_mul,abs_of_nonneg hd]
  have hh(x:ℤ)(hx:x∈V):(∑y∈V.erase x,|H x y|)≤(N-1)*D:=by
    calc
      _≤∑y∈V.erase x,D:=Finset.sum_le_sum fun y hy=>labQuadraticPair_localDual ρ hρ hρ1 F a b i j x y hi hj hx (Finset.mem_erase.mp hy).2 hij (Finset.mem_erase.mp hy).1.symm
      _=(N-1)*D:=by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hx,Nat.cast_sub (by unfold V;omega)];simp [N]
  have hSum:|∑x∈V,∑y∈V.erase x,H x y|≤N*(N-1)*D:=by
    calc
      _≤∑x∈V,|∑y∈V.erase x,H x y|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑x∈V,∑y∈V.erase x,|H x y|:=Finset.sum_le_sum fun x hx=>Finset.abs_sum_le_sum_abs _ _
      _≤∑x∈V,(N-1)*D:=Finset.sum_le_sum hh
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul];ring
  calc
    _≤(N*(N-1))⁻¹*(N*(N-1)*D):=mul_le_mul_of_nonneg_left hSum hd
    _=D:=by field_simp
#print axioms labBlockCenteredCylinder_apply
#print axioms labBlockCentered_localDual
end
end ASEP1D
