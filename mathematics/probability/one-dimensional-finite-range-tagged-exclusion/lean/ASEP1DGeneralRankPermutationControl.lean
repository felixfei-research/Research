import ASEP1DCompressedSwapGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2400000
def RankPermutationControl (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L):Prop:=
  ∀i j:ℤ,∃C:ℝ,0≤C∧∀F:LineCylinderSpace,
    linePermDistance ρ hρ hρ1 F (Equiv.swap i j)≤C*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖
theorem rankPermutationControl_exists (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤)
    (hdiv:∃a b:ℤ,a≠0∧b≠0∧b≠a∧b≠ -a∧labSignedPositive S p a∧labSignedPositive S p b):
    RankPermutationControl ρ hρ hρ1 S hS p L hZ:=by
  intro i j
  by_cases h:i=j
  · subst j
    refine ⟨0,le_rfl,?_⟩
    intro F
    rw [Equiv.swap_self,zero_mul]
    unfold linePermDistance
    have H:lineCylinderPerm F (Equiv.refl ℤ)=F:=by apply Subtype.ext;rfl
    rw [H,sub_self,map_zero,norm_zero]
  let u:=unsqueeze i
  let v:=unsqueeze j
  have huv:u≠v:=by intro E;apply h;rw [←squeeze_unsqueeze i,←squeeze_unsqueeze j];exact congrArg squeeze E
  obtain ⟨B,C,hB,hC,H⟩:=markedArrow_actualSimulationEnergy S p hp hS hgen hdiv L hL hZ u (v-u) (by omega)
  obtain ⟨B',C',hB',hC',J⟩:=markedArrow_actualSimulationEnergy S p hp hS hgen hdiv L hL hZ v (u-v) (by omega)
  refine ⟨Real.sqrt (C+C'),Real.sqrt_nonneg _,?_⟩
  intro F
  let V:=lineJumpVector true ρ hρ hρ1 S hS p L hZ F
  obtain ⟨hF,⟨M,hM⟩,_⟩:=F.2
  have hI(a z:ℤ):Integrable (fun η=>(F.1 (markedArrowUpdate a z η)-F.1 η)^2) (palmMeasure ρ hρ hρ1):=boundedDifference_square_integrable ρ hρ hρ1 _ hF M hM _ _ (markedArrowUpdate_measurable a z) measurable_id
  have hEq:(fun η=>(F.1 (η∘Equiv.swap i j)-F.1 η)^2)=fun η=>(F.1 (markedArrowUpdate u (v-u) η)-F.1 η)^2+(F.1 (markedArrowUpdate v (u-v) η)-F.1 η)^2:=funext fun η=>compressedSwap_square_general i j F.1 η
  have hEnergy(W:ℤ):markedFiniteEnergy ρ hρ hρ1 S p W F.1≤‖V‖^2:=by
    rw [lineJumpVector_normSq true ρ hρ hρ1 S hS p hp hpos L hL hZ F]
    exact lineMarkedGeneratorEnergy_dominates S hS ρ hρ hρ1 p hp hpos L W hL hZ F
  have H1:=(H ρ hρ hρ1 F.1 hF M hM).trans (mul_le_mul_of_nonneg_left (hEnergy B) hC)
  have H2:=(J ρ hρ hρ1 F.1 hF M hM).trans (mul_le_mul_of_nonneg_left (hEnergy B') hC')
  have he:linePermDistance ρ hρ hρ1 F (Equiv.swap i j)^2=∫η,(F.1 (η∘Equiv.swap i j)-F.1 η)^2∂palmMeasure ρ hρ hρ1:=by
    unfold linePermDistance
    rw [lineCylinderLp_normSq]
    rfl
  rw [hEq,integral_add (hI u (v-u)) (hI v (u-v))] at he
  have hSq:linePermDistance ρ hρ hρ1 F (Equiv.swap i j)^2≤(Real.sqrt (C+C')*‖V‖)^2:=by
    rw [he,mul_pow,Real.sq_sqrt (by positivity)]
    exact (add_le_add H1 H2).trans_eq (by ring)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSq
theorem lineSwapWord_generalEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L)
    (hPerm:RankPermutationControl ρ hρ hρ1 S hS p L hZ) (k:ℤ) (l:List ℤ):
    ∃C:ℝ,0≤C∧∀F:LineCylinderSpace,linePermDistance ρ hρ hρ1 F (lineSwapWord k l)≤C*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖:=by
  induction l with
  | nil=>
    refine ⟨0,le_rfl,fun F=>?_⟩
    have H:lineCylinderPerm F (lineSwapWord k [])=F:=by apply Subtype.ext;rfl
    simp [linePermDistance,H]
  | cons a l ih=>
    obtain ⟨C,hC,H⟩:=ih
    obtain ⟨D,hD,J⟩:=hPerm a (a+k)
    refine ⟨D+C,by positivity,fun F=>?_⟩
    change linePermDistance ρ hρ hρ1 F (Equiv.swap a (a+k)*lineSwapWord k l)≤_
    exact (linePermDistance_mul ..).trans ((add_le_add (J F) (H F)).trans_eq (by ring))
#print axioms rankPermutationControl_exists
#print axioms lineSwapWord_generalEnergy
end
end ASEP1D
