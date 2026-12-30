import ASEP1DLabDirectionEnergySum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
def labWordRadius (l:List ℤ):ℤ:=(l.map abs).sum
theorem labWordRadius_nonneg (l:List ℤ):0≤labWordRadius l:=by
  induction l with
  | nil=>simp [labWordRadius]
  | cons z l ih=>exact add_nonneg (abs_nonneg _) ih
theorem labGeneratingPath_energySum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (δ:ℝ) (hδ:0<δ) (l:List ℤ) (hsteps:∀z∈l,(z∈S∧δ≤p z)∨(-z∈S∧δ≤p (-z)))
    (R L:ℤ) (U:Finset ℤ) (hU:∀x∈U,|x|+labWordRadius l≤R+L):
    δ*(∑x∈U,((labPathDistances ρ hρ hρ1 F x l).map (fun d=>d^2)).sum)≤
      2*(l.length:ℝ)*(∫η,labArrowSquare S p R L F.1 η ∂palmMeasure ρ hρ hρ1):=by
  let E:=∫η,labArrowSquare S p R L F.1 η ∂palmMeasure ρ hρ hρ1
  induction l generalizing U with
  | nil=>simp [labPathDistances]
  | cons z l ih=>
    have hz:=hsteps z List.mem_cons_self
    have hl:∀y∈l,(y∈S∧δ≤p y)∨(-y∈S∧δ≤p (-y)):=fun y hy=>hsteps y (List.mem_cons_of_mem _ hy)
    have hB:=labWordRadius_nonneg l
    have hU0:U⊆Finset.Icc (-(R+L)) (R+L):=by
      intro x hx
      have H:=hU x hx
      change |x|+ (|z|+labWordRadius l)≤R+L at H
      have hxB:|x|≤R+L:=by linarith [abs_nonneg z]
      exact Finset.mem_Icc.mpr (abs_le.mp hxB)
    have hU1:∀x∈U,x+z∈Finset.Icc (-(R+L)) (R+L):=by
      intro x hx
      have H:=hU x hx
      change |x|+(|z|+labWordRadius l)≤R+L at H
      have hxB:|x+z|≤R+L:=by linarith [abs_add_le x z]
      exact Finset.mem_Icc.mpr (abs_le.mp hxB)
    have H1:=labSignedDirectionEnergy_sum ρ hρ hρ1 F S hS p hp z δ hδ hz R L U hU0 hU1
    have hUT:∀w∈U.image (fun x=>x+z),|w|+labWordRadius l≤R+L:=by
      intro w hw
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hw
      have H:=hU x hx
      change |x|+(|z|+labWordRadius l)≤R+L at H
      linarith [abs_add_le x z]
    have H2:=ih hl (U.image (fun x=>x+z)) hUT
    rw [Finset.sum_image (fun x hx y hy H=>by change x+z=y+z at H;omega)] at H2
    simp only [labPathDistances,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,Finset.sum_add_distrib,mul_add]
    change δ*(∑x∈U,labEdgeDistance ρ hρ hρ1 F x z ^ 2)+δ*(∑x∈U,((labPathDistances ρ hρ hρ1 F (x+z) l).map (fun d=>d^2)).sum)≤(2*(l.length:ℝ)+2*1)*E
    change δ*(∑x∈U,labEdgeDistance ρ hρ hρ1 F x z ^ 2)≤2*E at H1
    change δ*(∑x∈U,((labPathDistances ρ hρ hρ1 F (x+z) l).map (fun d=>d^2)).sum)≤2*(l.length:ℝ)*E at H2
    linarith
theorem labGeneratingNearestEnergy_sum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (δ:ℝ) (hδ:0<δ) (l:List ℤ) (hsteps:∀z∈l,(z∈S∧δ≤p z)∨(-z∈S∧δ≤p (-z))) (hl:l.sum=1)
    (R L:ℤ) (U:Finset ℤ) (hU:∀x∈U,|x|+labWordRadius l≤R+L):
    δ*(∑x∈U,labAdjacentDistance ρ hρ hρ1 F x ^ 2)≤
      8*(l.length:ℝ)^2*(∫η,labArrowSquare S p R L F.1 η ∂palmMeasure ρ hρ hρ1):=by
  let E:=∫η,labArrowSquare S p R L F.1 η ∂palmMeasure ρ hρ hρ1
  have H(x:ℤ):labAdjacentDistance ρ hρ hρ1 F x ^ 2≤4*(l.length:ℝ)*((labPathDistances ρ hρ hρ1 F x l).map (fun d=>d^2)).sum:=by
    have H:=labSwapDistance_wordSq ρ hρ hρ1 F x l
    rw [hl] at H
    exact H
  have hsum:=Finset.sum_le_sum (s:=U) (fun x hx=>H x)
  rw [←Finset.mul_sum] at hsum
  have H2:=labGeneratingPath_energySum ρ hρ hρ1 F S hS p hp δ hδ l hsteps R L U hU
  change δ*(∑x∈U,((labPathDistances ρ hρ hρ1 F x l).map (fun d=>d^2)).sum)≤2*(l.length:ℝ)*E at H2
  apply (mul_le_mul_of_nonneg_left hsum hδ.le).trans
  rw [mul_left_comm δ]
  calc
    _≤4*(l.length:ℝ)*(2*(l.length:ℝ)*E):=mul_le_mul_of_nonneg_left H2 (by positivity)
    _=_:=by ring
#print axioms labWordRadius_nonneg
#print axioms labGeneratingPath_energySum
#print axioms labGeneratingNearestEnergy_sum
end
end ASEP1D
