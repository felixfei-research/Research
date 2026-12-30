import ASEP1DLabGeneratingPathDistance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000

theorem labDirectionEnergy_sum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (z:ℤ) (hz:z∈S)
    (δ:ℝ) (hδ:0<δ) (hzδ:δ≤p z)
    (R L:ℤ) (U:Finset ℤ) (hU:U⊆Finset.Icc (-(R+L)) (R+L)):
    δ*(∑x∈U,labEdgeDistance ρ hρ hρ1 F x z ^ 2)≤
      2*(∫η,labArrowSquare S p R L F.1 η ∂palmMeasure ρ hρ hρ1):=by
  let μ:=palmMeasure ρ hρ hρ1
  let A:=Finset.Icc (-(R+L)) (R+L)
  let E:=fun z u=>∫η,(F.1 (labArrowUpdate η u z)-F.1 η)^2 ∂μ
  have hE(z u:ℤ):0≤E z u:=integral_nonneg fun η=>sq_nonneg _
  have hTotal:(∫η,labArrowSquare S p R L F.1 η ∂μ)=∑z∈S,p z*∑u∈A,E z u:=by
    unfold labArrowSquare
    rw [integral_finset_sum _ (fun z hz=>(integrable_finset_sum _ (fun u hu=>labArrowDiffSq_integrable ρ hρ hρ1 F u z)).const_mul _)]
    apply Finset.sum_congr rfl
    intro z hz
    rw [integral_const_mul,integral_finset_sum _ (fun u hu=>labArrowDiffSq_integrable ρ hρ hρ1 F u z)]
  have h1:(∑x∈U,E z x)≤∑u∈A,E z u:=Finset.sum_le_sum_of_subset_of_nonneg hU (fun u hu hn=>hE _ _)
  have h2:p z*(∑u∈A,E z u)≤∑z∈S,p z*∑u∈A,E z u:=
    Finset.single_le_sum (fun u hu=>mul_nonneg (hp u) (Finset.sum_nonneg fun v hv=>hE u v)) hz
  have hzne:z≠0:=fun he=>hS (he ▸ hz)
  simp_rw [labEdgeDistance_sqMean ρ hρ hρ1 F _ z hzne]
  change δ*(∑x∈U,2*E z x)≤_
  rw [←Finset.mul_sum,hTotal,mul_left_comm δ 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ((mul_le_mul_of_nonneg_left h1 hδ.le).trans (mul_le_mul_of_nonneg_right hzδ (Finset.sum_nonneg fun u hu=>hE z u))).trans h2

theorem labSignedDirectionEnergy_sum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (z:ℤ)
    (δ:ℝ) (hδ:0<δ) (hz:(z∈S∧δ≤p z)∨(-z∈S∧δ≤p (-z)))
    (R L:ℤ) (U:Finset ℤ) (hU:U⊆Finset.Icc (-(R+L)) (R+L)) (hU':∀x∈U,x+z∈Finset.Icc (-(R+L)) (R+L)):
    δ*(∑x∈U,labEdgeDistance ρ hρ hρ1 F x z ^ 2)≤
      2*(∫η,labArrowSquare S p R L F.1 η ∂palmMeasure ρ hρ hρ1):=by
  rcases hz with ⟨hz,hpδ⟩|⟨hz,hpδ⟩
  · exact labDirectionEnergy_sum ρ hρ hρ1 F S hS p hp z hz δ hδ hpδ R L U hU
  · have H:U.image (fun x=>x+z)⊆Finset.Icc (-(R+L)) (R+L):=by
      intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact hU' x hx
    have I:=labDirectionEnergy_sum ρ hρ hρ1 F S hS p hp (-z) hz δ hδ hpδ R L (U.image (fun x=>x+z)) H
    rw [Finset.sum_image (fun x hx y hy H=>by change x+z=y+z at H;omega)] at I
    simp_rw [←labEdgeDistance_reverse ρ hρ hρ1 F _ z] at I
    exact I
#print axioms labDirectionEnergy_sum
#print axioms labSignedDirectionEnergy_sum
end
end ASEP1D
