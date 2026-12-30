import ASEP1DLabNearestSwapEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1500000
theorem labNearestEnergy_sum (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hplus:(1:ℤ)∈S) (hminus:(-1:ℤ)∈S)
    (δ:ℝ) (hδ:0<δ) (hplusδ:δ≤p 1) (hminusδ:δ≤p (-1))
    (R L:ℤ) (U:Finset ℤ) (hU:U⊆Finset.Icc (-(R+L)) (R+L)) (hU':∀x∈U,x+1∈Finset.Icc (-(R+L)) (R+L)):
    δ*(∑x∈U,labAdjacentDistance ρ hρ hρ1 F x ^ 2)≤
      ∫η,labArrowSquare S p R L F.1 η ∂palmMeasure ρ hρ hρ1:=by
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
  have h1:(∑x∈U,E 1 x)≤∑u∈A,E 1 u:=Finset.sum_le_sum_of_subset_of_nonneg hU (fun u hu hn=>hE _ _)
  have h2:(∑x∈U,E (-1) (x+1))≤∑u∈A,E (-1) u:=by
    have he:(∑x∈U,E (-1) (x+1))=∑u∈U.image (fun x=>x+1),E (-1) u:=by
      rw [Finset.sum_image];intro x hx y hy H;change x+(1:ℤ)=y+1 at H;omega
    rw [he]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz;exact hU' x hx
    · intro u hu hn;exact hE _ _
  have h3:p 1*(∑u∈A,E 1 u)+p (-1)*(∑u∈A,E (-1) u)≤∑z∈S,p z*∑u∈A,E z u:=by
    let V:Finset ℤ:={1,-1}
    have hsub:V⊆S:=by intro x hx;simp [V] at hx;rcases hx with rfl|rfl;exact hplus;exact hminus
    have H:(∑z∈V,p z*∑u∈A,E z u)≤∑z∈S,p z*∑u∈A,E z u:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z hz hn=>mul_nonneg (hp z) (Finset.sum_nonneg fun u hu=>hE z u))
    simpa [V,Finset.sum_insert (by norm_num: (1:ℤ)∉({-1}:Finset ℤ))] using H
  simp_rw [labAdjacentDistance_sqSplit ρ hρ hρ1 F]
  change δ*(∑x∈U,(E 1 x+E (-1) (x+1)))≤_
  rw [Finset.sum_add_distrib,mul_add,hTotal]
  apply (add_le_add (mul_le_mul_of_nonneg_left h1 hδ.le) (mul_le_mul_of_nonneg_left h2 hδ.le)).trans
  exact (add_le_add (mul_le_mul_of_nonneg_right hplusδ (Finset.sum_nonneg fun u hu=>hE 1 u))
    (mul_le_mul_of_nonneg_right hminusδ (Finset.sum_nonneg fun u hu=>hE (-1) u))).trans h3
#print axioms labNearestEnergy_sum
end
end ASEP1D
