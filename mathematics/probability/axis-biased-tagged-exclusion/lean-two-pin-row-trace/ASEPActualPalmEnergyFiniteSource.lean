import ASEPActualPalmEnergySingletonDifference
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPalmFiniteCenteredSourceDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (s:GlobalCloudL2) (V:Finset Site) (hs:∀A,¬A⊆V→s A=0)
    (h0:s ∅=0) (h1:∑x∈V,s {x}=0):
    ∃ C:ℝ,0≤C∧∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ a.1 s‖≤C*Real.sqrt (actualPalmGraphEnergy a):=by
  choose C hC hBound using fun x:Site=>actualPalmSingletonPathGraphEnergy ρ hρ hρ1 p hp hpos hx hy x (0,0)
  let K:=fun A:Finset Site=>Real.sqrt (6000*((A.card-1:ℕ):ℝ)/min ((p 0+p 1)/8) ((p 2+p 3)/8))
  let T:=V.powerset.filter (fun A=>2≤A.card)
  refine ⟨(∑x∈V,C x*‖s {x}‖)+∑A∈T,K A*‖s A‖,by
    have hK:∀A,0≤K A:=fun _=>Real.sqrt_nonneg _
    exact add_nonneg (Finset.sum_nonneg (fun x _=>mul_nonneg (hC x) (norm_nonneg _))) (Finset.sum_nonneg (fun A _=>mul_nonneg (hK A) (norm_nonneg _))),fun a ha=>?_⟩
  have hdecomp:inner ℂ a.1 s=(∑x∈V,star (a.1 {x})*s {x})+∑A∈T,star (a.1 A)*s A:=by
    rw [lp.inner_eq_tsum]
    simp_rw [RCLike.inner_apply]
    rw [tsum_eq_sum (s:=V.powerset) (fun A hA=>by rw [hs A (by simpa using hA)];simp)]
    simp_rw [mul_comm (s _) (starRingEnd ℂ _)]
    change (∑A∈V.powerset,star (a.1 A)*s A)=_ 
    have hsplit:=Finset.sum_filter_add_sum_filter_not V.powerset (fun A=>2≤A.card) (fun A=>star (a.1 A)*s A)
    rw [←hsplit]
    change (∑A∈T,star (a.1 A)*s A)+(∑A∈V.powerset.filter (fun A=>¬2≤A.card),star (a.1 A)*s A)=_
    rw [add_comm]
    congr 1
    let J:=V.powerset.filter (fun A=>¬2≤A.card)
    have hJ:J=insert ∅ (V.image fun x=>({x}:Finset Site)):=by
      ext A
      simp only [J,Finset.mem_filter,Finset.mem_powerset,Finset.mem_insert,Finset.mem_image,not_le]
      constructor
      · intro ⟨hA,hc⟩
        by_cases he:A=∅
        · exact Or.inl he
        · have hcard:A.card=1:=by have:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he);omega
          obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp hcard
          exact Or.inr ⟨x,hA (by simp),rfl⟩
      · rintro (rfl|⟨x,hx,rfl⟩)
        · simp
        · simp [hx]
    change (∑A∈J,star (a.1 A)*s A)=_
    rw [hJ,Finset.sum_insert (by simp),h0,mul_zero,zero_add,Finset.sum_image]
    intro x hx y hy he
    simpa using he
  have hsingle:(∑x∈V,star (a.1 {x})*s {x})=∑x∈V,star (a.1 {x}-a.1 {(0,0)})*s {x}:=by
    simp only [star_sub,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,h1,mul_zero,sub_zero]
  rw [hdecomp,hsingle]
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  rw [add_mul,Finset.sum_mul,Finset.sum_mul]
  apply add_le_add
  · apply Finset.sum_le_sum;intro x hx'
    rw [norm_mul,norm_star]
    exact (mul_le_mul_of_nonneg_right (hBound x a ha) (norm_nonneg _)).trans_eq (by ring)
  · apply Finset.sum_le_sum;intro A hA
    rw [norm_mul,norm_star]
    have h:=actualPalmHigherDegreePointGraphEnergy ρ hρ hρ1 p hp hpos hx hy a ha A (Finset.mem_filter.mp hA).2
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by unfold K;ring)

#print axioms actualPalmFiniteCenteredSourceDual
end
end ASEPTwoPin
