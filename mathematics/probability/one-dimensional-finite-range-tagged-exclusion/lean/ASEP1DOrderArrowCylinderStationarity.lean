import ASEP1DOrderArrowDirectionalBalance
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def orderCylinderSupport (V:Finset ℤ) (F:(ℤ→Bool)→ℝ):Prop:=
  ∀η ξ:ℤ→Bool,(∀x∈V,η x=ξ x)→F η=F ξ
theorem weightedOccupancyIntegral_equal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (hS:orderCylinderSupport V F) (x y:ℤ)
    (hx:x≠0) (hy:y≠0) (hxV:squeeze x∉V) (hyV:squeeze y∉V):
    (∫η,(occupationInt (palmOccupation η) x:ℝ)*F η ∂palmMeasure ρ hρ hρ1)=
      ∫η,(occupationInt (palmOccupation η) y:ℝ)*F η ∂palmMeasure ρ hρ hρ1:=by
  let e:=Equiv.swap (squeeze x) (squeeze y)
  let f:=fun η:ℤ→Bool=>η∘e
  have hf:Measurable f:=measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have hInv:∀η,F (f η)=F η:=by
    intro η;apply hS;intro k hk
    unfold f e;change η (Equiv.swap (squeeze x) (squeeze y) k)=η k
    have hkx:k≠squeeze x:=fun he=>hxV (he ▸ hk)
    have hky:k≠squeeze y:=fun he=>hyV (he ▸ hk)
    rw [Equiv.swap_apply_of_ne_of_ne hkx hky]
  let g:=fun η=>(occupationInt (palmOccupation η) x:ℝ)*F η
  have hg:Measurable g:=by
    unfold g;apply Measurable.mul _ hF
    unfold occupationInt
    exact (Measurable.of_discrete : Measurable (fun n:ℤ=>(n:ℝ))).comp ((Measurable.of_discrete : Measurable (fun b:Bool=>if b then (1:ℤ) else 0)).comp (palmOccupation_eval_measurable x))
  have H:=integral_map (μ:=palmMeasure ρ hρ hρ1) hf.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable
  rw [show Measure.map f (palmMeasure ρ hρ hρ1)=palmMeasure ρ hρ hρ1 from linePermutation_preservesPalm ρ hρ hρ1 e] at H
  rw [H]
  apply integral_congr_ae;apply Eventually.of_forall;intro η
  unfold g
  dsimp only
  rw [hInv η]
  have he:palmOccupation (f η) x=palmOccupation η y:=by
    unfold palmOccupation f e
    rw [if_neg hx,if_neg hy]
    change η (Equiv.swap (squeeze x) (squeeze y) (squeeze x))=η (squeeze y)
    rw [Equiv.swap_apply_left]
  rw [show occupationInt (palmOccupation (f η)) x=occupationInt (palmOccupation η) y by unfold occupationInt;rw [he]]
theorem intervalBoundary_card (R z:ℤ):
    ((Finset.Icc (-R) R)\(Finset.Icc (-R+z) (R+z))).card=
      ((Finset.Icc (-R+z) (R+z))\(Finset.Icc (-R) R)).card:=by
  let I:=Finset.Icc (-R) R
  let J:=Finset.Icc (-R+z) (R+z)
  have hJ:I.map (intTranslate z).toEmbedding=J:=by
    ext x;constructor
    · intro hx;obtain ⟨u,hu,he⟩:=Finset.mem_map.mp hx;change z+u=x at he
      unfold I J at *;rw [Finset.mem_Icc] at hu ⊢;omega
    · intro hx;apply Finset.mem_map.mpr;refine ⟨x-z,?_,?_⟩
      · unfold I J at *;rw [Finset.mem_Icc] at hx ⊢;omega
      · change z+(x-z)=x;omega
  have hc:I.card=J.card:=by rw [←hJ,Finset.card_map]
  change (I\J).card=(J\I).card
  have H1:=Finset.card_sdiff_add_card_inter I J
  have H2:=Finset.card_sdiff_add_card_inter J I
  rw [Finset.inter_comm J I] at H2
  omega
theorem orderArrowBoundary_zero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (hS:orderCylinderSupport V F) (R z:ℤ)
    (hR:|z|<R) (hV:∀x∈V,|unsqueeze x|<R-|z|):
    (∑v∈Finset.Icc (-R+z) (R+z),∫η,(occupationInt (palmOccupation η) v:ℝ)*F η ∂palmMeasure ρ hρ hρ1)-
      (∑u∈Finset.Icc (-R) R,∫η,(occupationInt (palmOccupation η) u:ℝ)*F η ∂palmMeasure ρ hρ hρ1)=0:=by
  let I:=Finset.Icc (-R) R
  let J:=Finset.Icc (-R+z) (R+z)
  let f:=fun x:ℤ=>∫η,(occupationInt (palmOccupation η) x:ℝ)*F η ∂palmMeasure ρ hρ hρ1
  have hnear (x:ℤ) (hx:x∈I\J∨x∈J\I):R-|z|≤|x|:=by
    unfold I J at hx
    rcases hx with hx|hx
    · obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hx
      rw [Finset.mem_Icc] at h1 h2
      by_contra H
      have h:=abs_lt.mp (lt_of_not_ge H)
      have hz1:=le_abs_self z
      have hz2:=neg_abs_le z
      omega
    · obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hx
      rw [Finset.mem_Icc] at h1 h2
      by_contra H
      have h:=abs_lt.mp (lt_of_not_ge H)
      have ha:=abs_nonneg z
      omega
  have hfar (x:ℤ) (hx:x∈I\J∨x∈J\I):x≠0∧squeeze x∉V:=by
    have H:=hnear x hx
    have hn:x≠0:=by intro he;rw [he,abs_zero] at H;omega
    refine ⟨hn,?_⟩
    intro hv
    have Hv:=hV (squeeze x) hv
    rw [unsqueeze_squeeze x hn] at Hv
    omega
  let w:=R+|z|+1
  have hw:w≠0:=by unfold w;have hz0:=abs_nonneg z;omega
  have hwV:squeeze w∉V:=by
    intro H
    have H':=hV (squeeze w) H
    rw [unsqueeze_squeeze _ hw,abs_of_pos (by unfold w;have hz0:=abs_nonneg z;omega)] at H'
    unfold w at H';have hz0:=abs_nonneg z;omega
  have he:∀x,x∈I\J∨x∈J\I→f x=f w:=fun x hx=>weightedOccupancyIntegral_equal ρ hρ hρ1 V F hF hS x w (hfar x hx).1 hw (hfar x hx).2 hwV
  change (∑v∈J,f v)-(∑u∈I,f u)=0
  have h1:∑u∈I,f u=(∑u∈I\J,f u)+(∑u∈I∩J,f u):=by rw [←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
  have h2:∑v∈J,f v=(∑v∈J\I,f v)+(∑v∈I∩J,f v):=by rw [Finset.inter_comm I J,←Finset.sum_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
  rw [h1,h2]
  have E1:(∑u∈I\J,f u)=((I\J).card:ℝ)*f w:=by rw [Finset.sum_congr rfl (fun x hx=>he x (Or.inl hx))];simp [nsmul_eq_mul]
  have E2:(∑v∈J\I,f v)=((J\I).card:ℝ)*f w:=by rw [Finset.sum_congr rfl (fun x hx=>he x (Or.inr hx))];simp [nsmul_eq_mul]
  rw [E1,E2,intervalBoundary_card R z]
  ring
theorem orderArrowCylinder_stationary (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset ℤ)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (hS:orderCylinderSupport V F) (C:ℝ) (hC:∀η,|F η|≤C)
    (R z:ℤ) (hR:3*|z|≤R) (hR':|z|<R) (hV:∀x∈V,|unsqueeze x|<R-|z|):
    (∑u∈Finset.Icc (-R) R,∫η in orderArrowGateSet u z,F (orderArrowUpdate η u z) ∂palmMeasure ρ hρ hρ1)-
      (∑u∈Finset.Icc (-R) R,∫η in orderArrowGateSet u z,F η ∂palmMeasure ρ hρ hρ1)=0:=by
  rw [orderArrowDirectionalBoundary ρ hρ hρ1 R z hR F hF C hC]
  exact orderArrowBoundary_zero ρ hρ hρ1 V F hF hS R z hR' hV
#print axioms weightedOccupancyIntegral_equal
#print axioms intervalBoundary_card
#print axioms orderArrowBoundary_zero
#print axioms orderArrowCylinder_stationary
end
end ASEP1D
