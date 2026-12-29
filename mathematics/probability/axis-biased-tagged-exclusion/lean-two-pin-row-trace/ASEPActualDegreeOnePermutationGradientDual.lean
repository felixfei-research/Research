import ASEPActualDegreeOnePermutationPairForms
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualScalarMoveEnergy (f:Site→ℂ) (e:Site≃Site):ℝ≥0∞:=
  ∑'a:Site,ENNReal.ofReal (‖f (e a)-f a‖^2)

theorem actualScalarMoveGradientDual (f g:Site→ℂ) (e:Site≃Site) (R:Finset Site) (hR:∀a∉R,g a=0):
    ENNReal.ofReal (‖actualScalarMoveGradientPair f g e‖^2)≤actualScalarMoveEnergy f e*actualScalarMoveEnergy g e:=by
  let K:=R∪R.map e.symm.toEmbedding
  have hz(a:Site)(ha:a∉K):g (e a)-g a=0:=by
    rw [hR a (fun hh=>ha (Finset.mem_union_left _ hh))]
    rw [hR (e a) (fun hh=>ha (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨e a,hh,by simp⟩))),sub_zero]
  unfold actualScalarMoveGradientPair
  rw [tsum_eq_sum (s:=K) (fun a ha=>by rw [hz a ha,star_zero,zero_mul])]
  have h:=norm_sum_le K (fun a=>star (g (e a)-g a)*(f (e a)-f a))
  simp only [norm_mul,norm_star] at h
  have hsq:‖∑a∈K,star (g (e a)-g a)*(f (e a)-f a)‖^2≤(∑a∈K,‖g (e a)-g a‖*‖f (e a)-f a‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>by positivity))).mpr h
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq K (fun a=>‖g (e a)-g a‖) (fun a=>‖f (e a)-f a‖)
  apply (ENNReal.ofReal_le_ofReal (hsq.trans hc)).trans
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),mul_comm]
  exact mul_le_mul' (ENNReal.sum_le_tsum K) (ENNReal.sum_le_tsum K)

theorem actualDegreeOneCompletedMoveEnergy (u:JointOrbitSeq) (j:TaggedShiftKind):
    actualScalarMoveEnergy (fun x=>u (actualPalmSiteIndex x)) (actualPalmSiteEquiv j)≤4*complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u):=by
  let f:=actualDegreeOneCloudCoeff u
  let k:=actualPalmReverseTagKind j
  have h:=actualPalmTaggedDifferenceEnergy k 1 f
  norm_num at h
  apply le_trans _ h
  unfold actualScalarMoveEnergy homogeneousSqMass
  have hi:Function.Injective (fun a:Site=>({a}:Finset Site)):=fun a b he=>Finset.singleton_inj.mp he
  apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective hi _)
  apply ENNReal.tsum_le_tsum
  intro a
  simp only [Finset.card_singleton,if_true,f]
  rw [actualDegreeOneTaggedDifferenceSingleton,show (actualPalmSiteEquiv k).symm=actualPalmSiteEquiv j by rw [actualPalmReverseTagEquiv,Equiv.symm_symm]]

theorem actualDegreeOneFlatMoveEnergy (u:JointOrbitSeq) (v:Site) (hv:neighbor 0 v):
    actualScalarMoveEnergy (fun x=>u (actualPalmSiteIndex x)) (Equiv.addRight v)≤complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u):=by
  unfold actualScalarMoveEnergy
  rw [actualDegreeOneCloudReferenceExact]
  have hclass:v=(1,0)∨v=(-1,0)∨v=(0,1)∨v=(0,-1):=by
    rcases v with ⟨x,y⟩
    change neighbor (0,0) (x,y) at hv
    simp [neighbor] at hv
    rcases hv with ⟨hx,hy⟩|⟨hy,hx⟩
    · subst x
      by_cases h:0≤y
      · rw [abs_of_nonneg h] at hy;have he:y=1:=by omega
        rw [he];norm_num
      · rw [abs_of_nonpos (by omega)] at hy;have he:y= -1:=by omega
        rw [he];norm_num
    · subst y
      by_cases h:0≤x
      · rw [abs_of_nonneg h] at hx;have he:x=1:=by omega
        rw [he];norm_num
      · rw [abs_of_nonpos (by omega)] at hx;have he:x= -1:=by omega
        rw [he];norm_num
  obtain ⟨i,hi⟩:∃i:Fin 4,∀a:Site,neighborAt a i=a+v:=by
    rcases hclass with rfl|rfl|rfl|rfl
    · exact ⟨0,fun a=>by rcases a with ⟨x,y⟩;simp [neighborAt,Prod.mk_add_mk]⟩
    · exact ⟨1,fun a=>by rcases a with ⟨x,y⟩;simp [neighborAt,Prod.mk_add_mk,sub_eq_add_neg]⟩
    · exact ⟨2,fun a=>by rcases a with ⟨x,y⟩;simp [neighborAt,Prod.mk_add_mk]⟩
    · exact ⟨3,fun a=>by rcases a with ⟨x,y⟩;simp [neighborAt,Prod.mk_add_mk,sub_eq_add_neg]⟩
  apply le_trans _ (le_mul_of_one_le_left' (by norm_num))
  apply ENNReal.tsum_le_tsum
  intro a
  rw [show (Equiv.addRight v) a=a+v by rfl,←hi a,norm_sub_rev]
  exact Finset.single_le_sum (f:=fun i:Fin 4=>ENNReal.ofReal (‖u (actualPalmSiteIndex a)-u (actualPalmSiteIndex (neighborAt a i))‖^2)) (fun _ _=>zero_le _) (Finset.mem_univ i)

#print axioms actualScalarMoveGradientDual
#print axioms actualDegreeOneCompletedMoveEnergy
#print axioms actualDegreeOneFlatMoveEnergy
end
end ASEPTwoPin
