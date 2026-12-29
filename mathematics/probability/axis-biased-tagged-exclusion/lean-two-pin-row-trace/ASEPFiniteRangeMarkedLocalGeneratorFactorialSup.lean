import ASEPFiniteRangeMarkedLocalGeneratorLinear
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1200000

theorem asepFiniteRangeMarkedLocalGeneratorFactorialSup (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (k m:ℕ) (V:Finset Site) (hV:V.card≤2*m) (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (η:ASEPFiniteRangeMarkedState D):
    ‖(asepFiniteRangeMarkedLocalGeneratorLinear D p S ^ k) F η‖≤
      ((8*(∑i∈D,p i))^k*((m+k).factorial:ℝ)/(m.factorial:ℝ))*M:=by
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D p S
  let A:=∑i∈D,p i
  have hA:0≤A:=Finset.sum_nonneg (fun i _=>hp i)
  have hM0:0≤M:=(norm_nonneg _).trans (hM η)
  induction k generalizing m V F η with
  | zero=>simpa [L,Nat.factorial_ne_zero] using hM η
  | succ k ih=>
    let C:=((8*A)^k*((m+1+k).factorial:ℝ)/((m+1).factorial:ℝ))*M
    have hC:0≤C:=by unfold C;positivity
    have hbranch:∀a:ASEPFiniteRangeArrowMark,∀b:Bool,‖(L^k) (asepFiniteRangeMarkedBranch D a b F) η‖≤C:=by
      intro a b
      apply ih (m+1) (asepFiniteRangeArrowBranchSupport V a b) _ _ (asepFiniteRangeMarkedBranchSupport D V a F hF b)
        (fun ξ=>asepFiniteRangeMarkedBranchBound D a F M hM b ξ)
      have hc:=asepFiniteRangeArrowBranchSupportCard V a b
      omega
    have hdiff:∀a:ASEPFiniteRangeArrowMark,‖(L^k) (asepFiniteRangeMarkedBranch D a true F-asepFiniteRangeMarkedBranch D a false F) η‖≤2*C:=by
      intro a
      rw [map_sub,Pi.sub_apply]
      exact (norm_sub_le _ _).trans (by linarith [hbranch a true,hbranch a false])
    change ‖(L^(k+1)) F η‖≤_
    rw [pow_succ,Module.End.mul_apply,asepFiniteRangeMarkedLocalGeneratorLinearBranches D p S V F hF]
    simp only [map_sum,map_smul,map_add,map_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,smul_eq_mul]
    have H:∀i:Site,‖(∑x∈(S i∩actualPalmBulkAffectedSites V i),
            ((L^k) (asepFiniteRangeMarkedBranch D (i,some x) true F) η-(L^k) (asepFiniteRangeMarkedBranch D (i,some x) false F) η))+
          ((L^k) (asepFiniteRangeMarkedBranch D (i,none) true F) η-(L^k) (asepFiniteRangeMarkedBranch D (i,none) false F) η)‖≤
        (8*((m+1:ℕ):ℝ))*C:=by
      intro i
      let I:=S i∩actualPalmBulkAffectedSites V i
      have hi:I.card≤4*m:=(Finset.card_le_card Finset.inter_subset_right).trans
        ((actualPalmBulkAffectedCardBound V _).trans (by omega))
      have hcount:(I.card:ℝ)≤4*(m:ℝ):=by exact_mod_cast hi
      calc
        _≤‖∑x∈I,((L^k) (asepFiniteRangeMarkedBranch D (i,some x) true F) η-(L^k) (asepFiniteRangeMarkedBranch D (i,some x) false F) η)‖+2*C:=
          (norm_add_le _ _).trans (add_le_add_left (by simpa only [map_sub,Pi.sub_apply] using hdiff (i,none)) _)
        _≤(∑x∈I,‖(L^k) (asepFiniteRangeMarkedBranch D (i,some x) true F) η-(L^k) (asepFiniteRangeMarkedBranch D (i,some x) false F) η‖)+2*C:=
          add_le_add_right (norm_sum_le _ _) _
        _≤(∑x∈I,2*C)+2*C:=add_le_add_right (Finset.sum_le_sum (fun x hx=>by simpa only [map_sub,Pi.sub_apply] using hdiff (i,some x))) _
        _=(I.card:ℝ)*(2*C)+2*C:=by rw [Finset.sum_const,nsmul_eq_mul]
        _≤_:=by push_cast; nlinarith
    calc
      _≤∑i∈D,(p i)*(8*((m+1:ℕ):ℝ))*C:=by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
        exact (mul_le_mul_of_nonneg_left (H i) (hp i)).trans_eq (by ring)
      _=8*A*((m+1:ℕ):ℝ)*C:=by unfold A;rw [←Finset.sum_mul,←Finset.sum_mul];ring
      _=_:=by
        unfold C
        rw [pow_succ,show m+(k+1)=m+1+k by omega,Nat.factorial_succ]
        push_cast
        have hm:(m.factorial:ℝ)≠0:=by positivity
        have hm1:(m:ℝ)+1≠0:=by positivity
        field_simp
        unfold A
        ring

#print axioms asepFiniteRangeMarkedLocalGeneratorFactorialSup
end
end ASEPTwoPin
