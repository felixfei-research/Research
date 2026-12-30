import ASEPGenericDyadicReconstruction
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepDyadicGridCell (n:ℕ)(t:ASEPBrownianInterval):
    ∃j:Fin (2^n),(j.val:ℝ)≤(2:ℝ)^n*t.val∧(2:ℝ)^n*t.val≤(j.val:ℝ)+1:=by
  let x:ℝ:=(2:ℝ)^n*t.val
  have hx:0≤x:=by unfold x;exact mul_nonneg (by positivity) t.property.1
  have hxm:x≤(2:ℝ)^n:=by unfold x; nlinarith [t.property.2,show 0≤(2:ℝ)^n by positivity]
  have hm:0<2^n:=by positivity
  by_cases h:x<(2:ℝ)^n
  · let j:=⌊x⌋₊
    have hj:(j:ℝ)≤x:=Nat.floor_le hx
    have hi:j<2^n:=by exact_mod_cast (hj.trans_lt h)
    exact ⟨⟨j,hi⟩,hj,(Nat.lt_floor_add_one x).le⟩
  · have he:x=(2:ℝ)^n:=le_antisymm hxm (le_of_not_gt h)
    refine ⟨⟨2^n-1,by omega⟩,?_,?_⟩
    · change ((2^n-1:ℕ):ℝ)≤x;rw [he];exact_mod_cast (Nat.sub_le (2^n) 1)
    · change x≤((2^n-1:ℕ):ℝ)+1;rw [he];exact_mod_cast (show 2^n≤2^n-1+1 by omega)
theorem asepDyadicRampWithinCell (n:ℕ)(t:ASEPBrownianInterval)(j k:Fin (2^n))
    (h1:(j.val:ℝ)≤(2:ℝ)^n*t.val)(h2:(2:ℝ)^n*t.val≤(j.val:ℝ)+1):
    asepDyadicRamp ((2:ℝ)^n*t.val-k.val)=if k.val<j.val then 1 else if k=j then (2:ℝ)^n*t.val-j.val else 0:=by
  unfold asepDyadicRamp
  by_cases h:k.val<j.val
  · have H:(k.val:ℝ)+1≤j.val:=by exact_mod_cast (Nat.succ_le_of_lt h)
    rw [if_pos h,min_eq_left (by linarith),max_eq_right (by norm_num)]
  · rw [if_neg h]
    by_cases he:k=j
    · subst k
      rw [if_pos rfl,min_eq_right (by linarith),max_eq_right (by linarith)]
    · have H:(j.val:ℝ)+1≤k.val:=by exact_mod_cast (Nat.succ_le_of_lt (show j.val<k.val from lt_of_le_of_ne (le_of_not_gt h) (fun h'=>he (Fin.ext h'.symm))))
      rw [if_neg he,min_eq_right (by linarith),max_eq_left (by linarith)]
theorem asepDyadicReconstructWithinCell (n:ℕ)(x:Fin (2^n)×Fin 2→ℝ)(k:Fin 2)(t:ASEPBrownianInterval)(j:Fin (2^n))
    (h1:(j.val:ℝ)≤(2:ℝ)^n*t.val)(h2:(2:ℝ)^n*t.val≤(j.val:ℝ)+1):
    asepDyadicReconstructAxis n x k t=
      (∑i:Fin (2^n),if i.val<j.val then x (i,k) else 0)+x (j,k)*((2:ℝ)^n*t.val-j.val):=by
  simp only [asepDyadicReconstructAxis,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,asepDyadicRampMap,ContinuousMap.coe_mk]
  simp_rw [asepDyadicRampWithinCell n t j _ h1 h2]
  have he(i:Fin (2^n)):x (i,k)*(if i.val<j.val then 1 else if i=j then (2:ℝ)^n*t.val-j.val else 0)=
    (if i.val<j.val then x (i,k) else 0)+(if i=j then x (i,k)*((2:ℝ)^n*t.val-j.val) else 0):=by
      by_cases h:i=j
      · subst i;simp
      · by_cases hlt:i.val<j.val <;> simp [h,hlt]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp
#print axioms asepDyadicGridCell
#print axioms asepDyadicRampWithinCell
#print axioms asepDyadicReconstructWithinCell
end
end ASEPTwoPin
