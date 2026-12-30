import ASEP1DInitialRayGaussianSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem initialRayBlock_disjoint (m:ℕ→ℕ) (hm:Monotone m) (M:ℕ):
    (↑(Finset.range M):Set ℕ).PairwiseDisjoint (fun i=>Finset.Ico (m i) (m (i+1))):=by
  intro i hi j hj hij
  change Disjoint (Finset.Ico (m i) (m (i+1))) (Finset.Ico (m j) (m (j+1)))
  rw [Finset.disjoint_left]
  intro r hri hrj
  rw [Finset.mem_Ico] at hri hrj
  rcases lt_or_gt_of_ne hij with h|h
  · have hle : i + 1 ≤ j :=by omega
    have H:=hm hle
    omega
  · have hle : j + 1 ≤ i :=by omega
    have H:=hm hle
    omega
theorem initialRayBlockGaussian_bound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (positive:Bool) (m:ℕ→ℕ) (hm:Monotone m)
    (M:ℕ) (w:ℕ→ℝ) (hw:∀i∈Finset.range M,|w i|≤1):
    ‖(∫η,asepCharacteristicPhase (∑i∈Finset.range M,w i*(initialRaySum ρ η positive (m (i+1))-initialRaySum ρ η positive (m i)))∂palmMeasure ρ hρ hρ1)-
       (Real.exp (-(ρ*(1-ρ)/2)*(∑i∈Finset.range M,((m (i+1)-m i:ℕ):ℝ)*(w i)^2)):ℂ)‖≤
      5*(∑i∈Finset.range M,((m (i+1)-m i:ℕ):ℝ)*|w i|^3):=by
  let J:=fun i=>Finset.Ico (m i) (m (i+1))
  let V:Finset ℕ:=(Finset.range M).biUnion J
  let s:ℝ:=if positive then -1 else 1
  let W:=fun j:ℕ=>∑i∈Finset.range M,if j∈J i then s*w i else 0
  have hs:|s|=1:=by unfold s;split_ifs <;> norm_num
  have hW(i:ℕ)(hi:i∈Finset.range M)(j:ℕ)(hj:j∈J i):W j=s*w i:=by
    unfold W
    rw [Finset.sum_eq_single i]
    · rw [if_pos hj]
    · intro k hk hki
      apply if_neg
      intro h
      have hdis:=initialRayBlock_disjoint m hm M hk hi hki
      exact Finset.disjoint_left.mp hdis h hj
    · exact fun h=>False.elim (h hi)
  have hWV:∀j∈V,|W j|≤1:=by
    intro j hj
    obtain ⟨i,hi,hji⟩:=Finset.mem_biUnion.mp hj
    rw [hW i hi j hji,abs_mul,hs,one_mul]
    exact hw i hi
  have H:=initialRayGaussianSum_bound ρ hρ hρ1 positive V W hWV
  have hPhase(η:ℤ→Bool):(∑j∈V,W j*labCenteredOcc ρ η (initialRayIndex positive j))=
    ∑i∈Finset.range M,w i*(initialRaySum ρ η positive (m (i+1))-initialRaySum ρ η positive (m i)):=by
    unfold V
    rw [Finset.sum_biUnion (initialRayBlock_disjoint m hm M)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show ∑j∈J i,W j*labCenteredOcc ρ η (initialRayIndex positive j)=∑j∈J i,(s*w i)*labCenteredOcc ρ η (initialRayIndex positive j) by apply Finset.sum_congr rfl;intro j hj;rw [hW i hi j hj],←Finset.mul_sum]
    unfold J initialRaySum
    rw [Finset.sum_Ico_eq_sub _ (hm (Nat.le_succ i))]
    change (s*w i)*_=w i*(s*_-s*_)
    ring
  have hSq:(∑j∈V,(W j)^2)=∑i∈Finset.range M,((m (i+1)-m i:ℕ):ℝ)*(w i)^2:=by
    unfold V
    rw [Finset.sum_biUnion (initialRayBlock_disjoint m hm M)]
    apply Finset.sum_congr rfl
    intro i hi
    have hsq:s^2=1:=by rw [←sq_abs s,hs];norm_num
    rw [show ∑j∈J i,(W j)^2=∑j∈J i,(w i)^2 by apply Finset.sum_congr rfl;intro j hj;rw [hW i hi j hj,mul_pow,hsq,one_mul],Finset.sum_const,nsmul_eq_mul]
    unfold J
    rw [Nat.card_Ico]
  have hCu:(∑j∈V,|W j|^3)=∑i∈Finset.range M,((m (i+1)-m i:ℕ):ℝ)*|w i|^3:=by
    unfold V
    rw [Finset.sum_biUnion (initialRayBlock_disjoint m hm M)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show ∑j∈J i,|W j|^3=∑j∈J i,|w i|^3 by apply Finset.sum_congr rfl;intro j hj;rw [hW i hi j hj,abs_mul,hs,one_mul],Finset.sum_const,nsmul_eq_mul]
    unfold J
    rw [Nat.card_Ico]
  simp_rw [hPhase,hSq,hCu] at H
  exact H
#print axioms initialRayBlock_disjoint
#print axioms initialRayBlockGaussian_bound
end
end ASEP1D
