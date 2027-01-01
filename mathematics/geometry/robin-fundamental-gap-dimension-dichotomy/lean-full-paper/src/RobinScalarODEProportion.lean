import RobinScalarODEUniqueness
noncomputable section
open Set
open scoped Topology
namespace RobinFull
set_option maxHeartbeats 1200000
theorem real_pair_ode_zero {a b : ℝ} {F P A B : ℝ→ℝ}
    (hA : ContinuousOn A (Ioo a b)) (hB : ContinuousOn B (Ioo a b))
    (hF : ∀ t∈Ioo a b,HasDerivAt F (A t*P t) t)
    (hP : ∀ t∈Ioo a b,HasDerivAt P (B t*F t) t)
    {x : ℝ} (hx : x∈Ioo a b) (hzF : F x=0) (hzP : P x=0) :
    ∀ y∈Ioo a b,F y=0 ∧ P y=0 := by
  intro y hy
  have hS : Icc (min x y) (max x y)⊆Ioo a b:=fun t ht=>⟨(lt_min hx.1 hy.1).trans_le ht.1,ht.2.trans_lt (max_lt hx.2 hy.2)⟩
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn ((hA.add hB).mono hS)
  apply real_pair_ode_zero_interval (a:=min x y) (b:=max x y) (A:=A) (B:=B)
    (fun t ht=>hF t (hS ht)) (fun t ht=>hP t (hS ht)) (C:=max C 0) (le_max_right _ _)
  · intro t ht
    exact (show |A t+B t|≤C from by simpa [Real.norm_eq_abs] using hC t ht).trans (le_max_left _ _)
  · exact ⟨min_le_left _ _,le_max_left _ _⟩
  · exact ⟨min_le_right _ _,le_max_right _ _⟩
  · exact hzF
  · exact hzP
theorem real_pair_ode_proportion {a b : ℝ} {F P G Q A B : ℝ→ℝ}
    (hA : ContinuousOn A (Ioo a b)) (hB : ContinuousOn B (Ioo a b))
    (hF : ∀ t∈Ioo a b,HasDerivAt F (A t*P t) t)
    (hP : ∀ t∈Ioo a b,HasDerivAt P (B t*F t) t)
    (hG : ∀ t∈Ioo a b,HasDerivAt G (A t*Q t) t)
    (hQ : ∀ t∈Ioo a b,HasDerivAt Q (B t*G t) t)
    {x : ℝ} (hx : x∈Ioo a b) (hn : F x≠0 ∨ P x≠0)
    (hdet : F x*Q x-G x*P x=0) :
    ∃ k : ℝ,∀ t∈Ioo a b,G t=k*F t ∧ Q t=k*P t := by
  obtain ⟨k,hkF,hkP⟩ : ∃ k : ℝ,G x=k*F x ∧ Q x=k*P x := by
    rcases hn with hn|hn
    · refine ⟨G x/F x,?_,?_⟩
      · field_simp
      · field_simp; nlinarith
    · refine ⟨Q x/P x,?_,?_⟩
      · field_simp; nlinarith
      · field_simp
  have hU (t:ℝ) (ht:t∈Ioo a b) : HasDerivAt (fun t=>G t-k*F t) (A t*(Q t-k*P t)) t := by
    convert (hG t ht).sub ((hF t ht).const_mul k) using 1 <;> ring
  have hV (t:ℝ) (ht:t∈Ioo a b) : HasDerivAt (fun t=>Q t-k*P t) (B t*(G t-k*F t)) t := by
    convert (hQ t ht).sub ((hP t ht).const_mul k) using 1 <;> ring
  refine ⟨k,fun t ht=>?_⟩
  have H:=real_pair_ode_zero hA hB hU hV hx (sub_eq_zero.mpr hkF) (sub_eq_zero.mpr hkP) t ht
  exact ⟨sub_eq_zero.mp H.1,sub_eq_zero.mp H.2⟩
#print axioms real_pair_ode_zero
#print axioms real_pair_ode_proportion
end RobinFull
