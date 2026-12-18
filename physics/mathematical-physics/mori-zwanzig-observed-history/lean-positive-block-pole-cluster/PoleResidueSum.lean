import PoleLaurentLoop
noncomputable section
set_option maxHeartbeats 1000000
namespace MZPoleCluster
open Set Filter Function Complex Metric
open scoped BigOperators Topology Real
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem finite_residue_sum (F : ℂ→V) (c : ℂ) (r : ℝ) (hr : 0<r)
    (S : Finset ℂ) (hS : ↑S ⊆ ball c r)
    (hf : ∀ z∈closedBall c r, z∉S → AnalyticAt ℂ F z)
    (hm : ∀ z∈S, MeromorphicAt F z) :
    ∃ (n : ℂ→ℕ) (v : ℂ→ℕ→V),
      (∀ z∈S, ∃ b : ℂ→V, AnalyticAt ℂ b z ∧
        ∀ᶠ w in 𝓝[≠] z, F w = principalPart z (n z) (v z) w + b w) ∧
      (∮ z in C(c,r), F z) = (2*π*Complex.I:ℂ) •
        ∑ a ∈ S, if n a=0 then 0 else v a (n a-1) := by
  classical
  have H (a : ℂ) : ∃ (n : ℕ) (v : ℕ→V) (b : ℂ→V), a∈S →
      AnalyticAt ℂ b a ∧ ∀ᶠ z in 𝓝[≠] a, F z = principalPart a n v z + b z := by
    by_cases h : a∈S
    · obtain ⟨n,v,b,H⟩ := meromorphic_principal_part (hm a h)
      exact ⟨n,v,b,fun _ => H⟩
    · exact ⟨0,0,0,fun h' => (h h').elim⟩
  choose n v b Hb using H
  refine ⟨n,v,fun a ha => ⟨b a,Hb a ha⟩,?_⟩
  let P : ℂ→ℂ→V := fun a z => principalPart a (n a) (v a) z
  have Pa (a z : ℂ) (h : z≠a) : AnalyticAt ℂ (P a) z := by
    unfold P principalPart
    apply Finset.analyticAt_fun_sum
    intro j _
    exact (((analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr h)).smul analyticAt_const)
  let R : ℂ→V := fun z => if z∈S then b z z - ∑ a ∈ S.erase z, P a z
    else F z - ∑ a ∈ S, P a z
  have RI : AnalyticOnNhd ℂ R (closedBall c r) := by
    intro z hz
    by_cases h : z∈S
    · have B : AnalyticAt ℂ (fun w => b z w - ∑ a ∈ S.erase z, P a w) z :=
        (Hb z h).1.sub (Finset.analyticAt_fun_sum _ (fun a ha => Pa a z
          (Ne.symm (Finset.ne_of_mem_erase ha))))
      apply B.congr
      have hnear : ∀ᶠ w in 𝓝 z, w ∉ S.erase z :=
        (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      have hl := eventually_nhdsWithin_iff.mp (Hb z h).2
      filter_upwards [hnear,hl] with w hw hfw
      by_cases e : w=z
      · subst w
        simp [R,h]
      · have hwS : w∉S := fun hs => hw (Finset.mem_erase.mpr ⟨e,hs⟩)
        have eq := hfw (show w∈({z}ᶜ : Set ℂ) from e)
        have heq := Finset.sum_erase_add (f := fun a => P a w) _ h
        have hh : F w=P z w+b z w := eq
        show b z w-∑ a ∈ S.erase z,P a w = R w
        simp only [R,if_neg hwS]
        rw [hh,← heq]
        abel
    · have B : AnalyticAt ℂ (fun w => F w - ∑ a ∈ S, P a w) z :=
        (hf z hz h).sub (Finset.analyticAt_fun_sum _ (fun a ha => Pa a z (by intro e; exact h (e.symm ▸ ha))))
      apply B.congr
      have hh : ∀ᶠ w in 𝓝 z, w∉S := (S.finite_toSet.isClosed.isOpen_compl.mem_nhds h)
      filter_upwards [hh] with w hw
      simp [R,hw]
  have he (z : ℂ) (hz : z∈sphere c r) : z∉S := by
    intro h
    exact (mem_ball.mp (hS h)).ne (mem_sphere.mp hz)
  have hR0 := Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hr.le Set.countable_empty RI.continuousOn
    (fun z hz => (RI z (ball_subset_closedBall hz.1)).differentiableAt)
  have hsInt (s : Finset ℂ) (hsub : s⊆S) :
      (∮ z in C(c,r), ∑ a ∈ s, P a z) = ∑ a ∈ s, (∮ z in C(c,r), P a z) := by
    have HH (a : ℂ) (ha : a∈S) : ContinuousOn (P a) (sphere c r) := fun z hz =>
      (Pa a z (by intro e; exact he z hz (e.symm ▸ ha))).continuousAt.continuousWithinAt
    induction s using Finset.induction_on with
    | empty => simp [circleIntegral]
    | insert a s ha IH =>
      have ha' : a∈S := hsub (Finset.mem_insert_self _ _)
      have hss : s⊆S := fun j hj => hsub (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert ha]
      rw [circleIntegral.integral_add ((HH a ha').circleIntegrable hr.le)
        ((continuousOn_finset_sum _ fun j hj => HH j (hss hj)).circleIntegrable hr.le),IH hss]
  rw [circleIntegral.integral_congr hr.le (g:=fun z => R z+∑ a ∈ S, P a z)]
  · rw [circleIntegral.integral_add, hR0, zero_add, hsInt S (by simp), Finset.smul_sum]
    · exact Finset.sum_congr rfl fun a ha => principal_circle (hS ha) _ _
    · exact (RI.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
    · exact (continuousOn_finset_sum _ fun a ha => fun z hz =>
          (Pa a z (by intro e; exact he z hz (e.symm ▸ ha))).continuousAt.continuousWithinAt).circleIntegrable hr.le
  · intro z hz
    simp [R,he z hz]
#print axioms finite_residue_sum
end MZPoleCluster
