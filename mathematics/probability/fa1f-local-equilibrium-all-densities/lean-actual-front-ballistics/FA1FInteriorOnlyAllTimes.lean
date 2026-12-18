import FA1FInteriorOnlyStrongLimit
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

lemma liftedInteriorOperator_add (N : ℕ) {q s t : ℝ} (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t)
    (f : FrontContinuumObs) :
    liftedInteriorOperator N hq hQ (add_nonneg hs ht) f =
      liftedInteriorOperator N hq hQ hs (liftedInteriorOperator N hq hQ ht f) := by
  ext x
  change liftedInteriorSemigroup N q (s+t) f x =
    liftedInteriorSemigroup N q s (liftedInteriorSemigroup N q t f) x
  unfold liftedInteriorSemigroup
  rw [finiteInteriorSemigroup_add,ContinuousLinearMap.mul_apply]
  have E : ((fun x=>(finiteInteriorSemigroup N q t) (f ∘ extendState N) (restrictState N x)) ∘ extendState N) =
      (finiteInteriorSemigroup N q t) (f ∘ extendState N) := by
    funext u
    simp only [Function.comp_apply,restrict_extend]
  rw [E]

lemma interior_operator_sequence_comp {q s t : ℝ} (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t)
    (f g h : FrontContinuumObs)
    (T : Tendsto (fun N=>liftedInteriorOperator N hq hQ ht f) atTop (𝓝 g))
    (S : Tendsto (fun N=>liftedInteriorOperator N hq hQ hs g) atTop (𝓝 h)) :
    Tendsto (fun N=>liftedInteriorOperator N hq hQ (add_nonneg hs ht) f) atTop (𝓝 h) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp T (ε/2) (by positivity),
    Metric.tendsto_nhds.mp S (ε/2) (by positivity)] with N hn hn'
  rw [liftedInteriorOperator_add N hq hQ hs ht]
  have K := (dist_triangle (liftedInteriorOperator N hq hQ hs (liftedInteriorOperator N hq hQ ht f))
    (liftedInteriorOperator N hq hQ hs g) h).trans
    (add_le_add_right (liftedInteriorOperator_dist N hq hQ hs _ _) _)
  linarith

theorem actual_interior_all_time_strong_limit {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) :
    ∃ g : FrontContinuumObs, Tendsto (fun N=>liftedInteriorOperator N hq hQ ht f) atTop (𝓝 g) := by
  have D (s : ℝ) (hs : 0≤s) (hs' : s<1/2) (n : ℕ) :
      ∃ g : FrontContinuumObs, Tendsto
        (fun N=>liftedInteriorOperator (t:=(n:ℝ)*s) N hq hQ (mul_nonneg (Nat.cast_nonneg n) hs) f)
        atTop (𝓝 g) := by
    induction n with
    | zero =>
      have K := actual_interior_short_time_strong_limit (t:=0) hq hQ (by norm_num) (by norm_num) f
      simpa only [Nat.cast_zero,zero_mul] using K
    | succ n hn =>
      obtain ⟨g,T⟩ := hn
      obtain ⟨h,S⟩ := actual_interior_short_time_strong_limit hq hQ hs hs' g
      have K := interior_operator_sequence_comp hq hQ hs (mul_nonneg (Nat.cast_nonneg n) hs) f g h T S
      have E : s+(n:ℝ)*s=(n.succ:ℝ)*s := by push_cast; ring
      exact ⟨h,by simpa only [E] using K⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2*t)
  have HP : (0:ℝ)<n+1 := by positivity
  let δ := t/(n+1:ℝ)
  have hδ : 0≤δ := div_nonneg ht HP.le
  have hδ' : δ<1/2 := (div_lt_iff₀ HP).2 (by linarith)
  obtain ⟨g,G⟩ := D δ hδ hδ' (n+1)
  have E : ((n+1:ℕ):ℝ)*δ=t := by
    unfold δ
    push_cast
    field_simp
  exact ⟨g,by simpa only [E] using G⟩

def actualInteriorOperator {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) : FrontContinuumObs :=
  limUnder atTop (fun N=>liftedInteriorOperator N hq hQ ht f)

lemma actualInteriorOperator_tendsto {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) :
    Tendsto (fun N=>liftedInteriorOperator N hq hQ ht f) atTop (𝓝 (actualInteriorOperator hq hQ ht f)) := by
  obtain ⟨g,G⟩ := actual_interior_all_time_strong_limit hq hQ ht f
  unfold actualInteriorOperator
  rwa [G.limUnder_eq]

theorem actualInteriorOperator_semigroup {q s t : ℝ} (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t)
    (f : FrontContinuumObs) :
    actualInteriorOperator hq hQ (add_nonneg hs ht) f =
      actualInteriorOperator hq hQ hs (actualInteriorOperator hq hQ ht f) :=
  tendsto_nhds_unique (actualInteriorOperator_tendsto hq hQ (add_nonneg hs ht) f)
    (interior_operator_sequence_comp hq hQ hs ht _ _ _
      (actualInteriorOperator_tendsto hq hQ ht f) (actualInteriorOperator_tendsto hq hQ hs _))

#print axioms actualInteriorOperator_semigroup
end FA1FFront
