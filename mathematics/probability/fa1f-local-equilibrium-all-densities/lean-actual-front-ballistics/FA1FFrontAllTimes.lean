import FA1FFrontStrongLimit
open Filter
open scoped Topology
noncomputable section
namespace FA1FFront

lemma liftedFrontOperator_add (N : ℕ) {q s t : ℝ} (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t)
    (f : FrontContinuumObs) :
    liftedFrontOperator N hq hQ (add_nonneg hs ht) f =
      liftedFrontOperator N hq hQ hs (liftedFrontOperator N hq hQ ht f) := by
  ext x
  change liftedFrontSemigroup N q (s+t) f x =
    liftedFrontSemigroup N q s (liftedFrontSemigroup N q t f) x
  unfold liftedFrontSemigroup
  rw [finiteFrontSemigroup_add,ContinuousLinearMap.mul_apply]
  have E : ((fun x=>(finiteFrontSemigroup N q t) (f ∘ extendState N) (restrictState N x)) ∘ extendState N) =
      (finiteFrontSemigroup N q t) (f ∘ extendState N) := by
    funext u
    simp only [Function.comp_apply,restrict_extend]
  rw [E]

lemma front_operator_sequence_comp {q s t : ℝ} (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t)
    (f g h : FrontContinuumObs)
    (T : Tendsto (fun N=>liftedFrontOperator N hq hQ ht f) atTop (𝓝 g))
    (S : Tendsto (fun N=>liftedFrontOperator N hq hQ hs g) atTop (𝓝 h)) :
    Tendsto (fun N=>liftedFrontOperator N hq hQ (add_nonneg hs ht) f) atTop (𝓝 h) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp T (ε/2) (by positivity),
    Metric.tendsto_nhds.mp S (ε/2) (by positivity)] with N hn hn'
  rw [liftedFrontOperator_add N hq hQ hs ht]
  have K := (dist_triangle (liftedFrontOperator N hq hQ hs (liftedFrontOperator N hq hQ ht f))
    (liftedFrontOperator N hq hQ hs g) h).trans
    (add_le_add_right (liftedFrontOperator_dist N hq hQ hs _ _) _)
  linarith

theorem actual_front_all_time_strong_limit {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) :
    ∃ g : FrontContinuumObs, Tendsto (fun N=>liftedFrontOperator N hq hQ ht f) atTop (𝓝 g) := by
  have D (s : ℝ) (hs : 0≤s) (hs' : s<1/2) (n : ℕ) :
      ∃ g : FrontContinuumObs, Tendsto
        (fun N=>liftedFrontOperator (t:=(n:ℝ)*s) N hq hQ (mul_nonneg (Nat.cast_nonneg n) hs) f)
        atTop (𝓝 g) := by
    induction n with
    | zero =>
      have K := actual_front_short_time_strong_limit (t:=0) hq hQ (by norm_num) (by norm_num) f
      simpa only [Nat.cast_zero,zero_mul] using K
    | succ n hn =>
      obtain ⟨g,T⟩ := hn
      obtain ⟨h,S⟩ := actual_front_short_time_strong_limit hq hQ hs hs' g
      have K := front_operator_sequence_comp hq hQ hs (mul_nonneg (Nat.cast_nonneg n) hs) f g h T S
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

def actualFrontOperator {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) : FrontContinuumObs :=
  limUnder atTop (fun N=>liftedFrontOperator N hq hQ ht f)

lemma actualFrontOperator_tendsto {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) :
    Tendsto (fun N=>liftedFrontOperator N hq hQ ht f) atTop (𝓝 (actualFrontOperator hq hQ ht f)) := by
  obtain ⟨g,G⟩ := actual_front_all_time_strong_limit hq hQ ht f
  unfold actualFrontOperator
  rwa [G.limUnder_eq]

theorem actualFrontOperator_semigroup {q s t : ℝ} (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ht : 0≤t)
    (f : FrontContinuumObs) :
    actualFrontOperator hq hQ (add_nonneg hs ht) f =
      actualFrontOperator hq hQ hs (actualFrontOperator hq hQ ht f) :=
  tendsto_nhds_unique (actualFrontOperator_tendsto hq hQ (add_nonneg hs ht) f)
    (front_operator_sequence_comp hq hQ hs ht _ _ _
      (actualFrontOperator_tendsto hq hQ ht f) (actualFrontOperator_tendsto hq hQ hs _))

#print axioms actualFrontOperator_semigroup
end FA1FFront
