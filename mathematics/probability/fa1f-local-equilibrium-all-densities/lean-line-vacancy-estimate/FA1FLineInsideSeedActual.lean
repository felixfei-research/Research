import FA1FLineCylinderLimit
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def ballSites (j : ℤ) (r : ℕ) : Finset ℤ := Finset.Icc (j-r) (j+r)

lemma mem_ballSites (j k : ℤ) (r : ℕ) : k∈ballSites j r ↔ Int.natAbs (k-j)≤r := by
  rw [ballSites,Finset.mem_Icc]
  omega

def healthyObs (S : Finset ℤ) : LayoutObs :=
  BoundedContinuousFunction.mkOfCompact
  ⟨fun x=>∏ i∈S, if x i=false then 1 else 0,
    continuous_finset_prod S (fun i _ => (continuous_of_discreteTopology :
      Continuous (fun v : Bool=>if v=false then (1:ℝ) else 0)).comp (continuous_apply i))⟩

lemma healthyObs_depends (S : Finset ℤ) : DependsOn (healthyObs S) S := by
  intro x y h
  change (∏ i∈S, if x i=false then (1:ℝ) else 0) = ∏ i∈S, if y i=false then (1:ℝ) else 0
  exact Finset.prod_congr rfl (fun i hi=>by rw [h i hi])

lemma healthyObs_exact (j : ℤ) (r : ℕ) (x : Layout) :
    healthyObs (ballSites j r) x = if ballHealthy j r x then 1 else 0 := by
  classical
  by_cases H : ballHealthy j r x
  · rw [if_pos H]
    change (∏ i∈ballSites j r, if x i=false then (1:ℝ) else 0) = _
    exact Finset.prod_eq_one (fun i hi=>if_pos (H i ((mem_ballSites j i r).mp hi)))
  · rw [if_neg H]
    unfold ballHealthy at H
    push_neg at H
    obtain ⟨i,hi,hx⟩ := H
    change (∏ i∈ballSites j r, if x i=false then (1:ℝ) else 0) = _
    exact Finset.prod_eq_zero ((mem_ballSites j i r).mpr hi) (if_neg hx)

lemma runMasked_all (l : List Ring) (x : Layout) : runMasked (fun _=>true) l x=run l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change runMasked (fun _=>true) l (maskedRefresh (fun _=>true) a x)=_
    rw [ih]
    rfl

lemma lineBoxOperator_all_tape (N : ℕ) (q t : ℝ) (f : LayoutObs) (x : Layout) :
    lineBoxOperator N q t f x=clockExpectation (fun i : lineBox N=>i.val) q t (fun l=>f (run l x)) := by
  simp_rw [← runMasked_all]
  rw [← maskedClockExp_word, maskedClockGenerator_filter (lineBox N) (lineBox_nonempty N)]
  simp [lineBoxOperator]

def actualLineHealthyBall (q t : ℝ) (x : Layout) (j : ℤ) (r : ℕ) : ℝ :=
  actualLineCylinder q t (healthyObs (ballSites j r)) x

/-- The paper's inner-seed branch for the actual infinite line. It is
obtained by exact common-clock finite locality and the tracked physical
vacancy; no tail is required on the arbitrary initial layout. -/
theorem actual_line_inside_seed_healthy_bound {q t θ : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (hθ : 0≤θ)
    (y : Tracked) (j : ℤ) (r d : ℕ) (hy : y.1 y.2=true) (hd : Int.natAbs (y.2-j)+d≤r) :
    actualLineHealthyBall q t y.1 j r ≤ Real.exp ((1-q)*t*(Real.exp θ-1)-θ*d) := by
  unfold actualLineHealthyBall
  apply le_of_tendsto (actualLineCylinder_tendsto q t hq hQ ht _ _ (healthyObs_depends (ballSites j r)) y.1)
  apply Eventually.of_forall
  intro N
  rw [lineBoxOperator_all_tape]
  simp_rw [healthyObs_exact]
  letI : Nonempty (lineBox N) := ⟨⟨0,by simp [lineBox]⟩⟩
  let e : (lineBox N : Finset ℤ) ↪ ℤ := Function.Embedding.subtype _
  exact actual_line_healthy_ball_inside_marker e hq hQ ht hθ y j r d hy hd

#print axioms actual_line_inside_seed_healthy_bound
end FA1FLine
