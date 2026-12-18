import FA1FLineClockSubsequenceMass
open scoped BigOperators
noncomputable section
namespace FA1FLine
variable {A : Type*} [Fintype A]

lemma poissonWordTerm_mono (site : A→ℤ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {F G : List Ring→ℝ} (H : ∀ l, F l≤G l) (k : ℕ) :
    poissonWordTerm site q t F k≤poissonWordTerm site q t G k :=
  mul_le_mul_of_nonneg_left (wordExpectation_mono site hq hQ k (fun l _=>H l)) (by positivity)

lemma poissonWordTerm_add (site : A→ℤ) (q t : ℝ) (F G : List Ring→ℝ) :
    poissonWordTerm site q t (fun l=>F l+G l) = poissonWordTerm site q t F+poissonWordTerm site q t G := by
  funext k
  simp only [poissonWordTerm,wordExpectation_add,Pi.add_apply,mul_add]

lemma poissonWordTerm_scale (site : A→ℤ) (q t c : ℝ) (F : List Ring→ℝ) :
    poissonWordTerm site q t (fun l=>c*F l) = c • poissonWordTerm site q t F := by
  funext k
  simp only [poissonWordTerm,wordExpectation_scale,Pi.smul_apply,smul_eq_mul]
  ring

lemma clockExpectation_mono_of_summable (site : A→ℤ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {F G : List Ring→ℝ} (hF : ∀ l, 0≤F l) (H : ∀ l, F l≤G l)
    (hG : Summable (poissonWordTerm site q t G)) :
    clockExpectation site q t F≤clockExpectation site q t G := by
  have HA (k : ℕ) : 0≤poissonWordTerm site q t F k := by
    have HH := poissonWordTerm_mono site hq hQ ht (F:=fun _=>0) (G:=F) hF k
    have HC : poissonWordTerm site q t (fun _=>0) k = 0 := by
      have HE := congrFun (poissonWordTerm_scale site q t 0 (fun _=>1)) k
      simpa only [zero_mul,Pi.smul_apply,smul_eq_mul] using HE
    rwa [HC] at HH
  change _ * (∑' k, poissonWordTerm site q t F k)≤ _ * (∑' k, poissonWordTerm site q t G k)
  have H' := poissonWordTerm_mono site hq hQ ht H
  exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum H'
    (Summable.of_nonneg_of_le HA H' hG) hG) (Real.exp_nonneg _)

lemma clockExpectation_add (site : A→ℤ) (q t : ℝ) {F G : List Ring→ℝ}
    (hF : Summable (poissonWordTerm site q t F)) (hG : Summable (poissonWordTerm site q t G)) :
    clockExpectation site q t (fun l=>F l+G l) =
      clockExpectation site q t F+clockExpectation site q t G := by
  change _ * (∑' k, poissonWordTerm site q t (fun l=>F l+G l) k) = _
  rw [poissonWordTerm_add]
  simp only [Pi.add_apply]
  rw [Summable.tsum_add hF hG,mul_add]
  rfl

lemma clockExpectation_scale (site : A→ℤ) (q t c : ℝ) (F : List Ring→ℝ) :
    clockExpectation site q t (fun l=>c*F l) = c*clockExpectation site q t F := by
  change _ * (∑' k, poissonWordTerm site q t (fun l=>c*F l) k) =
    c*(_*(∑' k, poissonWordTerm site q t F k))
  rw [poissonWordTerm_scale]
  simp only [Pi.smul_apply,smul_eq_mul,tsum_mul_left]
  ring

def mismatchIndicator (x y : Layout) (j : ℤ) (l : List Ring) : ℝ :=
  if run l x j ≠ run l y j then 1 else 0

/-- Actual same-clock finite deterministic-size comparison at a site,
uniform in the size or location of the available finite refresh sites.
All clocks here are true physical line refreshes. -/
theorem actual_line_shared_clock_finite_speed (site : A↪ℤ) [Nonempty A] {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (x y : Layout) (j : ℤ) (d : ℕ)
    (H : ∀ i, j-(d:ℤ) < i → i < j+(d:ℤ) → x i=y i) :
    clockExpectation site q t (mismatchIndicator x y j) ≤ 2*t^d/(d.factorial:ℝ) := by
  let F (l : List Ring) := (appearances (ascendingTo j d) (l.map Prod.fst):ℝ)
  let G (l : List Ring) := (appearances (descendingTo j d) (l.map Prod.fst):ℝ)
  obtain ⟨hF,HF⟩ := clock_appearing_sequence_bound_with_summability site hq hQ ht (ascendingTo j d)
  obtain ⟨hG,HG⟩ := clock_appearing_sequence_bound_with_summability site hq hQ ht (descendingTo j d)
  have hsum : Summable (poissonWordTerm site q t (fun l=>F l+G l)) := by
    rw [poissonWordTerm_add]
    exact hF.add hG
  have hN (l : List Ring) : 0≤mismatchIndicator x y j l := by unfold mismatchIndicator; split <;> norm_num
  have HB (l : List Ring) : mismatchIndicator x y j l≤F l+G l := by
    unfold mismatchIndicator
    split
    · rename_i E
      rcases coupled_disagreement_forces_two_site_sequences l x y j d H E with h|h
      · exact (by dsimp [F]; exact_mod_cast (appearances_ge_one_of_sublist h) : 1≤F l).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))
      · exact (by dsimp [G]; exact_mod_cast (appearances_ge_one_of_sublist h) : 1≤G l).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · positivity
  apply (clockExpectation_mono_of_summable site hq hQ ht hN HB hsum).trans
  rw [clockExpectation_add site q t hF hG]
  simp only [ascendingTo_length,descendingTo_length] at HF HG
  exact (add_le_add HF HG).trans_eq (by ring)

def ballHealthy (j : ℤ) (r : ℕ) (x : Layout) : Prop :=
  ∀ k : ℤ, Int.natAbs (k-j)≤r → x k=false

def healthyBallIndicator (x : Layout) (j : ℤ) (r : ℕ) (l : List Ring) : ℝ := by
  classical exact if ballHealthy j r (run l x) then 1 else 0

lemma healthyBall_forces_mark_count (l : List Ring) (y : Tracked) (j : ℤ) (r d : ℕ)
    (hy : y.1 y.2=true) (hd : Int.natAbs (y.2-j)+d≤r)
    (H : ballHealthy j r (run l y.1)) :
    d≤(runMarked l y).2 := by
  by_contra E
  have Hm := runMarked_tracks_vacancy l y hy
  rw [runMarked_layout] at Hm
  have K := runMarked_dist_le_count l y
  let z := (runMarked l y).1.2
  have Z : Int.natAbs (z-j)≤r := by
    rw [show z-j=(z-y.2)+(y.2-j) by ring]
    have T := Int.natAbs_add_le (z-y.2) (y.2-j)
    change Int.natAbs (z-y.2) ≤ _ at K
    omega
  exact Bool.false_ne_true ((H z Z).symm.trans Hm)

lemma poissonMarkerExp_summable (site : A↪ℤ) [Nonempty A] {q t θ : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (hθ : 0≤θ) (y : Tracked) :
    Summable (poissonWordTerm site q t (fun l=>Real.exp (θ*((runMarked l y).2:ℝ)))) := by
  let m := (Fintype.card A:ℝ)
  let c := 1+(1-q)*(Real.exp θ-1)/m
  let C := m*t*c
  let b (k : ℕ) := C^k/(k.factorial:ℝ)
  have HB : Summable b := by
    have H' := NormedSpace.expSeries_summable' (𝕂:=ℝ) C
    change Summable (fun k : ℕ=>(k.factorial:ℝ)⁻¹ • C^k) at H'
    simpa only [b,smul_eq_mul,inv_mul_eq_div] using H'
  apply Summable.of_nonneg_of_le _ _ HB
  · intro k
    unfold poissonWordTerm
    rw [wordCountMoment_actual]
    exact mul_nonneg (by positivity) (countMoment_nonnegative site hq hQ k y)
  · intro k
    unfold poissonWordTerm
    rw [wordCountMoment_actual]
    apply (mul_le_mul_of_nonneg_left (countMoment_adapted_bound site hq hQ hθ k y) (by positivity)).trans_eq
    change (m*t)^k/(k.factorial:ℝ)*c^k = (m*t*c)^k/(k.factorial:ℝ)
    rw [mul_pow]; ring

/-- Inside-seed branch on the real coupled clocks: if the original marked
vacancy is d sites inside the ball, clearing the ball costs at least d
predictable marked jumps. This is not a bound on an artificial 'mark law'. -/
theorem actual_line_healthy_ball_inside_marker (site : A↪ℤ) [Nonempty A] {q t θ : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (hθ : 0≤θ)
    (y : Tracked) (j : ℤ) (r d : ℕ)
    (hy : y.1 y.2=true) (hd : Int.natAbs (y.2-j)+d≤r) :
    clockExpectation site q t (healthyBallIndicator y.1 j r) ≤
      Real.exp ((1-q)*t*(Real.exp θ-1)-θ*d) := by
  let F (l : List Ring) := Real.exp (θ*((runMarked l y).2:ℝ))
  have HB (l : List Ring) : healthyBallIndicator y.1 j r l≤Real.exp (-θ*(d:ℝ))*F l := by
    unfold healthyBallIndicator
    split
    · rename_i htape
      dsimp [F]
      rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
      have H := healthyBall_forces_mark_count l y j r d hy hd htape
      have EH : (d:ℝ)≤(runMarked l y).2 := by exact_mod_cast H
      nlinarith only [mul_le_mul_of_nonneg_left EH hθ]
    · positivity
  have HS : Summable (poissonWordTerm site q t (fun l=>Real.exp (-θ*(d:ℝ))*F l)) := by
    rw [poissonWordTerm_scale]
    exact (poissonMarkerExp_summable site hq hQ ht hθ y).mul_left _
  refine (clockExpectation_mono_of_summable site hq hQ ht (F:=healthyBallIndicator y.1 j r)
    (fun l=>by unfold healthyBallIndicator; split <;> norm_num) HB HS).trans ?_
  rw [clockExpectation_scale]
  refine (mul_le_mul_of_nonneg_left (actual_clockCountMoment site hq hQ hθ ht y)
    (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

#print axioms actual_line_shared_clock_finite_speed
#print axioms actual_line_healthy_ball_inside_marker
end FA1FLine
