import FA1FRingLocalGap
open scoped BigOperators
noncomputable section
namespace FA1FLine
lemma ring_healthy_multiscale_single {q a e c C L₀ L s : ℝ} {m l : ℤ} (hm : 0<m) (x : CyclicLayout m l)
    (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ha : 0<a) (hC : 0≤C)
    (hL : L₀≤L) (hL' : 0≤L) (he : 0≤e)
    (H : ∀ (j : ℤ) (x : CyclicLayout m l),
        (∃ y : ℤ, cyclicLift m l hm x y=true ∧ |(y:ℝ)-j|≤(1+e)*L) →
        cyclicHealthyBall hm q (a*L) x j ⌊L⌋₊ ≤ C*Real.exp (-c*L))
    (j : ℤ) :
    cyclicHealthyBall hm q (s+a*L) x j ⌊L⌋₊ ≤
      C*Real.exp (-c*L) + cyclicHealthyBall hm q s x j ⌊(1+e)*L⌋₊ := by
  have ht := mul_nonneg ha.le hL'
  let f := healthyObs (ballSites j ⌊L⌋₊)
  let g := healthyObs (ballSites j ⌊(1+e)*L⌋₊)
  let k := BoundedContinuousFunction.const Layout (C*Real.exp (-c*L))
  let z := cyclicLift m l hm x
  change cyclicP m l q (s+a*L) f z ≤ k z + cyclicP m l q s g z
  rw [cyclicP_semigroup]
  have W := cyclicP_mono_on_finite_lift hm hq hQ hs (cyclicP m l q (a*L) f) (k+g) ?_ x
  · rw [map_add,cyclicP_const hm] at W
    exact W
  intro y
  let z := cyclicLift m l hm y
  change cyclicP m l q (a*L) f z ≤ (C*Real.exp (-c*L)) + g z
  dsimp [g]
  rw [healthyObs_exact]
  split
  · have A : ∀ z : CyclicLayout m l, f (cyclicLift m l hm z) ≤ (BoundedContinuousFunction.const Layout 1) (cyclicLift m l hm z) := by
      intro z
      dsimp [f]
      rw [healthyObs_exact]
      split <;> norm_num
    have B := cyclicP_mono_on_finite_lift hm hq hQ ht _ _ A y
    rw [cyclicP_const hm] at B
    exact B.trans (le_add_of_nonneg_left (mul_nonneg hC (Real.exp_pos _).le))
  · rename_i hn
    unfold ballHealthy at hn
    push_neg at hn
    obtain ⟨u,hu,huy⟩ := hn
    have UU : |(u:ℝ)-(j:ℝ)|≤(1+e)*L := by
      have h1 : ((Int.natAbs (u-j)):ℝ)≤(⌊(1+e)*L⌋₊:ℕ) := by exact_mod_cast hu
      have h2 := h1.trans (Nat.floor_le (show 0≤(1+e)*L by positivity))
      simpa [←Int.cast_sub,Int.natCast_natAbs] using h2
    have B := H j y ⟨u, Bool.eq_true_of_not_eq_false huy,UU⟩
    rw [add_zero]
    exact B

theorem actual_ring_healthy_ball_iteration {q a e c C L₀ L s : ℝ} {m l : ℤ} (hm : 0<m) (x : CyclicLayout m l) (B : ℝ)
    (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ha : 0<a) (hC : 0≤C)
    (hL : L₀≤L) (hL' : 0≤L) (he : 0≤e)
    (H : ∀ R≥L₀, R≤B → ∀ (j : ℤ) (x : CyclicLayout m l),
        (∃ y : ℤ, cyclicLift m l hm x y=true ∧ |(y:ℝ)-j|≤(1+e)*R) →
        cyclicHealthyBall hm q (a*R) x j ⌊R⌋₊ ≤ C*Real.exp (-c*R))
    (n : ℕ) (j : ℤ) (hcap : (1+e)^n*L≤B) :
    cyclicHealthyBall hm q (s+∑ i ∈ Finset.range n,a*((1+e)^i*L)) x j ⌊L⌋₊ ≤
      (∑ i ∈ Finset.range n,C*Real.exp (-c*((1+e)^i*L))) +
        cyclicHealthyBall hm q s x j ⌊(1+e)^n*L⌋₊ := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    have hg : L≤(1+e)*L := by nlinarith only [mul_nonneg he hL']
    have HS : 0≤s+∑ i ∈ Finset.range n,a*((1+e)^i*((1+e)*L)) :=
      add_nonneg hs (Finset.sum_nonneg (fun _ _=>by positivity))
    have Hcap : L≤B := by
      have Hn : (1:ℝ)≤(1+e)^(n+1) := one_le_pow₀ (by linarith only [he])
      exact (by simpa using mul_le_mul_of_nonneg_right Hn hL' : L≤(1+e)^(n+1)*L).trans hcap
    have J := ring_healthy_multiscale_single hm x hq hQ HS ha hC hL hL' he (H L hL Hcap) j
    have K := ih (hL.trans hg) (hL'.trans hg) (by simpa only [pow_succ,mul_assoc] using hcap)
    have Q := J.trans (add_le_add_left K _)
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [pow_zero,one_mul,pow_succ,mul_assoc] at Q ⊢
    simpa only [add_assoc,add_comm,add_left_comm] using Q


#print axioms actual_ring_healthy_ball_iteration
/-- The printed uniform-in-time ring gap, for ring sizes divisible by four.
The preparation assumption is just one vacancy within L/10 of the tested
center, since the terminal marker never switches centers. -/
theorem actual_ring_healthy_gap_all_times {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ e c C L₀ : ℝ, 0<e ∧ 0<c ∧ 0<C ∧ 0<L₀ ∧
      ∀ (M : ℕ) (hM : 0<M) (l : ℤ) (L t : ℝ), L₀≤L → 0≤t →
      L+(e/denseSeedTime)*t≤M →
      ∀ (j : ℤ) (x : CyclicLayout (4*(M:ℤ)) l),
        let hm : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*M by positivity)
        (∃ u : ℤ, cyclicLift (4*(M:ℤ)) l hm x u=true ∧ |(u:ℝ)-(j:ℝ)|≤L/10) →
        cyclicHealthyBall hm q t x j ⌊L⌋₊≤C*Real.exp (-c*L) := by
  obtain ⟨e,c,C,L₀,h16,he,hc,hC,hL₀,H⟩ := actual_line_fixed_time_dense_seed hq hQ
  let a := denseSeedTime
  have ha : 0<a := denseSeedTime_pos
  let c' := min c (1/8:ℝ)
  have hc' : 0<c' := lt_min hc (by norm_num)
  let d := min c' (1/32:ℝ)
  let A := (C+68)/(1-Real.exp (-c'*e*L₀))
  have hA : 0<A := div_pos (by positivity) (sub_pos.mpr (by
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc') he) hL₀)))
  refine ⟨e,d,A+69,L₀,he,lt_min hc' (by norm_num),by positivity,hL₀,?_⟩
  intro M hM l L t hL ht hcap j x
  dsimp only
  intro hseed
  have hm : 0<4*(M:ℤ) := by exact_mod_cast (show 0<4*M by positivity)
  have hLpos := hL₀.trans_le hL
  obtain ⟨n,hE,hstop⟩ := exists_geo_stop hLpos he.le ha ht
  let E := ∑ i ∈ Finset.range n,a*((1+e)^i*L)
  let R := (1+e)^n*L
  let s := t-E
  change E≤t at hE
  change t<E+a*R at hstop
  have hs : 0≤s := sub_nonneg.mpr hE
  have hSa : s≤a*R := by dsimp [s]; linarith only [hstop]
  have hsE : s+E=t := by dsimp [s]; ring
  have hR : L≤R := by
    have F : (1:ℝ)≤(1+e)^n := one_le_pow₀ (by linarith only [he.le])
    simpa [R] using mul_le_mul_of_nonneg_right F hLpos.le
  have G := geo_elapsed_identity (a:=a) (L:=L) (e:=e) n
  change e*E=a*(R-L) at G
  have Rcap : R≤(M:ℝ) := by
    have E₁ := mul_le_mul_of_nonneg_left hE he.le
    have E₂ := mul_le_mul_of_nonneg_left hcap ha.le
    change a*(L+e/a*t)≤a*M at E₂
    have Eq : a*(L+e/a*t)=a*L+e*t := by field_simp
    rw [Eq] at E₂
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [E₁,E₂,G]
  have Hring : ∀ T≥L₀, T≤(M:ℝ) → ∀ (k : ℤ) (z : CyclicLayout (4*(M:ℤ)) l),
      (∃ y : ℤ, cyclicLift (4*(M:ℤ)) l hm z y=true ∧ |(y:ℝ)-k|≤(1+e)*T) →
      cyclicHealthyBall hm q (a*T) z k ⌊T⌋₊≤(C+68)*Real.exp (-c'*T) := by
    intro T hT hTM k z hz
    have hT' : 0≤T := hL₀.le.trans hT
    have W := (abs_le.mp (actual_ring_healthy_cylinder_to_line M hM hq.le hQ.le
      (mul_nonneg ha.le hT') hT' hTM le_rfl z (j:=k))).2
    have B₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c (1/8:ℝ))) hT')) hC.le
    have B₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c (1/8:ℝ))) hT'))
        (show (0:ℝ)≤68 by norm_num)
    have P := H T hT k _ hz
    linarith only [W,B₁,B₂,P]
  obtain ⟨u,hu,hn⟩ := hseed
  have P := actual_line_terminal_healthy_gap hq.le hQ.le (h16.trans (hL.trans hR))
    hs hSa j u _ hu (hn.trans (by linarith only [hR,hLpos.le]))
  have T := (abs_le.mp (actual_ring_healthy_cylinder_to_line M hM hq.le hQ.le
    hs (hLpos.le.trans hR) Rcap hSa x (j:=j))).2
  have T' : cyclicHealthyBall hm q s x j ⌊R⌋₊≤69*Real.exp (-(1/32:ℝ)*R) := by
    have B := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show -(1/8:ℝ)*R≤-(1/32:ℝ)*R by linarith only [hLpos.le.trans hR]))
      (show (0:ℝ)≤68 by norm_num)
    linarith only [T,P,B]
  have K := actual_ring_healthy_ball_iteration hm x (M:ℝ) hq.le hQ.le hs ha
    (show 0≤C+68 by positivity) hL hLpos.le he.le Hring n j Rcap
  change cyclicHealthyBall hm q (s+E) x j ⌊L⌋₊≤_ at K
  rw [hsE] at K
  have D := geo_exp_cost hc' he hL₀ hL (show 0≤C+68 by positivity) n
  have B₁ : Real.exp (-c'*L)≤Real.exp (-d*L) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hLpos.le)
  have B₂ : Real.exp (-(1/32:ℝ)*R)≤Real.exp (-d*L) := by
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonpos_left hR (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hLpos.le))
  exact K.trans ((add_le_add (D.trans (mul_le_mul_of_nonneg_left B₁ hA.le))
    (T'.trans (mul_le_mul_of_nonneg_left B₂ (by norm_num)))).trans_eq (by ring))

#print axioms actual_ring_healthy_gap_all_times
end FA1FLine
