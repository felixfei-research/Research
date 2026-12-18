import FA1FActualDenseSeeds
open Filter
open scoped Topology BigOperators
noncomputable section
namespace FA1FLine
open FA1FFront

lemma lineLimit_const' {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (c : ℝ) :
    lineLimit q t (BoundedContinuousFunction.const Layout c) =
      BoundedContinuousFunction.const Layout c := by
  apply tendsto_nhds_unique (lineLimit_tendsto hq hQ ht _)
  apply Tendsto.congr' _ tendsto_const_nhds
  apply Eventually.of_forall
  intro N
  ext x
  rw [lineBoxOperator_all_tape]
  letI : Nonempty (lineBox N) := ⟨⟨0,by simp [lineBox]⟩⟩
  symm
  change clockExpectation (fun i : lineBox N=>i.val) q t (fun _=>c)=c
  simp only [clockExpectation,wordExpectation_const]
  rw [tsum_mul_right,←congrFun (NormedSpace.exp_eq_tsum_div (𝕂:=ℝ) (𝔸:=ℝ))
    ((Fintype.card (lineBox N):ℝ)*t),←Real.exp_eq_exp_ℝ,←mul_assoc,←Real.exp_add]
  simp

lemma lineLimit_add' {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : LayoutObs) :
    lineLimit q t (f+g)=lineLimit q t f+lineLimit q t g := by
  apply tendsto_nhds_unique (lineLimit_tendsto hq hQ ht _)
  simpa only [lineBoxOperator,map_add] using
    ((lineLimit_tendsto hq hQ ht f).add (lineLimit_tendsto hq hQ ht g))

lemma line_healthy_multiscale_single {q a e c C L₀ L s : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ha : 0<a) (hC : 0≤C)
    (hL : L₀≤L) (hL' : 0≤L) (he : 0≤e)
    (H : ∀ R≥L₀, ∀ (j : ℤ) (x : Layout),
        (∃ y : ℤ, x y=true ∧ |(y:ℝ)-j|≤(1+e)*R) →
        actualLineHealthyBall q (a*R) x j ⌊R⌋₊ ≤ C*Real.exp (-c*R))
    (j : ℤ) (x : Layout) :
    actualLineHealthyBall q (s+a*L) x j ⌊L⌋₊ ≤
      C*Real.exp (-c*L) + actualLineHealthyBall q s x j ⌊(1+e)*L⌋₊ := by
  have ht := mul_nonneg ha.le hL'
  let f := healthyObs (ballSites j ⌊L⌋₊)
  let g := healthyObs (ballSites j ⌊(1+e)*L⌋₊)
  let k := BoundedContinuousFunction.const Layout (C*Real.exp (-c*L))
  change actualLineCylinder q (s+a*L) f x ≤ k x + actualLineCylinder q s g x
  rw [←lineLimit_eq_actualLineCylinder hq hQ (add_nonneg hs ht),
    ←lineLimit_eq_actualLineCylinder hq hQ hs,lineLimit_semigroup hq hQ hs ht]
  have W := lineLimit_test_mono hq hQ hs (lineLimit q (a*L) f) (k+g) ?_ x
  · rw [lineLimit_add' hq hQ hs,lineLimit_const' hq hQ hs] at W
    exact W
  intro y
  change lineLimit q (a*L) f y ≤ (C*Real.exp (-c*L)) + g y
  dsimp [g]
  rw [healthyObs_exact]
  split
  · have A : ∀ z, f z ≤ (BoundedContinuousFunction.const Layout 1) z := by
      intro z
      dsimp [f]
      rw [healthyObs_exact]
      split <;> norm_num
    have B := lineLimit_test_mono hq hQ ht _ _ A y
    rw [lineLimit_const' hq hQ ht] at B
    exact B.trans (le_add_of_nonneg_left (mul_nonneg hC (Real.exp_pos _).le))
  · rename_i hn
    unfold ballHealthy at hn
    push_neg at hn
    obtain ⟨u,hu,huy⟩ := hn
    have UU : |(u:ℝ)-(j:ℝ)|≤(1+e)*L := by
      have h1 : ((Int.natAbs (u-j)):ℝ)≤(⌊(1+e)*L⌋₊:ℕ) := by exact_mod_cast hu
      have h2 := h1.trans (Nat.floor_le (show 0≤(1+e)*L by positivity))
      simpa [←Int.cast_sub,Int.natCast_natAbs] using h2
    have B := H L hL j y ⟨u, by cases e : y u <;> simp_all,UU⟩
    rw [add_zero,lineLimit_eq_actualLineCylinder hq hQ ht]
    exact B

/-- Propagate the actual law along any finite sequence of geometric radii. -/
theorem actual_line_healthy_ball_iteration {q a e c C L₀ L s : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hs : 0≤s) (ha : 0<a) (hC : 0≤C)
    (hL : L₀≤L) (hL' : 0≤L) (he : 0≤e)
    (H : ∀ R≥L₀, ∀ (j : ℤ) (x : Layout),
        (∃ y : ℤ, x y=true ∧ |(y:ℝ)-j|≤(1+e)*R) →
        actualLineHealthyBall q (a*R) x j ⌊R⌋₊ ≤ C*Real.exp (-c*R))
    (n : ℕ) (j : ℤ) (x : Layout) :
    actualLineHealthyBall q (s+∑ i ∈ Finset.range n,a*((1+e)^i*L)) x j ⌊L⌋₊ ≤
      (∑ i ∈ Finset.range n,C*Real.exp (-c*((1+e)^i*L))) +
        actualLineHealthyBall q s x j ⌊(1+e)^n*L⌋₊ := by
  induction n generalizing L with
  | zero => simp
  | succ n ih =>
    have hg : L≤(1+e)*L := by nlinarith only [mul_nonneg he hL']
    have HS : 0≤s+∑ i ∈ Finset.range n,a*((1+e)^i*((1+e)*L)) :=
      add_nonneg hs (Finset.sum_nonneg (fun _ _=>by positivity))
    have J := line_healthy_multiscale_single hq hQ HS ha hC hL hL' he H j x
    have K := ih (hL.trans hg) (hL'.trans hg)
    have Q := J.trans (add_le_add_left K _)
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [pow_zero,one_mul,pow_succ,mul_assoc] at Q ⊢
    simpa only [add_assoc,add_comm,add_left_comm] using Q

#print axioms actual_line_healthy_ball_iteration
theorem actual_line_fixed_time_dense_seed {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ e c C L₀ : ℝ, (16:ℝ)≤L₀ ∧ 0<e ∧ 0<c ∧ 0<C ∧ 0<L₀ ∧
      ∀ L≥L₀, ∀ (j : ℤ) (x : Layout),
        (∃ y : ℤ, x y=true ∧ |(y:ℝ)-j|≤(1+e)*L) →
        actualLineHealthyBall q (denseSeedTime*L) x j ⌊L⌋₊ ≤ C*Real.exp (-c*L) := by
  obtain ⟨b,c,C,hb,hc,hC,Hb⟩ := actual_right_front_uniform_ballistic_lower_tail hq hQ
  let a := denseSeedTime
  let e := b*a/2
  let c' := min (c*a) (1/32:ℝ)
  let L₀ := max 16 (1/e)
  have ha : 0<a := denseSeedTime_pos
  have he : 0<e := by unfold e; positivity
  have hc' : 0<c' := lt_min (mul_pos hc ha) (by norm_num)
  refine ⟨e,c',C+261,L₀,le_max_left _ _,he,hc',by linarith,
    (show (0:ℝ)<16 by norm_num).trans_le (le_max_left _ _),?_⟩
  intro L hL j x hseed
  have H16 : (16:ℝ)≤L := (le_max_left _ _).trans hL
  have HL : 0≤L := by linarith
  have hRoom : 1≤e*L := by
    have E := (div_le_iff₀ he).mp ((le_max_right _ _).trans hL)
    simpa [mul_comm] using E
  let r := ⌊L⌋₊
  let d := r/4
  let t := a*L
  have ht : 0≤t := mul_nonneg ha.le HL
  have Hc1 : Real.exp (-c*t)≤Real.exp (-c'*L) := by
    have H := mul_le_mul_of_nonneg_right (min_le_left (c*a) (1/32:ℝ)) HL
    apply Real.exp_le_exp.mpr
    dsimp [t,c']
    nlinarith only [H]
  have Hc2 : Real.exp (-(1/32:ℝ)*L)≤Real.exp (-c'*L) := by
    have H := mul_le_mul_of_nonneg_right (min_le_right (c*a) (1/32:ℝ)) HL
    apply Real.exp_le_exp.mpr
    dsimp [c']
    nlinarith only [H]
  by_cases IN : ∃ y : ℤ, x y=true ∧ Int.natAbs (y-j)≤r-d
  · obtain ⟨y,hy,hr⟩ := IN
    have H := actual_line_inside_seed_healthy_bound hq.le hQ.le ht (θ:=1) zero_le_one
      (x,y) j r d hy (by unfold d at *; omega)
    have HR' : L<(r:ℝ)+1 := Nat.lt_floor_add_one _
    have HR8 : 8≤r := by
      have H : (16:ℕ)≤r := Nat.le_floor (by exact_mod_cast H16)
      omega
    have HT : L≤2*(r:ℝ) := by
      have H' : (8:ℝ)≤r := by exact_mod_cast HR8
      linarith only [H',HR']
    have HD : (r:ℝ)/8 ≤ d :=
      (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by exact_mod_cast (by unfold d; omega : r≤d*8))
    have Ht : Real.exp 1*t≤(r:ℝ)/32 := by
      have E := mul_le_mul_of_nonneg_right denseSeedTime_exp_le HL
      dsimp [t,a]
      nlinarith only [E,HT]
    have HS : (1-q)*t*(Real.exp 1-1)-1*(d:ℝ)≤-(1/32:ℝ)*L := by
      have K1 : 0≤Real.exp 1-1 := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr (zero_le_one : (0:ℝ)≤1))
      have K2 := mul_le_mul_of_nonneg_right (show 1-q≤1 by linarith [hq.le]) ht
      have K3 := mul_le_mul_of_nonneg_right K2 K1
      nlinarith only [K3,Ht,HD,HT,ht]
    exact (H.trans (Real.exp_le_exp.mpr HS)).trans
      (Hc2.trans (by have K := Real.exp_nonneg (-c'*L); nlinarith only [hC,K,mul_nonneg hC.le K]))
  · obtain ⟨y,hy,hY⟩ := hseed
    change |(y:ℝ)-j|≤(1+b*denseSeedTime/2)*L at hY
    have HO : actualLineHealthyBall q t x j r ≤ C*Real.exp (-c*t)+261*Real.exp (-(1/32:ℝ)*L) := by
      by_cases left : y≤j
      · exact actual_line_left_outer_dense_seed hq hQ hb hc hC Hb x j y L H16 hRoom
          hy left ((abs_le.mp hY).1 |> fun h=>by linarith) IN
      · have HY : reflectLayout x (-y)=true := by simpa [reflectLayout] using hy
        have HN : ¬∃ z : ℤ, reflectLayout x z=true ∧ Int.natAbs (z-(-j))≤r-d := by
          intro h
          obtain ⟨z,hz,hD⟩ := h
          apply IN
          refine ⟨-z,hz,?_⟩
          simpa only [show -z-j=-(z-(-j)) by ring,Int.natAbs_neg] using hD
        have E := actual_line_left_outer_dense_seed hq hQ hb hc hC Hb (reflectLayout x) (-j) (-y) L H16
          hRoom HY (by omega) (by push_cast; linarith only [(abs_le.mp hY).2]) HN
        rwa [actualLineHealthyBall_reflect hq.le hQ.le ht] at E
    apply HO.trans
    refine (add_le_add (mul_le_mul_of_nonneg_left Hc1 hC.le)
      (mul_le_mul_of_nonneg_left Hc2 (by norm_num))).trans_eq ?_
    ring

theorem actual_line_terminal_healthy_gap {q R s : ℝ}
    (hq : 0≤q) (hQ : q≤1) (hR : 16≤R) (hs : 0≤s) (hstop : s≤denseSeedTime*R)
    (j u : ℤ) (x : Layout) (hu : x u=true) (hnear : |(u:ℝ)-(j:ℝ)|≤R/2) :
    actualLineHealthyBall q s x j ⌊R⌋₊ ≤ Real.exp (-(1/32:ℝ)*R) := by
  let r := ⌊R⌋₊
  let d := r/4
  have hf : R<(r:ℝ)+1 := Nat.lt_floor_add_one _
  have H16 : 16≤r := Nat.le_floor (by exact_mod_cast hR)
  have Hr16 : (16:ℝ)≤r := by exact_mod_cast H16
  have htR : R≤2*(r:ℝ) := by linarith
  have H8 : (r:ℝ)/8≤d :=
    (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by exact_mod_cast (by unfold d; omega : r≤d*8))
  have H4 : (4:ℝ)*(d:ℝ)≤r := by exact_mod_cast (by unfold d; omega : 4*d≤r)
  have Hn : ((Int.natAbs (u-j)):ℝ)≤R/2 := by
    simpa [←Int.cast_sub,Int.natCast_natAbs] using hnear
  have HA : Int.natAbs (u-j)+d≤r := by
    exact_mod_cast (show ((Int.natAbs (u-j)):ℝ)+(d:ℝ)≤(r:ℝ) by linarith)
  have H := actual_line_inside_seed_healthy_bound hq hQ hs (θ:=1) zero_le_one
    (x,u) j r d hu HA
  have hE : 0≤Real.exp 1-1 := sub_nonneg.mpr
    (by simpa using Real.exp_le_exp.mpr (zero_le_one : (0:ℝ)≤1))
  have HE : Real.exp 1*s≤(r:ℝ)/32 := by
    have W := mul_le_mul_of_nonneg_left hstop (Real.exp_nonneg 1)
    have E := mul_le_mul_of_nonneg_right denseSeedTime_exp_le (show 0≤R by linarith)
    nlinarith only [W,E,htR]
  have Hq := mul_le_mul_of_nonneg_right (show 1-q≤1 by linarith) (mul_nonneg hs hE)
  exact H.trans (Real.exp_le_exp.mpr (by nlinarith only [Hq,HE,H8,htR,hs]))

#print axioms actual_line_fixed_time_dense_seed
#print axioms actual_line_terminal_healthy_gap
private lemma geo_scale_bernoulli {e : ℝ} (he : 0≤e) (n : ℕ) :
    1+(n:ℝ)*e≤(1+e)^n := by
  induction n with
  | zero => simp
  | succ n H =>
    rw [Nat.cast_succ,pow_succ]
    have H' := mul_le_mul_of_nonneg_right H (show 0≤1+e by positivity)
    nlinarith only [H',mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) (sq_nonneg e)]

lemma geo_elapsed_identity {e L a : ℝ} (n : ℕ) :
    e*(∑ i ∈ Finset.range n,a*((1+e)^i*L)) =
      a*((1+e)^n*L-L) := by
  induction n with
  | zero => simp
  | succ n H =>
    rw [Finset.sum_range_succ,mul_add,H,pow_succ]
    ring

lemma exists_geo_stop {L e a t : ℝ} (hL : 0<L) (he : 0≤e)
    (ha : 0<a) (ht : 0≤t) :
    ∃ n : ℕ, let E := ∑ i ∈ Finset.range n,a*((1+e)^i*L)
      E≤t ∧ t<E+a*((1+e)^n*L) := by
  let E (n : ℕ) := ∑ i ∈ Finset.range n,a*((1+e)^i*L)
  have step (n : ℕ) : E (n+1)=E n+a*((1+e)^n*L) := Finset.sum_range_succ _ _
  have H (n : ℕ) : (n:ℝ)*(a*L)≤E n := by
    induction n with
    | zero => simp [E]
    | succ n hn =>
      rw [Nat.cast_succ,step]
      have Hn : (1:ℝ)≤(1+e)^n := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) he)).trans
        (geo_scale_bernoulli he n)
      have J := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Hn hL.le) ha.le
      nlinarith only [hn,J]
  have F : ∃ n : ℕ, t<E (n+1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (t/(a*L))
    have B := (div_lt_iff₀ (mul_pos ha hL)).mp hn
    exact ⟨n,B.trans_le ((mul_le_mul_of_nonneg_right (by simp : (n:ℝ)≤↑(n+1))
      (mul_nonneg ha.le hL.le)).trans (H _))⟩
  refine ⟨Nat.find F,?_,?_⟩
  · cases heq : Nat.find F with
    | zero => simpa [E] using ht
    | succ n =>
      exact le_of_not_gt (Nat.find_min F (show n<Nat.find F by omega))
  · exact (Nat.find_spec F).trans_le (step _).le

lemma geo_exp_cost {c e L L₀ C : ℝ} (hc : 0<c) (he : 0<e) (h₀ : 0<L₀)
    (hL : L₀≤L) (hC : 0≤C) (n : ℕ) :
    (∑ i ∈ Finset.range n,C*Real.exp (-c*((1+e)^i*L))) ≤
      C/(1-Real.exp (-c*e*L₀))*Real.exp (-c*L) := by
  let ρ := Real.exp (-c*e*L₀)
  have hρ : 0≤ρ := Real.exp_nonneg _
  have hρ' : ρ<1 := by
    unfold ρ
    rw [←Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    nlinarith only [mul_pos (mul_pos hc he) h₀]
  have HP (i : ℕ) : C*Real.exp (-c*((1+e)^i*L))≤ (C*Real.exp (-c*L))*ρ^i := by
    unfold ρ
    rw [←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    have B := mul_le_mul_of_nonneg_right (geo_scale_bernoulli he.le i) (h₀.le.trans hL)
    have D := mul_le_mul_of_nonneg_left hL (mul_nonneg (Nat.cast_nonneg i) he.le)
    have W := mul_le_mul_of_nonneg_left (show L+(i:ℝ)*e*L₀≤(1+e)^i*L by linarith only [B,D]) hc.le
    linarith only [W]
  let M := C*Real.exp (-c*L)
  have Z : (1-ρ)*∑ i ∈ Finset.range n,ρ^i=1-ρ^n := by
    induction n with
    | zero => simp
    | succ n h => rw [Finset.sum_range_succ,mul_add,h,pow_succ]; ring
  have W : (∑ i ∈ Finset.range n,ρ^i)≤(1-ρ)⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ (sub_pos.mpr hρ')).mpr
    rw [mul_comm,Z]
    linarith only [pow_nonneg hρ n]
  refine (Finset.sum_le_sum (fun i _=>HP i)).trans ?_
  rw [←Finset.mul_sum]
  convert mul_le_mul_of_nonneg_left W (show 0≤M by positivity) using 1
  dsimp [M,ρ]
  ring

/-- The actual all-real-time multiscale line gap bound in a linear cone
from one initial vacancy. This is a line statement, not equilibrium. -/
theorem actual_line_gap_linear_cone {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ b c C L₀ : ℝ, 0<b ∧ 0<c ∧ 0<C ∧ 0<L₀ ∧
      ∀ L≥L₀, ∀ t≥0, ∀ (j : ℤ) (x : Layout),
      (∃ u : ℤ, x u=true ∧ |(u:ℝ)-(j:ℝ)|≤b*t) →
        actualLineHealthyBall q t x j ⌊L⌋₊≤C*Real.exp (-c*L) := by
  obtain ⟨e,c,C,L₀,h16,he,hc,hC,hL₀,H⟩ := actual_line_fixed_time_dense_seed hq hQ
  let a := denseSeedTime
  have ha : 0<a := denseSeedTime_pos
  let b := e/(2*a*(1+e))
  let m := min c (1/32:ℝ)
  let A := C/(1-Real.exp (-c*e*L₀))
  have hA : 0<A := div_pos hC (sub_pos.mpr (by
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) he) hL₀)))
  refine ⟨b,m,A+1,L₀,by dsimp [b]; positivity,lt_min hc (by norm_num),
    by positivity,hL₀,?_⟩
  intro L hL t ht j x hseed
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
    have F := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) he.le)).trans
      (geo_scale_bernoulli he.le n)
    simpa [R] using mul_le_mul_of_nonneg_right F hLpos.le
  have G := geo_elapsed_identity (a:=a) (L:=L) (e:=e) n
  change e*E=a*(R-L) at G
  have hcone : b*t≤R/2 := by
    dsimp [b]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0<2*a*(1+e) by positivity)).mpr
    have W := mul_le_mul_of_nonneg_left hstop.le he.le
    have W' := mul_nonneg ha.le hLpos.le
    nlinarith only [G,W,W']
  obtain ⟨u,hu,hn⟩ := hseed
  have T := actual_line_terminal_healthy_gap hq.le hQ.le (h16.trans (hL.trans hR)) hs
    hSa j u x hu (hn.trans hcone)
  have K := actual_line_healthy_ball_iteration hq.le hQ.le hs ha hC.le hL hLpos.le he.le H n j x
  change actualLineHealthyBall q (s+E) x j ⌊L⌋₊≤_ at K
  rw [hsE] at K
  have D := geo_exp_cost hc he hL₀ hL hC.le n
  have B₁ : Real.exp (-c*L)≤Real.exp (-m*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hLpos.le
  have B₂ : Real.exp (-(1/32:ℝ)*R)≤Real.exp (-m*L) := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonpos_left hR (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hLpos.le)
  exact K.trans ((add_le_add (D.trans (mul_le_mul_of_nonneg_left B₁ hA.le)) (T.trans B₂)).trans_eq (by ring))

#print axioms actual_line_gap_linear_cone
end FA1FLine
