import FA1FOuterSeedBranch
import FA1FLineReflection
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront
attribute [local instance] Classical.propDecidable

lemma ballHealthy_reflect (x : Layout) (j : ℤ) (r : ℕ) :
    ballHealthy (-j) r (reflectLayout x) ↔ ballHealthy j r x := by
  constructor
  · intro H k hk
    have Hk : Int.natAbs (-k-(-j))≤r := by
      simpa only [show -k-(-j)=-(k-j) by ring,Int.natAbs_neg] using hk
    simpa only [reflectLayout,neg_neg] using (H (-k) Hk)
  · intro H k hk
    exact H (-k) (by simpa only [show -k-j=-(k-(-j)) by ring,Int.natAbs_neg] using hk)

lemma actualLineHealthyBall_reflect {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (x : Layout) (j : ℤ) (r : ℕ) :
    actualLineHealthyBall q t (reflectLayout x) (-j) r=actualLineHealthyBall q t x j r := by
  unfold actualLineHealthyBall
  rw [← lineLimit_eq_actualLineCylinder hq hQ ht,← lineLimit_eq_actualLineCylinder hq hQ ht,actual_line_reflection hq hQ ht]
  have HE : reflectPullback (healthyObs (ballSites (-j) r))=healthyObs (ballSites j r) := by
    ext y
    simp only [reflectPullback_apply,healthyObs_exact,ballHealthy_reflect]
  rw [HE]

lemma exp_clock_tail_term {t : ℝ} (ht : 0≤t) (d : ℕ) :
    t^d/(d.factorial:ℝ) ≤ Real.exp (Real.exp 1*t-(d:ℝ)) := by
  have H := Real.pow_div_factorial_le_exp (Real.exp 1*t) (by positivity) d
  rw [mul_pow,←Real.exp_nat_mul,mul_one] at H
  have K := mul_le_mul_of_nonneg_left H (Real.exp_nonneg (-(d:ℝ)))
  calc
    _ = Real.exp (-(d:ℝ))*(Real.exp d*t^d/(d.factorial:ℝ)) := by
      rw [←mul_div_assoc,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    _ ≤ Real.exp (-(d:ℝ))*Real.exp (Real.exp 1*t) := K
    _ = Real.exp (Real.exp 1*t-(d:ℝ)) := by rw [← Real.exp_add]; congr 1; ring

def denseSeedTime : ℝ := 1/(64*(Real.exp 1+1))

lemma denseSeedTime_pos : 0<denseSeedTime := by
  unfold denseSeedTime
  positivity

lemma denseSeedTime_le : denseSeedTime≤1/64 := by
  unfold denseSeedTime
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith [Real.exp_pos 1])

lemma denseSeedTime_exp_le : denseSeedTime*Real.exp 1≤1/64 := by
  unfold denseSeedTime
  rw [div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (show (0:ℝ)<64*(Real.exp 1+1) by positivity)).2
  ring_nf
  linarith

theorem actual_line_left_outer_dense_seed {q b c C : ℝ}
    (hq : 0<q) (hQ : q<1) (hb : 0<b) (hc : 0<c) (hC : 0<C)
    (ballistic : ∀ t≥0,∀ ξ : State,
      trueMarkedLowerTail hq.le hQ.le t (b*t) ξ≤C*Real.exp (-c*t))
    (x : Layout) (j seed : ℤ) (L : ℝ) (hL : 16≤L)
    (hRoom : 1≤(b*denseSeedTime/2)*L)
    (hseed : x seed=true) (hsl : seed≤j)
    (hDist : (j:ℝ)-seed≤(1+b*denseSeedTime/2)*L)
    (hNone : ¬∃ y : ℤ, x y=true ∧ Int.natAbs (y-j)≤⌊L⌋₊-⌊L⌋₊/4) :
    actualLineHealthyBall q (denseSeedTime*L) x j ⌊L⌋₊ ≤
      C*Real.exp (-c*(denseSeedTime*L)) + 261*Real.exp (-(1/32:ℝ)*L) := by
  let R := ⌊L⌋₊
  let d := R/4
  let t := denseSeedTime*L
  let ell := j-(R:ℤ)
  let u := j-2*(d:ℤ)
  let K := Finset.Icc ell u
  let S := (Finset.Icc seed j).filter (fun i=>x i)
  have HS : S.Nonempty := ⟨seed,by simp [S,hsl,hseed]⟩
  let w := S.max' HS
  have wmem : w∈S := Finset.max'_mem S HS
  have hwBounds : seed≤w ∧ w≤j ∧ x w=true := by
    simpa only [S,Finset.mem_filter,Finset.mem_Icc,and_assoc] using wmem
  have hwR : R-d < Int.natAbs (w-j) :=
    Nat.lt_of_not_ge (fun h=>hNone ⟨w,hwBounds.2.2,h⟩)
  have h0 : 0≤t := mul_nonneg denseSeedTime_pos.le (by linarith)
  have HR : (R:ℝ)≤L := Nat.floor_le (by linarith)
  have HR' : L<(R:ℝ)+1 := Nat.lt_floor_add_one _
  have HR8 : 8≤R := by
    have H : (8:ℝ)≤(R:ℝ) := by
      have H : (16:ℕ)≤R := Nat.le_floor (by exact_mod_cast hL)
      exact_mod_cast (by omega : (8:ℕ)≤R)
    exact_mod_cast H
  have HD : (R:ℝ)/8 ≤ d := by
    have H : R≤8*d := by unfold d; omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by exact_mod_cast (by omega : R≤d*8))
  have HD4 : (4:ℝ)*d≤R := by exact_mod_cast (by unfold d; omega : (4:ℕ)*d≤R)
  have HT : L≤2*(R:ℝ) := by
    have H : (8:ℝ)≤(R:ℝ) := by exact_mod_cast HR8
    linarith only [H,HR']
  have HE : Real.exp 1*t≤(R:ℝ)/32 := by
    have e := mul_le_mul_of_nonneg_right denseSeedTime_exp_le (show 0≤L by linarith)
    change Real.exp 1*(denseSeedTime*L)≤_
    nlinarith only [e,HT]
  have HT2 : 2*t≤(R:ℝ)/16 := by
    have h := mul_le_mul_of_nonneg_right denseSeedTime_le (show 0≤L by linarith)
    change 2*(denseSeedTime*L)≤_
    nlinarith only [h,HT]
  have hEll : (ell:ℝ)-w≤b*t := by
    have hwSeed : (seed:ℝ)≤w := by exact_mod_cast hwBounds.1
    dsimp [ell,t]
    push_cast
    nlinarith only [hwSeed,hDist,HR',hRoom]
  have hUpper : (R:ℝ)/4 ≤ (u:ℝ)-w := by
    have hW : (w:ℝ) ≤ j-((R:ℝ)-d) := by
      have H : w≤j-((R:ℤ)-(d:ℤ)) := by omega
      exact_mod_cast H
    dsimp [u]
    push_cast
    linarith only [hW,HD4]
  have HG : lineLimit q t (healthyObs K) (cutRight w x) ≤
      C*Real.exp (-c*t)+Real.exp (2*t-((u:ℝ)-w)) :=
    actual_cut_line_strip_healthy_bound hq.le hQ.le h0 ballistic x w ell u hwBounds.2.2 hEll
  have Hf : healthyObs K (cutRight w x)≤1 := by
    rw [healthyObs_set_exact]
    split <;> norm_num
  have HX (a : ℤ) (ha : a∈K) (i : ℤ) (h1 : a-(d:ℤ) < i) (h2 : i < a+(d:ℤ)) :
      x i=cutRight w x i := by
    have ia : i≤j := by
      simp only [K,Finset.mem_Icc,u] at ha
      omega
    by_cases E : w < i
    · have Hi : seed ≤ i := by omega
      by_cases v : x i=true
      · have HM : i∈S := by simp [S,Hi,ia,v]
        exact False.elim ((not_lt_of_ge (Finset.le_max' S i HM)) E)
      · simp [cutRight,E,Bool.eq_false_of_not_eq_true v]
    · simp [cutRight,E]
  have Hcoupl := actualLineCylinder_same_clock_comparison q t hq.le hQ.le h0 (healthyObs K) K
    (healthyObs_depends K) x (cutRight w x) d HX
  simp_rw [← lineLimit_eq_actualLineCylinder hq.le hQ.le h0] at Hcoupl
  have HK : K⊆ballSites j R := by
    intro a ha
    simp only [K,ell,u,ballSites,Finset.mem_Icc] at ha ⊢
    omega
  have Hcard : (K.card:ℝ)≤2*(R:ℝ)+1 := by
    have HB := Finset.card_le_card HK
    have H' : (ballSites j R).card=2*R+1 := by unfold ballSites; rw [Int.card_Icc]; omega
    rw [H'] at HB
    exact_mod_cast HB
  have Hcoeff : 2*‖healthyObs K‖*(K.card:ℝ)*2≤4*(2*(R:ℝ)+1) := by
    have H1 := healthyObs_norm_le K
    have H2 := mul_le_mul H1 Hcard (Nat.cast_nonneg _) (by norm_num : (0:ℝ)≤1)
    nlinarith only [H2]
  have Hexp : Real.exp 1*t-(d:ℝ)≤-3*(R:ℝ)/32 := by linarith only [HE,HD]
  have Hpref : 4*(2*(R:ℝ)+1)≤260*Real.exp ((R:ℝ)/32) := by
    have E := Real.add_one_le_exp ((R:ℝ)/32)
    have E1 : 1≤Real.exp ((R:ℝ)/32) := by simpa using Real.exp_le_exp.mpr (by positivity : 0≤(R:ℝ)/32)
    linarith only [E,E1]
  have Hbound : (2*‖healthyObs K‖)*(K.card:ℝ)*(2*t^d/(d.factorial:ℝ)) ≤
      260*Real.exp (-(1/32:ℝ)*L) := by
    calc
      _ = (2*‖healthyObs K‖*(K.card:ℝ)*2)*(t^d/(d.factorial:ℝ)) := by ring
      _ ≤ 4*(2*(R:ℝ)+1)*Real.exp (Real.exp 1*t-(d:ℝ)) :=
        mul_le_mul Hcoeff (exp_clock_tail_term h0 d) (by positivity) (by positivity)
      _ ≤ (260*Real.exp ((R:ℝ)/32))*Real.exp (-3*(R:ℝ)/32) :=
        mul_le_mul Hpref (Real.exp_le_exp.mpr Hexp) (Real.exp_nonneg _) (by positivity)
      _ = 260*Real.exp (-(R:ℝ)/16) := by rw [mul_assoc,← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [HT])) (by norm_num)
  have Hup : Real.exp (2*t-((u:ℝ)-w))≤Real.exp (-(1/32:ℝ)*L) :=
    Real.exp_le_exp.mpr (by linarith only [HT2,hUpper,HT])
  have HM := lineLimit_test_mono hq.le hQ.le h0 (healthyObs (ballSites j R)) (healthyObs K)
    (healthyObs_mono_subset HK) x
  rw [lineLimit_eq_actualLineCylinder hq.le hQ.le h0] at HM
  have Hdif := (le_abs_self (lineLimit q t (healthyObs K) x-lineLimit q t (healthyObs K) (cutRight w x))).trans
    (Hcoupl.trans Hbound)
  exact HM.trans (by linarith only [Hdif,HG,Hup])

/-- Equation (3): a single vacancy in the paper's wider ball seeds the
actual infinite line at time a₀ L. The theorem takes all sufficiently
large real radii, retaining the set of integer sites at nonintegral L. -/
theorem actual_line_one_vacancy_to_dense_seed {q : ℝ} (hq : 0<q) (hQ : q<1) :
    ∃ a e c C L₀ : ℝ, 0<a ∧ 0<e ∧ 0<c ∧ 0<C ∧ 0<L₀ ∧
      ∀ L≥L₀, ∀ (j : ℤ) (x : Layout),
        (∃ y : ℤ, x y=true ∧ |(y:ℝ)-j|≤(1+e)*L) →
        actualLineHealthyBall q (a*L) x j ⌊L⌋₊ ≤ C*Real.exp (-c*L) := by
  obtain ⟨b,c,C,hb,hc,hC,Hb⟩ := actual_right_front_uniform_ballistic_lower_tail hq hQ
  let a := denseSeedTime
  let e := b*a/2
  let c' := min (c*a) (1/32:ℝ)
  let L₀ := max 16 (1/e)
  have ha : 0<a := denseSeedTime_pos
  have he : 0<e := by unfold e; positivity
  have hc' : 0<c' := lt_min (mul_pos hc ha) (by norm_num)
  refine ⟨a,e,c',C+261,L₀,ha,he,hc',by linarith,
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

#print axioms actual_line_one_vacancy_to_dense_seed
end FA1FLine
