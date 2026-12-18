import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

open Filter Set MeasureTheory
open scoped Topology BigOperators
namespace LifshitzThree

noncomputable def bterm (ν : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  u^n / ((n.factorial:ℝ)*((n+ν).factorial:ℝ))

noncomputable def J (ν : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (-1:ℝ)^n * bterm ν (x^2/4) n

theorem bterm_nonneg (ν : ℕ) {u : ℝ} (hu : 0≤u) (n : ℕ) : 0≤ bterm ν u n := by
  unfold bterm
  positivity

theorem bterm_step (ν : ℕ) (u : ℝ) (n : ℕ) :
    bterm ν u (n+1) = u / ((n+1:ℝ)*(n+ν+1)) * bterm ν u n := by
  unfold bterm
  rw [show n+1+ν=n+ν+1 by omega,Nat.factorial_succ,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem bterm_le (ν : ℕ) {u v : ℝ} (hu : 0≤u) (huv : u≤v) (n : ℕ) :
    bterm ν u n ≤ bterm ν v n := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ hu huv n

theorem bterm_summable_4 (ν : ℕ) : Summable (bterm ν 4) := by
  apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
  refine eventually_atTop.2 ⟨3,?_⟩
  intro n hn
  rw [bterm_step,Real.norm_of_nonneg,Real.norm_of_nonneg (bterm_nonneg ν (by norm_num) n)]
  · apply mul_le_mul_of_nonneg_right _ (bterm_nonneg ν (by norm_num) n)
    apply (div_le_iff₀ (by positivity)).2
    have h : (3:ℝ)≤n := by exact_mod_cast hn
    have hν : (0:ℝ)≤ν := by positivity
    nlinarith only [mul_nonneg (by linarith : 0≤(n:ℝ)-3) (by linarith : 0≤(n:ℝ)+ν+1),
      mul_nonneg (by linarith : 0≤(n:ℝ)+ν-3) (by norm_num : 0≤(4:ℝ))]
  · exact mul_nonneg (by positivity) (bterm_nonneg ν (by norm_num) n)

theorem bterm_summable (ν : ℕ) {u : ℝ} (hu : u ∈ Icc 0 4) : Summable (bterm ν u) := by
  refine Summable.of_nonneg_of_le (bterm_nonneg ν hu.1) (bterm_le ν hu.1 hu.2) (bterm_summable_4 ν)

theorem bterm_antitone4 (ν : ℕ) {u : ℝ} (hu : u ∈ Icc 0 4) :
    Antitone (fun n => bterm ν u (n+4)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [show n+1+4=n+4+1 by omega,bterm_step]
  apply mul_le_of_le_one_left (bterm_nonneg ν hu.1 _)
  apply (div_le_iff₀ (by positivity)).2
  push_cast
  have hn : (0:ℝ)≤n := by positivity
  have hν : (0:ℝ)≤ν := by positivity
  nlinarith only [hu.2,mul_nonneg hn (by linarith : 0≤(n:ℝ)+ν+5),mul_nonneg hν (by norm_num : 0≤(5:ℝ))]

theorem J_cont_on (ν : ℕ) : ContinuousOn (J ν) (Icc 0 4) := by
  unfold J
  apply continuousOn_tsum (u := bterm ν 4)
  · intro n
    unfold bterm
    fun_prop
  · exact bterm_summable_4 ν
  · intro n x hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (bterm_nonneg ν (by positivity) n)]
    apply bterm_le ν (by positivity)
    nlinarith only [mul_nonneg (by linarith [hx.2] : 0≤4-x) (by linarith [hx.1] : 0≤4+x)]

theorem J0_pos (x : ℝ) (hx : x ∈ Icc 0 (7/3)) : 0<J 0 x := by
  let u := x^2/4
  have hu0 : 0≤u := by positivity
  have hu49 : u≤49/36 := by
    dsimp [u]
    nlinarith only [mul_nonneg (by linarith [hx.2] : 0≤7/3-x) (by linarith [hx.1] : 0≤7/3+x)]
  have hu : u ∈ Icc 0 4 := ⟨hu0,hu49.trans (by norm_num)⟩
  have hsum := (bterm_summable 0 hu).alternating
  have hs : Summable (fun n => bterm 0 u (n+4)) :=
    (summable_nat_add_iff 4).2 (bterm_summable 0 hu)
  have htail := (bterm_antitone4 0 hu).alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 0
  simp only [mul_zero,Finset.range_zero,Finset.sum_empty] at htail
  change 0<∑' n : ℕ, (-1:ℝ)^n*bterm 0 u n
  rw [←hsum.sum_add_tsum_nat_add 4]
  have ht : ∑' n : ℕ, (-1:ℝ)^(n+4)*bterm 0 u (n+4) =
      ∑' n : ℕ, (-1:ℝ)^n*bterm 0 u (n+4) := by
    congr 1; funext n; rw [pow_add]; norm_num
  rw [ht]
  have hpoly : 0<1-u+u^2/4-u^3/36 := by
    have h1 : 0≤(49/36-u)*(1-(49/36+u)/4) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0≤(49/36-u)*((49/36)^2+(49/36)*u+u^2)/36 := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
    nlinarith only [h1,h2]
  have he : (∑ i ∈ Finset.range 4, (-1:ℝ)^i*bterm 0 u i)=1-u+u^2/4-u^3/36 := by
    norm_num [Finset.sum_range_succ,bterm,Nat.factorial_succ]
    ring
  linarith

theorem J1_neg_four : J 1 4 < 0 := by
  have hu : (4:ℝ) ∈ Icc 0 4 := by constructor <;> norm_num
  have hs : Summable (fun n => bterm 1 4 (n+5)) :=
    (summable_nat_add_iff 5).2 (bterm_summable_4 1)
  have ha : Antitone (fun n => bterm 1 4 (n+5)) := by
    intro n m h
    simpa only [show ∀ i : ℕ, i + 5 = i+1+4 by omega] using
      (bterm_antitone4 1 hu) (Nat.succ_le_succ h)
  have ht := ha.alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 0
  simp only [mul_zero,Finset.range_zero,Finset.sum_empty] at ht
  unfold J
  norm_num only [show (4:ℝ)^2/4=4 by norm_num]
  rw [←(bterm_summable_4 1).alternating.sum_add_tsum_nat_add 5]
  have htail : ∑' n : ℕ, (-1:ℝ)^(n+5)*bterm 1 4 (n+5) =
      -(∑' n : ℕ, (-1:ℝ)^n*bterm 1 4 (n+5)) := by
    rw [←tsum_neg]
    congr 1; funext n; rw [pow_add]; norm_num
  rw [htail]
  have he : (∑ i ∈ Finset.range 5, (-1:ℝ)^i*bterm 1 4 i)=-(1/45) := by
    norm_num [Finset.sum_range_succ,bterm,Nat.factorial_succ]
  linarith only [ht,he]

theorem J_at_zero (ν : ℕ) : J ν 0 = 1/(ν.factorial:ℝ) := by
  unfold J
  rw [tsum_eq_single 0]
  · simp [bterm]
  · intro n hn
    simp [bterm,zero_pow hn]

theorem exists_J1_root_lt_four : ∃ x ∈ Ioo 0 4, J 1 x=0 := by
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤4) (J_cont_on 1)
    (show (0:ℝ) ∈ Icc (J 1 4) (J 1 0) from ⟨J1_neg_four.le,by rw [J_at_zero]; positivity⟩)
  have h0 : x≠0 := by intro h; rw [h,J_at_zero] at hz; norm_num at hz
  have h4 : x≠4 := by intro h; rw [h] at hz; linarith only [hz,J1_neg_four]
  exact ⟨x,⟨lt_of_le_of_ne hx.1 h0.symm,lt_of_le_of_ne hx.2 h4⟩,hz⟩

noncomputable def Jthree (x : ℝ) : ℝ := Real.sin x - x*Real.cos x

theorem Jthree_neg : Jthree (9/2) < 0 := by
  let y := 3*Real.pi/2 - 9/2
  have hpy : Real.pi/2-y=9/2-Real.pi := by dsimp [y]; ring
  have h0 : 0<y := by dsimp [y]; linarith [Real.pi_gt_d2]
  have h1 : y<(213:ℝ)/1000 := by dsimp [y]; linarith [Real.pi_lt_d4]
  have hs : Real.sin y≤y := Real.sin_le h0.le
  have hc := Real.one_sub_sq_div_two_le_cos (x:=y)
  have hy2 : y^2≤((213:ℝ)/1000)^2 :=
    pow_le_pow_left₀ h0.le h1.le 2
  have hSin : Real.sin (9/2)=-Real.cos y := by
    rw [show (9/2:ℝ)=Real.pi/2-y+Real.pi by rw [hpy]; ring,Real.sin_add_pi,Real.sin_pi_div_two_sub]
  have hCos : Real.cos (9/2)=-Real.sin y := by
    rw [show (9/2:ℝ)=Real.pi/2-y+Real.pi by rw [hpy]; ring,Real.cos_add_pi,Real.cos_pi_div_two_sub]
  unfold Jthree
  rw [hSin,hCos]
  linarith only [h1,hc,hy2,hs]

theorem exists_Jthree_root : ∃ x ∈ Ioo Real.pi (9/2), Jthree x=0 := by
  have hπ : 0<Jthree Real.pi := by simp [Jthree,Real.pi_pos]
  have hc : Continuous Jthree := by unfold Jthree; fun_prop
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (by linarith [Real.pi_lt_d2] : Real.pi≤9/2)
    hc.continuousOn (show (0:ℝ) ∈ Icc (Jthree (9/2)) (Jthree Real.pi)
    from ⟨Jthree_neg.le,hπ.le⟩)
  have h0 : x≠Real.pi := by intro h; rw [h] at hz; linarith only [hz,hπ]
  have h4 : x≠9/2 := by intro h; rw [h] at hz; linarith only [hz,Jthree_neg]
  exact ⟨x,⟨lt_of_le_of_ne hx.1 h0.symm,lt_of_le_of_ne hx.2 h4⟩,hz⟩

theorem actual_ratio_2D (r0 r1 : ℝ) (h0 : 0<r0) (h1 : 0<r1)
    (hz : J 0 r0=0) (hfirst : ∀ x>0, J 1 x=0 → r1≤x) :
    (r1/r0)^2<3 := by
  obtain ⟨x,hx,hx0⟩ := exists_J1_root_lt_four
  have hr1 := (hfirst x hx.1 hx0).trans_lt hx.2
  have hr0 : 7/3<r0 := by
    by_contra! h
    exact (J0_pos r0 ⟨h0.le,h⟩).ne' hz
  have hr : r1/r0<12/7 := by
    apply (div_lt_iff₀ h0).2
    linarith
  exact (pow_lt_pow_left₀ hr (by positivity) (by decide : 2≠0)).trans (by norm_num)

theorem actual_ratio_3D (r1 : ℝ) (h1 : 0<r1)
    (hfirst : ∀ x>Real.pi, Jthree x=0 → r1≤x) :
    (r1/Real.pi)^3<3 := by
  obtain ⟨x,hx,hx0⟩ := exists_Jthree_root
  have hr1 := (hfirst x hx.1 hx0).trans_lt hx.2
  have hr : r1/Real.pi<225/157 := by
    apply (div_lt_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_d2]
  exact (pow_lt_pow_left₀ hr (by positivity) (by decide : 3≠0)).trans (by norm_num)

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def vol {d : ℕ} (U : Set (E d)) : ℝ := volume.real U

def ellipsoid {d : ℕ} (L : E d ≃L[ℝ] E d) (r : ℝ) : Set (E d) :=
  L '' Metric.ball 0 r

noncomputable def ballConstant (d : ℕ) : ℝ :=
  if d=2 then Real.pi else Real.pi*4/3

theorem ballConstant_pos (d : ℕ) : 0<ballConstant d := by
  unfold ballConstant
  split <;> positivity

theorem ellipsoid_volume {d : ℕ} (hd : d=2 ∨ d=3) (L : E d ≃L[ℝ] E d)
    (r : ℝ) (hr : 0≤r) :
    vol (ellipsoid L r) = |LinearMap.det (L.toContinuousLinearMap.toLinearMap)| * ballConstant d * r^d := by
  unfold vol ellipsoid Measure.real
  rw [Measure.addHaar_image_continuousLinearEquiv]
  rcases hd with rfl|rfl
  · rw [EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal Real.pi_pos.le]
    norm_num [ballConstant]; ring
  · rw [EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity : 0≤Real.pi*4/3)]
    norm_num [ballConstant]; ring

theorem vol_nonneg {d : ℕ} (U : Set (E d)) : 0≤vol U := ENNReal.toReal_nonneg

def LevelCount (α : Type*) (lev : α→ℕ→ℝ) (k : ℕ) : Prop :=
  ∃ f : Fin k → α × ℕ, Function.Injective f ∧
    ∀ i, (f i).2 < k ∧ lev (f i).1 (f i).2≤1

theorem levelCount_le_of_each_first {α : Type*} [Fintype α] (lev : α→ℕ→ℝ)
    (hstrict : ∀ i : α, ∀ j : ℕ, 1≤j → 1<lev i j) (h : LevelCount α lev 3) :
    3≤Fintype.card α := by
  obtain ⟨f,hfi,hf⟩ := h
  have hz (i : Fin 3) : (f i).2=0 := by
    by_contra hh
    exact (not_lt_of_ge (hf i).2) (hstrict (f i).1 _ (Nat.one_le_iff_ne_zero.mpr hh))
  have hInj : Function.Injective (fun i => (f i).1) := by
    intro i j hij
    apply hfi
    exact Prod.ext hij (by rw [hz,hz])
  simpa using Fintype.card_le_of_injective _ hInj

/-- The minimum volume over the bounded quasi-open class for the first three levels ≤ 1. -/
noncomputable def V3 {d : ℕ} (admissible : Set (E d) → Prop)
    (spectrum : Set (E d) → ℕ → ℝ) : ℝ :=
  sInf (vol '' {U | admissible U ∧ spectrum U 2 ≤ 1})

theorem V3_lowerBounded {d : ℕ} (admissible : Set (E d) → Prop)
    (spectrum : Set (E d) → ℕ → ℝ) :
    BddBelow (vol '' {U | admissible U ∧ spectrum U 2 ≤ 1}) := by
  refine ⟨0,?_⟩
  rintro x ⟨U,hU,rfl⟩
  exact vol_nonneg U

theorem deterministic_volume_gap {d : ℕ} (hd : d=2 ∨ d=3)
    (L : E d ≃L[ℝ] E d) (r0 r1 : ℝ) (hr0 : 0<r0) (hr1 : 0<r1)
    (hRatio : (r1/r0)^d<3)
    (admissible : Set (E d) → Prop) (spectrum : Set (E d) → ℕ → ℝ)
    (ordered : ∀ U, Monotone (spectrum U))
    (hKrahn : ∀ U, admissible U → spectrum U 1≤1 → 2*vol (ellipsoid L r0)≤vol U)
    (hTwoWell : ∀ U, admissible U → spectrum U 1≤1 →
      vol U=2*vol (ellipsoid L r0) →
      ∃ well : Bool → Set (E d),
        (∀ i : Bool, 1<spectrum (well i) 1) ∧
        (spectrum U 2≤1 → LevelCount Bool (fun i => spectrum (well i)) 3))
    (hBall : admissible (ellipsoid L r1) ∧ spectrum (ellipsoid L r1) 2≤1)
    (hAttain : ∃ U, admissible U ∧ spectrum U 2≤1 ∧ vol U=V3 admissible spectrum) :
    2*vol (ellipsoid L r0)<V3 admissible spectrum ∧
      V3 admissible spectrum<3*vol (ellipsoid L r0) := by
  obtain ⟨U,hU,hU3,hUV⟩ := hAttain
  have hU2 := (ordered U (by decide : (1:ℕ)≤2)).trans hU3
  have hlower := hKrahn U hU hU2
  have hne : vol U≠2*vol (ellipsoid L r0) := by
    intro he
    obtain ⟨well,hgap,hsplit⟩ := hTwoWell U hU hU2 he
    have hImpossible := levelCount_le_of_each_first (fun i => spectrum (well i))
      (fun i j hj => (hgap i).trans_le (ordered (well i) hj)) (hsplit hU3)
    simp at hImpossible
  refine ⟨hUV ▸ lt_of_le_of_ne hlower hne.symm,?_⟩
  have hle : V3 admissible spectrum ≤ vol (ellipsoid L r1) :=
    csInf_le (V3_lowerBounded admissible spectrum) ⟨_,hBall,rfl⟩
  have hr : r1^d<3*r0^d := by
    rw [div_pow] at hRatio
    exact (div_lt_iff₀ (by positivity)).mp hRatio
  apply hle.trans_lt
  rw [ellipsoid_volume hd L r1 hr1.le,ellipsoid_volume hd L r0 hr0.le]
  have hdet : LinearMap.det (L.toContinuousLinearMap.toLinearMap)≠0 :=
    L.toLinearEquiv.isUnit_det'.ne_zero
  have hm := mul_lt_mul_of_pos_left hr
    (mul_pos (abs_pos.mpr hdet) (ballConstant_pos d))
  linarith only [hm]

noncomputable def slots {α : Type*} (f : Fin 3 → α × ℕ) (a : α) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter fun i => (f i).1=a

theorem mem_slots {α : Type*} (f : Fin 3 → α × ℕ) (a : α) (i : Fin 3) :
    i∈slots f a ↔ (f i).1=a := by
  classical
  simp [slots]

theorem slots_sum {α : Type*} [Fintype α] (f : Fin 3 → α × ℕ) :
    ∑ a, (slots f a).card=3 := by
  classical
  exact ((Finset.card_eq_sum_card_fiberwise
      (f := fun i => (f i).1) (s := (Finset.univ : Finset (Fin 3))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm).trans (by simp)

theorem slots_le {α : Type*} (f : Fin 3 → α × ℕ) (a : α) : (slots f a).card≤3 := by
  classical
  exact (Finset.card_le_univ (slots f a)).trans (by simp)

theorem trial_phase_level {α : Type*} (lev : α→ℕ→ℝ) (f : Fin 3 → α × ℕ)
    (hInj : Function.Injective f) (hfeas : ∀ i, lev (f i).1 (f i).2≤1)
    (hmono : ∀ a, Monotone (lev a)) (a : α) (j : ℕ)
    (hj : j<(slots f a).card) : lev a j≤1 := by
  classical
  by_contra! he
  have hcard : (slots f a).card≤(Finset.range j).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin 3 => (f i).2)
    · intro i hi
      have ha := (mem_slots f a i).1 hi
      have hf := hfeas i
      rw [ha] at hf
      apply Finset.mem_range.2
      by_contra! h
      exact (not_lt_of_ge hf) (he.trans_le (hmono a h))
    · intro i hi k hk eq
      apply hInj
      exact Prod.ext (((mem_slots f a i).1 hi).trans ((mem_slots f a k).1 hk).symm) eq
  exact (not_le_of_gt hj) (by simpa using hcard)

theorem deterministic_single_phase {α : Type*} [Fintype α] {d : ℕ}
    (L : E d ≃L[ℝ] E d) (r0 : ℝ)
    (admissible : Set (E d) → Prop) (spectrum : Set (E d) → ℕ → ℝ)
    (ordered : ∀ U, Monotone (spectrum U))
    (hFK : ∀ U, admissible U → spectrum U 0≤1 → vol (ellipsoid L r0)≤vol U)
    (hKrahn : ∀ U, admissible U → spectrum U 1≤1 → 2*vol (ellipsoid L r0)≤vol U)
    (hsmall : V3 admissible spectrum < 3*vol (ellipsoid L r0))
    (phase : α → Set (E d)) (hph : ∀ a, admissible (phase a))
    (hLevels : LevelCount α (fun a => spectrum (phase a)) 3)
    (hTotal : ∑ a, vol (phase a) = V3 admissible spectrum) :
    ∃ a : α, spectrum (phase a) 2≤1 ∧
      vol (phase a)=V3 admissible spectrum ∧ ∀ b, b≠a → vol (phase b)=0 := by
  classical
  obtain ⟨f,hInj,hfeas⟩ := hLevels
  have hs (a : α) (j : ℕ) (hj : j<(slots f a).card) : spectrum (phase a) j≤1 :=
    trial_phase_level (fun a => spectrum (phase a)) f hInj (fun i => (hfeas i).2)
      (fun a => ordered (phase a)) a j hj
  obtain ⟨a,ha⟩ : ∃ a, (slots f a).card=3 := by
    by_contra! hn
    have hslot (a : α) : (slots f a).card≤2 := by have h := slots_le f a; have h' := hn a; omega
    have hcost (a : α) : ((slots f a).card:ℝ)*vol (ellipsoid L r0)≤vol (phase a) := by
      have h := hslot a
      interval_cases hc : (slots f a).card
      · simpa only [Nat.cast_zero,zero_mul] using vol_nonneg (phase a)
      · simpa only [Nat.cast_one,one_mul] using hFK (phase a) (hph a) (hs a 0 (by omega))
      · change 2*vol (ellipsoid L r0)≤vol (phase a)
        exact hKrahn (phase a) (hph a) (hs a 1 (by omega))
    have hsum := Finset.sum_le_sum (fun a (_ : a ∈ (Finset.univ : Finset α)) => hcost a)
    rw [←Finset.sum_mul, hTotal, ←Nat.cast_sum,slots_sum] at hsum
    exact (not_le_of_gt hsmall) hsum
  have hSpec := hs a 2 (by omega)
  have hlo : V3 admissible spectrum ≤ vol (phase a) :=
    csInf_le (V3_lowerBounded admissible spectrum) ⟨phase a,⟨hph a,hSpec⟩,rfl⟩
  have hex : vol (phase a)=V3 admissible spectrum :=
    le_antisymm ((Finset.single_le_sum (f:=fun b => vol (phase b))
      (fun b _ => vol_nonneg _) (Finset.mem_univ a)).trans_eq hTotal) hlo
  refine ⟨a,hSpec,hex,?_⟩
  intro b hb
  have hRem : ∑ i ∈ Finset.univ.erase a, vol (phase i)=0 := by
    have he := Finset.sum_erase_add (s := Finset.univ) (fun i => vol (phase i)) (Finset.mem_univ a)
    linarith only [hTotal,hex,he]
  have hle := Finset.single_le_sum (f:=fun i => vol (phase i))
    (fun i _ => vol_nonneg _) (Finset.mem_erase.mpr ⟨hb,Finset.mem_univ b⟩)
  rw [hRem] at hle
  exact le_antisymm hle (vol_nonneg _)

def BallRoots (d : ℕ) (r0 r1 : ℝ) : Prop :=
  (d=2 ∧ 0<r0 ∧ 0<r1 ∧ J 0 r0=0 ∧ J 1 r1=0 ∧
    (∀ x>0, J 1 x=0 → r1≤x)) ∨
  (d=3 ∧ r0=Real.pi ∧ Real.pi<r1 ∧ Jthree r1=0 ∧
    (∀ x>Real.pi, Jthree x=0 → r1≤x))

theorem BallRoots.verified_ratio {d : ℕ} {r0 r1 : ℝ} (h : BallRoots d r0 r1) :
    (d=2 ∨ d=3) ∧ 0<r0 ∧ 0<r1 ∧ (r1/r0)^d<3 := by
  rcases h with ⟨rfl,h0,h1,hz0,_,hfirst⟩ | ⟨rfl,rfl,h1,_,hfirst⟩
  · exact ⟨Or.inl rfl,h0,h1,actual_ratio_2D r0 r1 h0 h1 hz0 hfirst⟩
  · exact ⟨Or.inr rfl,Real.pi_pos,Real.pi_pos.trans h1,
      actual_ratio_3D r1 (Real.pi_pos.trans h1) hfirst⟩

def translate {d : ℕ} (x : E d) (U : Set (E d)) : Set (E d) := (fun y => x+y) '' U

structure SpectrumInputs {d : ℕ} (L : E d ≃L[ℝ] E d) (r0 r1 : ℝ)
    (admissible : Set (E d) → Prop) (spectrum : Set (E d) → ℕ → ℝ) : Prop where
  ordered : ∀ U, Monotone (spectrum U)
  ellipsoid_admissible : ∀ r>0, admissible (ellipsoid L r)
  angular_modes : ∀ r>0, spectrum (ellipsoid L r) 2 ≤ (r1/r)^2
  ground_simple : spectrum (ellipsoid L r0) 0=1 ∧ 1<spectrum (ellipsoid L r0) 1
  translation : ∀ x j, spectrum (translate x (ellipsoid L r0)) j = spectrum (ellipsoid L r0) j
  faber_krahn : ∀ U, admissible U → spectrum U 0≤1 → vol (ellipsoid L r0)≤vol U
  krahn_szego : ∀ U, admissible U → spectrum U 1≤1 → 2*vol (ellipsoid L r0)≤vol U
  equality_split : ∀ U, admissible U → spectrum U 1≤1 →
    vol U=2*vol (ellipsoid L r0) →
    ∃ x : Bool → E d, (spectrum U 2≤1 → LevelCount Bool
      (fun i => spectrum (translate (x i) (ellipsoid L r0))) 3)
  attains : ∃ U, admissible U ∧ spectrum U 2≤1 ∧ vol U=V3 admissible spectrum

theorem partIV_actual_three_level_volume_and_phase {d : ℕ} (L : E d ≃L[ℝ] E d)
    (r0 r1 : ℝ) (roots : BallRoots d r0 r1)
    (admissible : Set (E d) → Prop) (spectrum : Set (E d) → ℕ → ℝ)
    (classicalSpectralFacts : SpectrumInputs L r0 r1 admissible spectrum) :
    (2*vol (ellipsoid L r0)<V3 admissible spectrum ∧
      V3 admissible spectrum<3*vol (ellipsoid L r0)) ∧
    (∀ (phase : (Fin d → Bool) → Set (E d)),
      (∀ a, admissible (phase a)) → LevelCount (Fin d → Bool) (fun a => spectrum (phase a)) 3 →
      (∑ a, vol (phase a) = V3 admissible spectrum) →
      ∃ a, spectrum (phase a) 2≤1 ∧
        (0<vol (phase a) ∧ ∀ b, b≠a → vol (phase b)=0)) := by
  obtain ⟨hd,hr0,hr1,hRatio⟩ := roots.verified_ratio
  let F := classicalSpectralFacts
  have hBall : admissible (ellipsoid L r1) ∧ spectrum (ellipsoid L r1) 2≤1 := by
    refine ⟨F.ellipsoid_admissible r1 hr1,?_⟩
    simpa [div_self hr1.ne'] using F.angular_modes r1 hr1
  have hgap := deterministic_volume_gap hd L r0 r1 hr0 hr1 hRatio admissible spectrum
    F.ordered F.krahn_szego (fun U hU h2 he => ?_) hBall F.attains
  · refine ⟨hgap,?_⟩
    intro phase hph hLevels hTotal
    obtain ⟨a,ha,ha',hRest⟩ := deterministic_single_phase L r0 admissible spectrum
      F.ordered F.faber_krahn F.krahn_szego hgap.2 phase hph hLevels hTotal
    refine ⟨a,ha,?_ ,hRest⟩
    rw [ha']
    linarith only [hgap.1,vol_nonneg (ellipsoid L r0)]
  · obtain ⟨x,hx⟩ := F.equality_split U hU h2 he
    exact ⟨fun i => translate (x i) (ellipsoid L r0), fun i =>
      (F.translation (x i) 1).symm ▸ F.ground_simple.2, hx⟩

end LifshitzThree

