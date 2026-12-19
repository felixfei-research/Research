import SpanGlobalProbability
import BrownianSpanPartIIUpper
import Mathlib.Topology.Perfect
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal NNReal
namespace BrownianSpanGlobal
open BrownianSpan

theorem printedComponents_card_mono (W : ℝ → ℝ) (pos : Bool) {s t a b : ℝ}
    (hst : s ≤ t) (h : Finite (LongComponents W pos s)) :
    Nat.card (PrintedLocalComponents W pos t a b) ≤ Nat.card (LongComponents W pos s) := by
  letI := h
  let f : PrintedLocalComponents W pos t a b → LongComponents W pos s :=
    fun C => ⟨C.1.1, C.1.2.1, hst.trans_lt C.1.2.2⟩
  have hi : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun C : LongComponents W pos s => C.1) hxy))
  letI := Finite.of_injective f hi
  exact Nat.card_le_card_of_injective f hi


theorem printed_upper_log_from_dyadic {W : ℝ → ℝ}
    (h : ∀ q : ℝ, Real.sqrt 2 < q → ∀ᶠ n : ℕ in atTop, ∀ pos : Bool,
      Finite (LongComponents W pos (invScale n)) ∧
      (Nat.card (LongComponents W pos (invScale n)) : ℝ) < q^n+1)
    {η : ℝ} (hη : 1/2 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a b : ℝ, ∀ pos : Bool,
      Real.log (Nat.card (PrintedLocalComponents W pos ε a b):ℝ)/Real.log (1/ε) ≤ η := by
  let α := (η+1/2)/2
  have hα : 1/2 < α := by dsimp [α]; linarith
  have hαη : α < η := by dsimp [α]; linarith
  have ha0 : 0 < α := by linarith
  let q : ℝ := (2:ℝ)^α
  have hq : Real.sqrt 2 < q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqlog : Real.log q = α * Real.log 2 := Real.log_rpow (by norm_num) α
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) ha0
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h q hq)
  let M : ℝ := max ((N:ℝ)+1) ((1+α)/(η-α))
  have hM : 0 < M := (by positivity : 0 < (N:ℝ)+1).trans_le (le_max_left ..)
  have hδ : 0 < Real.exp (-(M*Real.log 2)) := Real.exp_pos _
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ε < Real.exp (-(M*Real.log 2)) :=
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev] with ε he hε
  change 0 < ε at he
  have hlarge : M * Real.log 2 < Real.log (1/ε) := by
    rw [Real.log_div (by norm_num) he.ne', Real.log_one, zero_sub]
    have hh := Real.strictMonoOn_log he (Real.exp_pos _) hε
    rw [Real.log_exp] at hh
    linarith
  let L : ℝ := Real.log (1/ε)
  have hL : 0 < L := (mul_pos hM hlog2).trans hlarge
  let x : ℝ := L / Real.log 2
  have hx : M < x := (lt_div_iff₀ hlog2).2 hlarge
  have hx0 : 0 ≤ x := hM.le.trans hx.le
  let n : ℕ := ⌊x⌋₊ + 1
  have hn : N ≤ n := by
    have hh : (N:ℝ) ≤ x := le_trans (by linarith) ((le_max_left ((N:ℝ)+1) _).trans hx.le)
    exact (Nat.le_floor hh).trans (Nat.le_succ _)
  have hnUpper : (n:ℝ) ≤ x+1 := by
    exact_mod_cast (add_le_add_right (Nat.floor_le hx0) (1:ℝ))
  have hxn : x < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one x
  have hscale : invScale n ≤ ε := by
    have hh : L < (n:ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).1 hxn
    dsimp [L] at hh
    rw [Real.log_div (by norm_num) he.ne',Real.log_one,zero_sub] at hh
    have hpow : Real.log (invScale n) = -((n:ℝ) * Real.log 2) := by
      simp [invScale,Real.log_inv,Real.log_pow]
    exact (Real.strictMonoOn_log.le_iff_le (invScale_pos n) he).1 (by linarith)
  have hML : 1+α < (η-α)*x := by
    have hlt : (1+α)/(η-α) < x := (le_max_right _ _).trans_lt hx
    simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr hαη)).mp hlt
  intro a b pos
  obtain ⟨hf,hcnt⟩ := hN n hn pos
  have hcard := printedComponents_card_mono W pos (a := a) (b := b) hscale hf
  let k := Nat.card (PrintedLocalComponents W pos ε a b)
  change Real.log (k:ℝ)/L ≤ η
  by_cases hk : k = 0
  · simp [hk,show 0 ≤ η by linarith]
  have hk0 : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hpow : 1 ≤ q^n := one_le_pow₀ hq1.le
  have hkq : (k:ℝ) ≤ 2 * q^n := by
    have hh : (k:ℝ) ≤ Nat.card (LongComponents W pos (invScale n)) := by exact_mod_cast hcard
    linarith
  have hh : Real.log (k:ℝ) ≤ Real.log 2 + (n:ℝ)* (α*Real.log 2) := by
    have hh := Real.log_le_log hk0 hkq
    rwa [Real.log_mul (by norm_num) (pow_ne_zero _ (by linarith)),Real.log_pow,hqlog] at hh
  apply (div_le_iff₀ hL).2
  have h₁ := mul_le_mul_of_nonneg_right hnUpper (mul_nonneg ha0.le hlog2.le)
  have h₂ := mul_lt_mul_of_pos_right hML hlog2
  have h₃ : x * Real.log 2 = L := div_mul_cancel₀ L hlog2.ne'
  have hEnd : Real.log 2 + (x+1)*(α*Real.log 2) < η*L := by
    calc
      _ < η * (x * Real.log 2) := by nlinarith only [h₂]
      _ = _ := by rw [h₃]
  linarith


lemma cell_ediam {n : ℕ} (i : CellIdx n) :
    EMetric.diam (cell i) = ENNReal.ofReal (invScale n) := by
  rw [cell, Real.ediam_Icc]
  congr 1
  unfold cellLeft cellRight
  ring

set_option maxHeartbeats 400000 in
lemma dyadic_cover_dim_subseq {K : Set ℝ} {d q : ℝ} (hd : 0 < d)
    (hq : 0 ≤ q) (hr : q * (1/2:ℝ)^d < 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (F : ∀ n : ℕ, Finset (CellIdx (k n)))
    (hF : ∀ᶠ n in atTop, K ⊆ ⋃ i : {i // i ∈ F n}, cell i.1)
    (hC : ∀ᶠ n in atTop, (F n).card ≤ q^(k n)) :
    dimH K ≤ ENNReal.ofReal d := by
  let f (n : ℕ) := ENNReal.ofReal (invScale (k n))
  have hf : Tendsto f atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [f, invScale, inv_pow, one_div] using (ENNReal.tendsto_ofReal hpow).comp hk
  let g (n : ℕ) := ENNReal.ofReal ((q * (1/2:ℝ)^d)^(k n))
  have hg : Tendsto g atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q*(1/2:ℝ)^d by positivity) hr
    simpa [g] using (ENNReal.tendsto_ofReal hpow).comp hk
  have he := Measure.hausdorffMeasure_le_liminf_sum d K f hf
    (fun n (i : {i // i ∈ F n}) => cell i.1)
    (Eventually.of_forall fun n i => (cell_ediam i.1).le) hF
  have hb : ∀ᶠ n in atTop,
      (∑ i : {i // i ∈ F n}, EMetric.diam (cell i.1)^d) ≤ g n := by
    filter_upwards [hC] with n hn
    simp only [cell_ediam, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [ENNReal.ofReal_rpow_of_nonneg (invScale_pos (k n)).le hd.le]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hh : invScale (k n) ^ d = (((1/2:ℝ)^d)^(k n)) := by
      rw [invScale, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [mul_comm (k n:ℝ) d]
      norm_num
    rw [hh, mul_pow]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hz := he.trans (Filter.liminf_le_liminf hb)
  rw [hg.liminf_eq] at hz
  change dimH K ≤ (d.toNNReal : ℝ≥0∞)
  apply dimH_le_of_hausdorffMeasure_ne_top
  have hcast : (d.toNNReal : ℝ) = d := Real.coe_toNNReal d hd.le
  rw [hcast]
  exact ne_top_of_le_ne_top ENNReal.zero_ne_top hz


lemma dimH_upper_from_global {W : ℝ → ℝ}
    (h : ∀ q : ℝ, Real.sqrt 2 < q → ∀ᶠ n : ℕ in atTop,
      ∃ F : Finset (CellIdx n), (F.card:ℝ) < q^n ∧ CoversLags W 0 F) :
    dimH (realLagBoundary W) ≤ (1/2 : ℝ≥0∞) := by
  by_contra! hc
  obtain ⟨u,hu1,hu2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  let d := (u:ℝ)
  have hdu : (1/2:ℝ) < d := by
    have h : ((1/2 : ℝ≥0) : ℝ≥0∞) < (u:ℝ≥0∞) := by simpa using hu1
    have hh := ENNReal.coe_lt_coe.mp h
    exact_mod_cast hh
  have hd : 0 < d := by linarith
  let α := (d+1/2)/2
  let q : ℝ := 2^α
  have hα : 1/2 < α := by dsimp [α]; linarith
  have hαd : α < d := by dsimp [α]; linarith
  have hq : Real.sqrt 2 < q := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
  have hr : q * (1/2:ℝ)^d < 1 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) d)).2
      (by simpa [q] using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hαd)
  classical
  let F (n : ℕ) : Finset (CellIdx n) :=
    if h : ∃ F : Finset (CellIdx n), (F.card:ℝ) < q^n ∧ CoversLags W 0 F then h.choose else ∅
  have hF : ∀ᶠ n in atTop, (F n).card < q^n ∧ CoversLags W 0 (F n) := by
    filter_upwards [h q hq] with n hn
    simpa only [F,dif_pos hn] using hn.choose_spec
  have hcover : ∀ᶠ n in atTop, realLagBoundary W ⊆ ⋃ i : {i // i ∈ F n}, cell i.1 := by
    filter_upwards [hF] with n hn x hx
    rcases hx with ⟨l,hl,rfl⟩
    obtain ⟨i,hi,hm⟩ := hn.2 l hl l.2.1
    exact mem_iUnion.2 ⟨⟨i,hi⟩,hm⟩
  have hab := dyadic_cover_dim_subseq hd (show 0≤q by positivity) hr id tendsto_id F hcover
    (hF.mono fun _ hn => hn.1.le)
  have hreal : ENNReal.ofReal d = (u:ℝ≥0∞) := by simp [d]
  rw [hreal] at hab
  exact hu2.not_ge hab


def IsDyadicCover (K : Set ℝ) {n : ℕ} (F : Finset (CellIdx n)) : Prop :=
  K ⊆ ⋃ i : {i // i ∈ F}, cell i.1

lemma dyad_cover_exists {K : Set ℝ} (h : K ⊆ timeUnit) (n : ℕ) :
    ∃ m : ℕ, ∃ F : Finset (CellIdx n), F.card = m ∧ IsDyadicCover K F := by
  classical
  refine ⟨_, Finset.univ, rfl, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := dyad_cover n (h hx)
  exact mem_iUnion.2 ⟨⟨i,Finset.mem_univ _⟩,hi⟩

noncomputable def dyadBoxCount (K : Set ℝ) (n : ℕ) (h : K ⊆ timeUnit) : ℕ := by
  classical
  exact Nat.find (dyad_cover_exists h n)

lemma dyadBoxCount_spec {K : Set ℝ} (h : K ⊆ timeUnit) (n : ℕ) :
    ∃ F : Finset (CellIdx n), F.card = dyadBoxCount K n h ∧ IsDyadicCover K F := by
  classical
  exact Nat.find_spec (dyad_cover_exists h n)

lemma dyadBoxCount_le {K : Set ℝ} (h : K ⊆ timeUnit) {n : ℕ}
    {F : Finset (CellIdx n)} (hF : IsDyadicCover K F) : dyadBoxCount K n h ≤ F.card := by
  classical
  exact Nat.find_min' (dyad_cover_exists h n) ⟨F,rfl,hF⟩

lemma dyadBoxCount_pos {K : Set ℝ} (h : K ⊆ timeUnit) (hn : K.Nonempty) (n : ℕ) :
    0 < dyadBoxCount K n h := by
  obtain ⟨F,hcard,hF⟩ := dyadBoxCount_spec h n
  rw [← hcard]
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := mem_iUnion.1 (hF hx)
  exact Finset.card_pos.mpr ⟨i.1,i.2⟩

lemma boxEventual_lower {K : Set ℝ} (hK : K ⊆ timeUnit) (hH : (1/2:ℝ≥0∞) ≤ dimH K)
    {α : ℝ} (hα : α < 1/2) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)^(α*(n:ℝ)) < (dyadBoxCount K n hK : ℝ) := by
  classical
  by_contra hn
  have hf : ∃ k : ℕ → ℕ, (∀ j, j ≤ k j) ∧
      ∀ j, (dyadBoxCount K (k j) hK : ℝ) ≤ (2:ℝ)^(α*(k j:ℝ)) := by
    have hg (j : ℕ) : ∃ n ≥ j, (dyadBoxCount K n hK : ℝ) ≤ (2:ℝ)^(α*(n:ℝ)) := by
      by_contra! hh
      exact hn (eventually_atTop.2 ⟨j,hh⟩)
    choose k hk₁ hk₂ using hg
    exact ⟨k,hk₁,hk₂⟩
  obtain ⟨k,hk₁,hk₂⟩ := hf
  have hk : Tendsto k atTop atTop := tendsto_atTop.2 fun N =>
    eventually_atTop.2 ⟨N,fun j hj => hj.trans (hk₁ j)⟩
  choose F hFcard hF using fun n => dyadBoxCount_spec hK (k n)
  let d := (max 0 α + 1/2)/2
  have hd : 0 < d := by dsimp [d]; linarith [le_max_left 0 α]
  have hαd : α < d := by dsimp [d]; linarith [le_max_right (0:ℝ) α,max_lt (by norm_num : (0:ℝ)<1/2) hα]
  have hdhalf : d < 1/2 := by dsimp [d]; linarith [max_lt (by norm_num : (0:ℝ)<1/2) hα]
  let q : ℝ := 2^α
  have hr : q*(1/2:ℝ)^d < 1 := by
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num)]
    exact (mul_inv_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) d)).2
      (by simpa [q] using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hαd)
  have hC : ∀ᶠ n in atTop, (F n).card ≤ q^(k n) := Eventually.of_forall fun n => by
    rw [hFcard]
    simpa [q,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] using hk₂ n
  have hb := dyadic_cover_dim_subseq hd (show 0≤q by positivity) hr k hk F
    (Eventually.of_forall hF) hC
  have ht : ENNReal.ofReal d < (1/2:ℝ≥0∞) := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1/2)).2 hdhalf
    simpa using hh
  exact (not_lt_of_ge hH) (hb.trans_lt ht)


lemma boxCount_tendsto {W : ℝ → ℝ} {K : Set ℝ} (hSub : K ⊆ realLagBoundary W)
    (hK : K ⊆ timeUnit) (hNon : K.Nonempty) (hH : (1/2:ℝ≥0∞) ≤ dimH K)
    (h : ∀ q : ℝ, Real.sqrt 2 < q → ∀ᶠ n : ℕ in atTop,
      ∃ F : Finset (CellIdx n), (F.card:ℝ) < q^n ∧ CoversLags W 0 F) :
    Tendsto (fun n : ℕ => Real.log (dyadBoxCount K n hK : ℝ) / ((n:ℝ)*Real.log 2))
      atTop (𝓝 (1/2:ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : ∀ᶠ n : ℕ in atTop, 0<n := eventually_atTop.2 ⟨1,fun n hn => hn⟩
  apply tendsto_order.2
  constructor
  · intro α hα
    filter_upwards [hn,boxEventual_lower hK hH hα] with n hn h₁
    have hpow : 0 < (2:ℝ)^(α*(n:ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hh := Real.strictMonoOn_log hpow (hpow.trans h₁) h₁
    rw [Real.log_rpow (by norm_num)] at hh
    exact (lt_div_iff₀ (mul_pos (by exact_mod_cast hn) hlog2)).2 (by simpa [mul_assoc] using hh)
  · intro α hα
    let q : ℝ := (2:ℝ)^α
    have hq : Real.sqrt 2 < q := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hα
    filter_upwards [hn,h q hq] with n hn h₁
    obtain ⟨F,hCard,hCover⟩ := h₁
    have hF : IsDyadicCover K F := by
      intro x hx
      obtain ⟨l,hl,rfl⟩ := hSub hx
      obtain ⟨i,hi,hli⟩ := hCover l hl l.2.1
      exact mem_iUnion.2 ⟨⟨i,hi⟩,hli⟩
    have hc : (dyadBoxCount K n hK : ℝ) < q^n :=
      (show (dyadBoxCount K n hK : ℝ) ≤ F.card by exact_mod_cast dyadBoxCount_le hK hF).trans_lt hCard
    have hp : (0:ℝ) < dyadBoxCount K n hK := by exact_mod_cast dyadBoxCount_pos hK hNon n
    have hh := Real.strictMonoOn_log hp (hp.trans hc) hc
    rw [Real.log_pow,show Real.log q = α * Real.log 2 by exact Real.log_rpow (by norm_num) α] at hh
    exact (div_lt_iff₀ (mul_pos (by exact_mod_cast hn) hlog2)).2 (by convert hh using 1; ring)

lemma boundary_window_subset_unit (W : ℝ → ℝ) (a b : ℝ) :
    realLagBoundary W ∩ Ioo a b ⊆ timeUnit := by
  intro x hx
  obtain ⟨l,_,rfl⟩ := hx.1
  exact l.2

def global_components_equiv (W : ℝ → ℝ) (pos : Bool) (ε : ℝ) :
    LongComponents W pos ε ≃ PrintedLocalComponents W pos ε (-1) 2 where
  toFun C := ⟨C,fun x _ => ⟨by linarith [x.2.1],by linarith [x.2.2]⟩⟩
  invFun C := C.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

lemma boundary_big_window {W : ℝ → ℝ} (hEnd : 1 ∉ spans W) :
    (realLagBoundary W ∩ Ioo (-1:ℝ) 2).Nonempty := by
  have hleft : (⟨0,by constructor <;> norm_num⟩ : Lag) ∈ spanSet W :=
    ⟨0,by constructor <;> norm_num,by simp⟩
  have hright : (⟨1,by constructor <;> norm_num⟩ : Lag) ∉ spanSet W :=
    fun h => hEnd (span_subtype_iff.mp h)
  letI : PreconnectedSpace Lag := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hne : (frontier (spanSet W)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hh
    rcases frontier_eq_empty_iff.mp hh with he | he
    · simp [he] at hleft
    · apply hright
      rw [he]
      exact mem_univ _
  obtain ⟨x,hx⟩ := hne
  exact ⟨(x:ℝ),⟨⟨x,hx,rfl⟩,⟨by linarith [x.2.1],by linarith [x.2.2]⟩⟩⟩

noncomputable def rankedPhaseLength (W : ℝ → ℝ) (pos : Bool) (j : ℕ) : ℝ :=
  sSup ({ε : ℝ | 0 < ε ∧ j ≤ Nat.card (LongComponents W pos ε)} ∪ {0})

lemma ranked_cut_bdd (W : ℝ → ℝ) (pos : Bool) {j : ℕ} (hj : 0 < j) :
    BddAbove ({ε : ℝ | 0 < ε ∧ j ≤ Nat.card (LongComponents W pos ε)} ∪ {0}) := by
  refine ⟨1, ?_⟩
  intro ε hε
  rcases hε with hε|hε
  · by_contra! ht
    have hE : IsEmpty (LongComponents W pos ε) := by
      refine ⟨fun C => ?_⟩
      have hlen := C.2.2
      obtain ⟨hn,_,_⟩ := component_data C.2.1
      have hu : sSup (Subtype.val '' C.1 : Set ℝ) ≤ 1 :=
        csSup_le (hn.image _) (by rintro _ ⟨x,_,rfl⟩; exact x.2.2)
      have hl : 0 ≤ sInf (Subtype.val '' C.1 : Set ℝ) :=
        le_csInf (hn.image _) (by rintro _ ⟨x,_,rfl⟩; exact x.2.1)
      linarith
    have hbad := hε.2
    haveI := hE
    have hCard : Nat.card (LongComponents W pos ε) = 0 := by simp
    rw [hCard] at hbad
    omega
  · have he : ε = 0 := mem_singleton_iff.1 hε
    rw [he]
    norm_num

lemma phaseCard_mono (W : ℝ → ℝ) (pos : Bool) {s t : ℝ} (hst : s ≤ t)
    (h : Finite (LongComponents W pos s)) :
    Nat.card (LongComponents W pos t) ≤ Nat.card (LongComponents W pos s) := by
  letI := h
  let f : LongComponents W pos t → LongComponents W pos s :=
    fun C => ⟨C.1,C.2.1,hst.trans_lt C.2.2⟩
  have hf : Function.Injective f :=
    fun _ _ hxy => Subtype.ext (congrArg (fun a : LongComponents W pos s => a.1) hxy)
  letI := Finite.of_injective f hf
  exact Nat.card_le_card_of_injective f hf

lemma phaseFinite (W : ℝ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ pos : Bool, Finite (LongComponents W pos (invScale n)))
    {ε : ℝ} (hε : 0 < ε) (pos : Bool) : Finite (LongComponents W pos ε) := by
  have hh : Tendsto invScale atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [invScale,inv_pow,one_div] using hpow
  have he := hh.eventually (eventually_lt_nhds hε)
  obtain ⟨n,hn,hf⟩ := (he.and h).exists
  letI := hf pos
  let f : LongComponents W pos ε → LongComponents W pos (invScale n) :=
    fun C => ⟨C.1,C.2.1,hn.trans C.2.2⟩
  exact Finite.of_injective f fun _ _ hxy =>
    Subtype.ext (congrArg (fun a : LongComponents W pos (invScale n) => a.1) hxy)

open Asymptotics in
lemma rank_rpow_squeeze {W : ℝ → ℝ} {pos : Bool}
    (hF : ∀ ε > 0, Finite (LongComponents W pos ε))
    (h : Tendsto (fun ε : ℝ => Real.log (Nat.card (LongComponents W pos ε):ℝ)/Real.log (1/ε))
      (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)))
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2) :
    ∀ᶠ j : ℕ in atTop, (j:ℝ)^(-(2+δ)) ≤ rankedPhaseLength W pos j ∧
      rankedPhaseLength W pos j ≤ (j:ℝ)^(-(2-δ)) := by
  have hj : ∀ᶠ j : ℕ in atTop, (1:ℝ) < j :=
    eventually_atTop.2 ⟨2,fun n hn => by exact_mod_cast hn⟩
  have ht (r : ℝ) (hr : 0 < r) : Tendsto (fun j : ℕ => (j:ℝ)^(-r)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨(tendsto_rpow_neg_atTop hr).comp tendsto_natCast_atTop_atTop,?_⟩
    exact hj.mono (fun j hj => Real.rpow_pos_of_pos (by linarith) _)
  have hr₁ : 0 < 2+δ := by linarith
  have hr₂ : 0 < 2-δ := by linarith
  have hInv₁ : 1/(2+δ) < (1/2:ℝ) := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hInv₂ : (1/2:ℝ) < 1/(2-δ) := one_div_lt_one_div_of_lt hr₂ (by linarith)
  have h₁ := (ht (2+δ) hr₁).eventually ((tendsto_order.1 h).1 _ hInv₁)
  have h₂ := (ht (2-δ) hr₂).eventually ((tendsto_order.1 h).2 _ hInv₂)
  filter_upwards [h₁,h₂,hj] with j hl hu hj
  have hj0 : (0:ℝ) < j := by linarith
  have hjN : 0 < j := by exact_mod_cast hj0
  let lo := (j:ℝ)^(-(2+δ))
  let hi := (j:ℝ)^(-(2-δ))
  have he (r : ℝ) : Real.log (1 / ((j:ℝ)^(-r))) = r * Real.log j := by
    rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos hj0 _).ne',
      Real.log_one,zero_sub,Real.log_rpow hj0]
    ring
  have hlog := Real.log_pos hj
  have hp₁ : 0 < Real.log (1/lo) := by rw [he]; exact mul_pos hr₁ hlog
  have hp₂ : 0 < Real.log (1/hi) := by rw [he]; exact mul_pos hr₂ hlog
  have hcl : j ≤ Nat.card (LongComponents W pos lo) := by
    change _ < Real.log (Nat.card (LongComponents W pos lo):ℝ)/Real.log (1/lo) at hl
    have hc : Real.log j < Real.log (Nat.card (LongComponents W pos lo):ℝ) := by
      have hh := (lt_div_iff₀ hp₁).1 hl
      rw [he] at hh
      rwa [one_div, ← mul_assoc, inv_mul_cancel₀ hr₁.ne', one_mul] at hh
    by_contra! hbad
    by_cases hz : Nat.card (LongComponents W pos lo) = 0
    · simp [hz] at hc
      linarith
    · exact hc.not_ge (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz)
        (by exact_mod_cast hbad.le))
  have hcu : Nat.card (LongComponents W pos hi) < j := by
    by_contra! hbad
    change Real.log (Nat.card (LongComponents W pos hi):ℝ)/Real.log (1/hi) < _ at hu
    have hh := (div_lt_iff₀ hp₂).1 hu
    rw [he,one_div,← mul_assoc,inv_mul_cancel₀ hr₂.ne',one_mul] at hh
    exact hh.not_ge (Real.log_le_log hj0 (by exact_mod_cast hbad))
  constructor
  · exact le_csSup (ranked_cut_bdd W pos hjN)
      (Or.inl ⟨Real.rpow_pos_of_pos hj0 _,hcl⟩)
  · unfold rankedPhaseLength
    refine csSup_le (s := {ε : ℝ | 0 < ε ∧ j ≤ Nat.card (LongComponents W pos ε)} ∪ {0})
      ⟨(0:ℝ),Or.inr (mem_singleton 0)⟩ ?_
    intro s hs
    rcases hs with hs|hs
    · by_contra! hbad
      have hp : 0 < hi := Real.rpow_pos_of_pos hj0 _
      exact (not_le_of_gt hcu) (hs.2.trans (phaseCard_mono W pos hbad.le (hF hi hp)))
    · have hs' : s = 0 := hs
      exact hs' ▸ (Real.rpow_pos_of_pos hj0 _).le

lemma closure_interior_component {S : Set Lag} (hS : IsClosed S) {x : Lag}
    (hx : x ∈ interior S) :
    closure (connectedComponentIn (interior S) x) = connectedComponentIn S x := by
  let C := connectedComponentIn (interior S) x
  let D := connectedComponentIn S x
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCS : C ⊆ S := (connectedComponentIn_subset _ _).trans interior_subset
  have hDS : D ⊆ S := connectedComponentIn_subset _ _
  have hxD : x ∈ D := mem_connectedComponentIn (interior_subset hx)
  have hCD : closure C ⊆ D :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxC) (closure_minimal hCS hS)
  have hD_ord : (Subtype.val '' D : Set ℝ).OrdConnected :=
    (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn).ordConnected
  have hmid (u v : Lag) (hu : u ∈ D) (hv : v ∈ D) :
      (Subtype.val : Lag → ℝ) ⁻¹' Ioo (u:ℝ) (v:ℝ) ⊆ interior S := by
    apply interior_maximal _ (isOpen_Ioo.preimage continuous_subtype_val)
    intro z hz
    obtain ⟨z',hz',he⟩ := hD_ord.out ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      ⟨(show (u:ℝ)<z from hz.1).le,(show (z:ℝ)<v from hz.2).le⟩
    exact hDS ((Subtype.ext he : z'=z) ▸ hz')
  apply hCD.antisymm
  intro y hy
  have hleft (v w : Lag) (hv : v∈D) (hw : w∈D) (hlt : (v:ℝ)<w)
      (hxeq : x=v ∨ x=w) :
      Ioo (v:ℝ) (w:ℝ) ⊆ Subtype.val '' C := by
    intro u hu
    let z : Lag := ⟨u,⟨v.2.1.trans hu.1.le,hu.2.le.trans w.2.2⟩⟩
    have hz : z ∈ (Subtype.val : Lag → ℝ) ⁻¹' Ioo (v:ℝ) (w:ℝ) := hu
    refine ⟨z,?_,rfl⟩
    rcases hxeq with rfl | rfl
    · let A : Set Lag := {t | (x:ℝ) ≤ t ∧ (t:ℝ) ≤ z}
      have hA : A ⊆ interior S := by
        intro t ht
        by_cases he : (t:ℝ) = x
        · exact (Subtype.ext he : t=x).symm ▸ hx
        · exact hmid x w hv hw ⟨lt_of_le_of_ne ht.1 (Ne.symm he),ht.2.trans_lt hu.2⟩
      exact (lag_segment_preconnected x z).subset_connectedComponentIn
        (show x∈A from ⟨le_rfl,hu.1.le⟩) hA (show z∈A from ⟨hu.1.le,le_rfl⟩)
    · let A : Set Lag := {t | (z:ℝ) ≤ t ∧ (t:ℝ) ≤ x}
      have hA : A ⊆ interior S := by
        intro t ht
        by_cases he : (t:ℝ) = x
        · exact (Subtype.ext he : t=x).symm ▸ hx
        · exact hmid v x hv hw ⟨hu.1.trans_le ht.1,lt_of_le_of_ne ht.2 he⟩
      exact (lag_segment_preconnected z x).subset_connectedComponentIn
        (show x∈A from ⟨hu.2.le,le_rfl⟩) hA (show z∈A from ⟨le_rfl,hu.2.le⟩)
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  rcases lt_trichotomy (x:ℝ) (y:ℝ) with h|h|h
  · have hs := closure_mono (hleft x y hxD hy h (Or.inl rfl))
    rw [closure_Ioo h.ne] at hs
    exact hs ⟨h.le,le_rfl⟩
  · exact subset_closure ⟨x,hxC, h⟩
  · have hs := closure_mono (hleft y x hy hxD h (Or.inr rfl))
    rw [closure_Ioo h.ne] at hs
    exact hs ⟨le_rfl,h.le⟩

lemma comp_closure_length {U C : Set Lag} (hC : LagComponent U C) :
    sSup (Subtype.val '' closure C) - sInf (Subtype.val '' closure C) =
      sSup (Subtype.val '' C) - sInf (Subtype.val '' C) := by
  obtain ⟨l,hl,hlC⟩ := comp_left_closed hC
  obtain ⟨r,hr,hrC⟩ := comp_right_closed hC
  have hne := (component_data hC).1
  have hB : BddAbove (Subtype.val '' C : Set ℝ) := ⟨1,by rintro _ ⟨z,_,rfl⟩; exact z.2.2⟩
  have hL : BddBelow (Subtype.val '' C : Set ℝ) := ⟨0,by rintro _ ⟨z,_,rfl⟩; exact z.2.1⟩
  have hsub : closure C ⊆ (Subtype.val : Lag → ℝ) ⁻¹' Icc (l:ℝ) (r:ℝ) := by
    apply closure_minimal _ (isClosed_Icc.preimage continuous_subtype_val)
    intro z hz
    have hz' : (z:ℝ) ∈ Subtype.val '' C := ⟨z,hz,rfl⟩
    exact ⟨hl ▸ csInf_le hL hz',hr ▸ le_csSup hB hz'⟩
  have hs : sSup (Subtype.val '' closure C) = (r:ℝ) := by
    apply le_antisymm
    · exact csSup_le (hne.closure.image _) (by rintro _ ⟨z,hz,rfl⟩; exact (hsub hz).2)
    · exact le_csSup ⟨r,by rintro _ ⟨z,hz,rfl⟩; exact (hsub hz).2⟩ ⟨r,hrC,rfl⟩
  have hi : sInf (Subtype.val '' closure C) = (l:ℝ) := by
    apply le_antisymm
    · exact csInf_le ⟨l,by rintro _ ⟨z,hz,rfl⟩; exact (hsub hz).1⟩ ⟨l,hlC,rfl⟩
    · exact le_csInf (hne.closure.image _) (by rintro _ ⟨z,hz,rfl⟩; exact (hsub hz).1)
  rw [hs,hi,hl,hr]

lemma closure_comp_inter {U C : Set Lag} (hC : LagComponent U C) :
    closure C ∩ U ⊆ C := by
  obtain ⟨x,hx,rfl⟩ := hC
  intro y hy
  rw [connectedComponentIn_eq_image hx] at hy ⊢
  let y' : U := ⟨y,hy.2⟩
  have hh : y' ∈ closure (connectedComponent (⟨x,hx⟩ : U)) := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact hy.1
  rw [isClosed_connectedComponent.closure_eq] at hh
  exact ⟨y',hh,rfl⟩

lemma closed_component_has_interior {S D : Set Lag} (hS : IsClosed S)
    (hD : LagComponent S D)
    (hlen : sInf (Subtype.val '' D : Set ℝ) < sSup (Subtype.val '' D : Set ℝ)) :
    (D ∩ interior S).Nonempty := by
  obtain ⟨l,hl,hlD⟩ := comp_left_closed hD
  obtain ⟨r,hr,hrD⟩ := comp_right_closed hD
  have hclose : closure D ⊆ D := by
    obtain ⟨x,hx,rfl⟩ := hD
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) (closure_minimal (connectedComponentIn_subset _ _) hS)
  have hlt : (l:ℝ)<r := by rwa [hl,hr]
  have hOrd : (Subtype.val '' D : Set ℝ).OrdConnected :=
    ((component_data hD).2.2.image _ continuous_subtype_val.continuousOn).ordConnected
  have hM : (Subtype.val : Lag → ℝ) ⁻¹' Ioo (l:ℝ) (r:ℝ) ⊆ D := by
    intro y hy
    have hy' : (y:ℝ) ∈ Ioo (l:ℝ) (r:ℝ) := hy
    obtain ⟨z,hz,he⟩ := hOrd.out ⟨l,hclose hlD,rfl⟩ ⟨r,hclose hrD,rfl⟩ ⟨hy'.1.le,hy'.2.le⟩
    exact (Subtype.ext he : z=y) ▸ hz
  have hInt : (Subtype.val : Lag → ℝ) ⁻¹' Ioo (l:ℝ) (r:ℝ) ⊆ interior S :=
    interior_maximal (hM.trans (component_data hD).2.1) (isOpen_Ioo.preimage continuous_subtype_val)
  obtain ⟨t,htl,htr⟩ := exists_between hlt
  let x : Lag := ⟨t,⟨l.2.1.trans htl.le,htr.le.trans r.2.2⟩⟩
  exact ⟨x,hM ⟨htl,htr⟩,hInt ⟨htl,htr⟩⟩

def ClosedSpanLongComponents (W : ℝ → ℝ) (ε : ℝ) :=
  {C : Set Lag // LagComponent (spanSet W) C ∧
    ε < sSup (Subtype.val '' C) - sInf (Subtype.val '' C)}

lemma phase_closed_count_eq {W : ℝ → ℝ} (hW : ContinuousOn W timeUnit)
    {ε : ℝ} (hε : 0 < ε) :
    Nat.card (ClosedSpanLongComponents W ε) = Nat.card (LongComponents W true ε) := by
  let S := spanSet W
  have hS : IsClosed S := span_closed hW
  let f : LongComponents W true ε → ClosedSpanLongComponents W ε := fun C =>
    ⟨closure C.1,by
      have hC : LagComponent (interior S) C.1 := C.2.1
      obtain ⟨x,hx,hxC⟩ := hC
      rw [hxC,closure_interior_component hS hx]
      exact ⟨x,interior_subset hx,rfl⟩,
      by rw [comp_closure_length C.2.1]; exact C.2.2⟩
  have hf : Function.Injective f := by
    intro C D he
    have he' : closure C.1 = closure D.1 := congrArg Subtype.val he
    apply Subtype.ext
    apply Set.Subset.antisymm
    · intro x hx
      have hxU : x ∈ interior S := (component_data C.2.1).2.1 hx
      exact closure_comp_inter D.2.1 ⟨he' ▸ subset_closure hx,hxU⟩
    · intro x hx
      have hxU : x ∈ interior S := (component_data D.2.1).2.1 hx
      exact closure_comp_inter C.2.1 ⟨he'.symm ▸ subset_closure hx,hxU⟩
  have hs : Function.Surjective f := by
    intro D
    have hd : sInf (Subtype.val '' D.1 : Set ℝ) < sSup (Subtype.val '' D.1 : Set ℝ) := by
      have hh := D.2.2
      linarith
    obtain ⟨x,hx,hxI⟩ := closed_component_has_interior hS D.2.1 hd
    obtain ⟨y,hy,hyD⟩ := D.2.1
    have he : closure (connectedComponentIn (interior S) x) = D.1 := by
      rw [closure_interior_component hS hxI]
      have hxD : x ∈ connectedComponentIn S y := hyD ▸ hx
      exact (connectedComponentIn_eq hxD).symm.trans hyD.symm
    let C := connectedComponentIn (interior S) x
    have hC : LagComponent (phaseSet W true) C := ⟨x,hxI,rfl⟩
    have hl : ε < sSup (Subtype.val '' C : Set ℝ) - sInf (Subtype.val '' C : Set ℝ) := by
      rw [← comp_closure_length hC]
      exact he ▸ D.2.2
    exact ⟨⟨C,hC,hl⟩,Subtype.ext he⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf,hs⟩)).symm

noncomputable def rankedClosedSpanLength (W : ℝ → ℝ) (j : ℕ) : ℝ :=
  sSup ({ε : ℝ | 0 < ε ∧ j ≤ Nat.card (ClosedSpanLongComponents W ε)} ∪ {0})

lemma rankedClosedSpanLength_eq {W : ℝ → ℝ} (hW : ContinuousOn W timeUnit) (j : ℕ) :
    rankedClosedSpanLength W j = rankedPhaseLength W true j := by
  unfold rankedClosedSpanLength rankedPhaseLength
  congr 2
  ext ε
  constructor <;> rintro ⟨hp,hc⟩
  · exact ⟨hp,phase_closed_count_eq hW hp ▸ hc⟩
  · exact ⟨hp,(phase_closed_count_eq hW hp).symm ▸ hc⟩

lemma boundary_cantor_structure {W : ℝ → ℝ}
    (hU : dimH (realLagBoundary W) ≤ (1/2 : ℝ≥0∞))
    (hL : ∀ a b : ℝ, (realLagBoundary W ∩ Ioo a b).Nonempty →
      (1/2 : ℝ≥0∞) ≤ dimH (realLagBoundary W ∩ Ioo a b)) :
    IsCompact (realLagBoundary W) ∧ Perfect (realLagBoundary W) ∧
      interior (realLagBoundary W) = ∅ := by
  letI : CompactSpace Lag := isCompact_iff_compactSpace.mp isCompact_Icc
  have hC : IsCompact (realLagBoundary W) :=
    isClosed_frontier.isCompact.image continuous_subtype_val
  refine ⟨hC,⟨hC.isClosed,?_⟩,?_⟩
  · apply preperfect_iff_nhds.2
    intro x hx U hU
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hU
    have hrewrite : Metric.ball x r = Ioo (x-r) (x+r) := Real.ball_eq_Ioo x r
    rw [hrewrite] at hSub
    have hxI : x ∈ Ioo (x-r) (x+r) := ⟨by linarith,by linarith⟩
    have hDim := hL (x-r) (x+r) ⟨x,hx,hxI⟩
    by_contra! hbad
    have hh : realLagBoundary W ∩ Ioo (x-r) (x+r) ⊆ {x} :=
      fun y hy => hbad y ⟨hSub hy.2,hy.1⟩
    have h0 := (dimH_mono hh)
    rw [dimH_singleton] at h0
    exact (not_le_of_gt (by norm_num : (0:ℝ≥0∞)<1/2)) (hDim.trans h0)
  · by_contra hne
    have hdim := Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.2 hne)
    rw [Module.finrank_self] at hdim
    rw [hdim] at hU
    norm_num at hU

lemma ae_initial_span {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (W : Ω → ℝ → ℝ)
    (hw : ∀ x, ContinuousOn (W x) timeUnit)
    (hm : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, MeasurableSet (blockEvent W sgn n i))
    (hi : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n,
      iIndepSet (fun i : Fin n => blockEvent W sgn n i) ν)
    (hp : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, i<n →
      ν (blockEvent W sgn n i) = (1:ℝ≥0∞)/4) :
    ∀ᵐ x ∂ν, ∃ r>0, Icc (0:ℝ) r ⊆ spans (W x) := by
  have h1 : (1:ℝ)∈({1,-1}:Set ℝ) := by simp
  have h2 : (-1:ℝ)∈({1,-1}:Set ℝ) := by simp
  filter_upwards [eventually_sign_block ν W 1 (hm _ h1) (hi _ h1) (hp _ h1),
    eventually_sign_block ν W (-1) (hm _ h2) (hi _ h2) (hp _ h2)] with x hx hy
  obtain ⟨n,hn1,hn2⟩ := (hx.and hy).exists
  obtain ⟨i,hin,hiS⟩ := hn1
  obtain ⟨j,hjn,hjS⟩ := hn2
  obtain ⟨hi0,hi1⟩ := block_geometry hin
  obtain ⟨hj0,hj1⟩ := block_geometry hjn
  refine ⟨halfBlock n,by unfold halfBlock; positivity,?_⟩
  intro t ht
  have ht1 : (halfBlock n:ℝ) ≤ 1 := by
    unfold halfBlock
    rw [inv_le_one₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact span_subtype_iff.1 (opposite_blocks_small_lags (hw _) hi0 hj0 hi1 hj1 hiS hjS
    ⟨t,⟨ht.1,ht.2.trans ht1⟩⟩ ht.2)

lemma ae_full_lag_missing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → ℝ → ℝ) (hPin : ∀ x, B x 1 = B x 0) :
    ∀ᵐ x ∂μ.prod (gaussianReal 0 1), 1 ∉ spans (addBridge B x) := by
  letI := noAtoms_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0)) one_ne_zero
  have hv : ∀ᵐ x ∂μ.prod (gaussianReal 0 1), x.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun x : Ω × ℝ => x.2 ≠ 0) ?_).2
    · exact ae_of_all _ (fun _ => ae_iff.2 (by simpa only [not_not,setOf_eq_eq_singleton] using
        (measure_singleton (μ := gaussianReal 0 1) (0:ℝ))))
    · exact (measurableSet_singleton (0:ℝ)).compl.preimage measurable_snd
  filter_upwards [hv] with x hx
  intro he
  have hspan : (⟨1,by constructor <;> norm_num⟩ : Lag) ∈ spanSet (addBridge B x) :=
    span_subtype_iff.2 he
  obtain ⟨s,hs,hm⟩ := hspan
  have h0 : s = 0 := by
    have hs' : s ∈ Icc (0:ℝ) (1-1) := hs
    linarith [hs'.1,hs'.2]
  change addBridge B x (s+1) - addBridge B x s = 0 at hm
  apply hx
  simpa [h0,addBridge,hPin x.1] using hm

/-- The original two local exponents and Hausdorff/box dimension on the common path. -/
theorem partII_actual_all_windows_and_ranks {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ)
    (hB : ∀ x, Continuous (B x)) (hPin : ∀ x, B x 1 = B x 0)
    (hU : ∀ h : Lag, Measurable (fun x => upperInc (B x) h))
    (hL : ∀ h : Lag, Measurable (fun x => lowerInc (B x) h))
    (hmod : ∀ s : ℝ, 1/Real.sqrt 2<s → ∀ᵐ x ∂μ.prod (gaussianReal 0 1),
      ∀ᶠ n in atTop, modulusAt (addBridge B x) (invScale n) (s^n))
    (hm : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, MeasurableSet (blockEvent (addBridge B) sgn n i))
    (hi : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n,
      iIndepSet (fun i : Fin n => blockEvent (addBridge B) sgn n i) (μ.prod (gaussianReal 0 1)))
    (hp : ∀ sgn ∈ ({1,-1}:Set ℝ), ∀ n i, i<n →
      (μ.prod (gaussianReal 0 1)) (blockEvent (addBridge B) sgn n i) = (1:ℝ≥0∞)/4)
    (hs : let ν := μ.prod (gaussianReal 0 1)
     let W := addBridge B
     (∀ (p q H : ℚ), 0≤(p:ℝ) → (q:ℝ)≤1 → (H:ℝ)<((q:ℝ)-(p:ℝ))/2 →
       ∀ᵐ ω ∂ν, SuppliesFixedCopies (forward (W ω) p q) (W ω q-W ω p) H) ∧
     (∀ (p q H : ℚ), 0<(p:ℝ) → (p:ℝ)<(q:ℝ) → (q:ℝ)<1 →
       (H:ℝ)<(p:ℝ) → (H:ℝ)<1-(q:ℝ) →
       ∀ᵐ ω ∂ν, SuppliesFixedCopies (backward (W ω) p q) (W ω q-W ω p) H) ∧
     (∀ᵐ ω ∂ν, ReverseEndpointOsc (W ω)) ∧
     (∀ I : TieBoxes, I.valid → Nonempty (RampLaw (Ξ:=Ξ) ν W I))) :
    ∀ᵐ ω ∂μ.prod (gaussianReal 0 1),
      (realLagBoundary (addBridge B ω)).Nonempty ∧
      IsCompact (realLagBoundary (addBridge B ω)) ∧ Perfect (realLagBoundary (addBridge B ω)) ∧
      interior (realLagBoundary (addBridge B ω)) = ∅ ∧
      (∀ δ : ℝ, 0 < δ → δ < 2 → ∀ᶠ j : ℕ in atTop, ∀ pos : Bool,
        (j:ℝ)^(-(2+δ)) ≤ rankedPhaseLength (addBridge B ω) pos j ∧
        rankedPhaseLength (addBridge B ω) pos j ≤ (j:ℝ)^(-(2-δ))) ∧
      (∀ j : ℕ, rankedClosedSpanLength (addBridge B ω) j = rankedPhaseLength (addBridge B ω) true j) ∧
      ∀ a b : ℝ,
      (realLagBoundary (addBridge B ω) ∩ Ioo a b).Nonempty →
      dimH (realLagBoundary (addBridge B ω) ∩ Ioo a b) = (1/2:ℝ≥0∞) ∧
      Tendsto (fun n : ℕ => Real.log (dyadBoxCount (realLagBoundary (addBridge B ω) ∩ Ioo a b) n
        (boundary_window_subset_unit (addBridge B ω) a b) : ℝ)/((n:ℝ)*Real.log 2))
        atTop (𝓝 (1/2:ℝ)) ∧
      ∀ pos : Bool, Tendsto
        (fun ε : ℝ => Real.log (Nat.card (PrintedLocalComponents (addBridge B ω) pos ε a b):ℝ) /
          Real.log (1/ε)) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
  rcases hs with ⟨hF,hR,hO,hRamp⟩
  have hw : ∀ᵐ x ∂μ.prod (gaussianReal 0 1), Continuous (addBridge B x) :=
    ae_of_all _ (fun x => (hB _).add (continuous_const.mul continuous_id))
  have hInit := ae_initial_span (μ.prod (gaussianReal 0 1)) (addBridge B)
    (fun x => ((hB x.1).add (continuous_const.mul continuous_id)).continuousOn) hm hi hp
  have hEnd := ae_full_lag_missing μ B hPin
  have hl := ae_partII_section5_all_windows _ (addBridge B) hw hF hR hO hRamp hInit hEnd
  have hu := partII_global_dyadic_upper μ B (fun x => (hB x).continuousOn) hU hL hmod hm hi hp
  filter_upwards [hl,hu,hEnd] with ω hl hu he
  have hb := boundary_big_window he
  have hCounts (a b : ℝ) (hN : (realLagBoundary (addBridge B ω) ∩ Ioo a b).Nonempty)
      (pos : Bool) : Tendsto
        (fun ε : ℝ => Real.log (Nat.card (PrintedLocalComponents (addBridge B ω) pos ε a b):ℝ) /
          Real.log (1/ε)) (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := by
    have hlow := (hl a b hN).2
    have hhi : ∀ η : ℝ, 1/2 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a b : ℝ, ∀ pos : Bool,
        Real.log (Nat.card (PrintedLocalComponents (addBridge B ω) pos ε a b):ℝ)/Real.log (1/ε) ≤ η :=
      fun η hη => printed_upper_log_from_dyadic (fun q hq => (hu q hq).mono
        (fun _ ⟨_,_,_,h⟩ => h)) hη
    apply tendsto_order.2
    constructor
    · intro η hη
      filter_upwards [hlow ((η+1/2)/2) (by linarith)] with ε he
      exact (show η < (η+1/2)/2 by linarith).trans_le (he pos)
    · intro η hη
      filter_upwards [hhi ((η+1/2)/2) (by linarith)] with ε he
      exact (he a b pos).trans_lt (by linarith)
  
  
  
  have hFin : ∀ ε > 0, ∀ pos, Finite (LongComponents (addBridge B ω) pos ε) :=
    fun ε hε pos => phaseFinite _ ((hu 2 ((Real.sqrt_lt' (by norm_num : (0:ℝ)<2)).2 (by norm_num))).mono
      (fun _ ⟨_,_,_, h⟩ pos => (h pos).1)) hε pos
  have hRanks (pos : Bool) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ < 2) :=
    rank_rpow_squeeze (fun ε hε => hFin ε hε pos) (by
      convert hCounts (-1) 2 hb pos using 1
      ext ε
      rw [Nat.card_congr (global_components_equiv _ _ _)]) hδ hδ2
  have hdyad : ∀ q : ℝ, Real.sqrt 2 < q → ∀ᶠ n : ℕ in atTop,
      ∃ F : Finset (CellIdx n), (F.card:ℝ) < q^n ∧ CoversLags (addBridge B ω) 0 F :=
    fun q hq => (hu q hq).mono (fun _ ⟨F,hF,hCov,_⟩ => ⟨F,hF,hCov⟩)
  obtain ⟨hc,hp,hi⟩ := boundary_cantor_structure (dimH_upper_from_global hdyad)
    (fun a b hn => (hl a b hn).1)
  refine ⟨hb.mono inter_subset_left, hc,hp,hi, ?_, rankedClosedSpanLength_eq
    ((hB ω.1).add (continuous_const.mul continuous_id)).continuousOn, ?_⟩
  · intro δ hδ hδ2
    filter_upwards [hRanks true δ hδ hδ2,hRanks false δ hδ hδ2] with j ht hf
    intro pos
    cases pos <;> assumption
  · intro a b hN
    have hlower := (hl a b hN).1
    have hspos : realLagBoundary (addBridge B ω) ∩ Ioo a b ⊆ realLagBoundary (addBridge B ω) :=
      inter_subset_left
    refine ⟨le_antisymm ((dimH_mono hspos).trans (dimH_upper_from_global hdyad)) hlower,
      boxCount_tendsto hspos _ hN hlower hdyad, hCounts a b hN⟩
end BrownianSpanGlobal

#print axioms BrownianSpanGlobal.partII_actual_all_windows_and_ranks
#print axioms BrownianSpanGlobal.phase_closed_count_eq
#print axioms BrownianSpanGlobal.boxCount_tendsto
