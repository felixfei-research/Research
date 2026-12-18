import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open scoped Topology
namespace ThermalReplacer
noncomputable section

def thermalWeight (r : ℝ) (n : ℕ) : ℝ := (1-r)*r^n

def schatten {ι : Type*} (p : ℝ) (w : ι → ℝ) : ℝ := (∑' n, |w n|^p) ^ (1/p)

def replacer (s : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ := (∑' j, w j) * thermalWeight s n

lemma thermal_trace {r : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    HasSum (thermalWeight r) 1 := by
  have hc : 1-r ≠ 0 := by linarith
  simpa [thermalWeight, hc] using (hasSum_geometric_of_lt_one hr h).mul_left (1-r)

lemma thermal_power {r p : ℝ} (hr : 0 ≤ r) (h : r < 1) (hp : 0 < p) :
    HasSum (fun n => |thermalWeight r n|^p) ((1-r)^p*(1-r^p)⁻¹) := by
  have hb : 0 ≤ r^p := Real.rpow_nonneg hr _
  have hc : r^p < 1 := by simpa using Real.rpow_lt_rpow hr h hp
  have hw (n : ℕ) : |thermalWeight r n|^p = (1-r)^p * (r^p)^n := by
    have hx : 0 ≤ 1-r := by linarith
    rw [thermalWeight, abs_of_nonneg (mul_nonneg hx (pow_nonneg hr _)),
        Real.mul_rpow hx (pow_nonneg hr _), ← Real.rpow_natCast_mul hr, mul_comm (n:ℝ) p, Real.rpow_mul hr, Real.rpow_natCast]
  simpa only [hw] using (hasSum_geometric_of_lt_one hb hc).mul_left ((1-r)^p)

lemma schatten_pos {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (h : r < 1) :
    0 < schatten p (thermalWeight r) := by
  have hc : r^p < 1 := by simpa using Real.rpow_lt_rpow hr h hp
  have ha : 0 < 1-r := by linarith
  have hb : 0 < 1-r^p := by linarith
  rw [schatten, (thermal_power hr h hp).tsum_eq]
  exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos ha _) (inv_pos.mpr hb)) _

lemma schatten_le {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (h : r < 1) :
    schatten p (thermalWeight r) ≤ (1-r)^((p-1)/p) := by
  have hp0 : 0 < p := by linarith
  have hx : 0 < 1-r := by linarith
  have hb : r^p ≤ r := by
    rcases hr.eq_or_lt with hr | hr
    · subst r; simp [Real.zero_rpow hp0.ne']
    nth_rw 2 [← Real.rpow_one r]
    exact Real.rpow_le_rpow_of_exponent_ge hr h.le hp.le
  have hy : 0 < 1-r^p := by linarith
  rw [schatten, (thermal_power hr h hp0).tsum_eq, div_eq_mul_inv (p-1) p,
      ← one_div p, Real.rpow_mul hx.le]
  apply Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hx.le _) (inv_nonneg.mpr hy.le)) _ (by positivity)
  rw [Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hx (by linarith)) (Real.rpow_nonneg hx.le _)

theorem zero_gain_unbounded_from_thermal (p q s : ℝ)
    (hp : 1 < p) (hq : 0 < q) (hs : 0 ≤ s) (hs' : s < 1) :
    ∀ M : ℝ, ∃ r ∈ Set.Ico (0:ℝ) 1,
      HasSum (thermalWeight r) 1 ∧
      0 < schatten p (thermalWeight r) ∧
      M < schatten q (replacer s (thermalWeight r)) / schatten p (thermalWeight r) := by
  intro M
  let B := schatten q (thermalWeight s)
  have hB : 0 < B := schatten_pos hq hs hs'
  have hM : 0 < max 1 M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let a := (p-1)/p
  have ha : 0 < a := div_pos (sub_pos.mpr hp) (by linarith)
  have hc : ContinuousAt (fun x : ℝ => x^a) 0 := Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
  have hpre : {x : ℝ | x^a < B/(max 1 M)} ∈ 𝓝 0 :=
    hc (gt_mem_nhds (by simpa [Real.zero_rpow ha.ne'] using div_pos hB hM))
  obtain ⟨ε,hε,hεb⟩ := Metric.mem_nhds_iff.mp hpre
  let x := min (1/2:ℝ) (ε/2)
  have hx0 : 0 < x := lt_min (by norm_num) (by linarith)
  have hx1 : x ≤ 1/2 := min_le_left _ _
  have hxe : x < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hxb : x^a < B/(max 1 M) := hεb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx0])
  let r := 1-x
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have htrace := thermal_trace hr0 hr1
  have hin := schatten_pos (show 0 < p by linarith) hr0 hr1
  have hbound := schatten_le hp hr0 hr1
  have hEq : 1-r = x := by dsimp [r]; ring
  have hsmall : schatten p (thermalWeight r) < B/(max 1 M) :=
    hbound.trans_lt (by rwa [hEq])
  refine ⟨r,⟨hr0,hr1⟩,htrace,hin,?_⟩
  have hrepl : replacer s (thermalWeight r) = thermalWeight s := by
    ext n
    rw [replacer, htrace.tsum_eq,one_mul]
  rw [hrepl]
  change M < B / schatten p (thermalWeight r)
  exact (le_max_right _ _).trans_lt ((lt_div_iff₀ hin).2
    (by simpa [mul_comm] using (lt_div_iff₀ hM).1 hsmall))


def tensor {ι κ : Type*} (f : ι → ℝ) (g : κ → ℝ) (b : ι × κ) : ℝ := f b.1 * g b.2

lemma tensor_hasSum {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {A B : ℝ}
    (hf : HasSum f A) (hg : HasSum g B) (hf' : 0 ≤ f) (hg' : 0 ≤ g) :
    HasSum (tensor f g) (A*B) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hf' hg')

lemma tensor_power_hasSum {ι κ : Type*} (p : ℝ) {f : ι → ℝ} {g : κ → ℝ} {A B : ℝ}
    (hf : HasSum (fun i => |f i|^p) A) (hg : HasSum (fun j => |g j|^p) B) :
    HasSum (fun b => |tensor f g b|^p) (A*B) := by
  have hx := tensor_hasSum hf hg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  simpa only [tensor, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using hx

lemma schatten_tensor {ι κ : Type*} (p : ℝ) (f : ι → ℝ) (g : κ → ℝ)
    (hf : Summable (fun i => |f i|^p)) (hg : Summable (fun j => |g j|^p)) :
    schatten p (tensor f g) = schatten p f * schatten p g := by
  simp only [schatten, (tensor_power_hasSum p hf.hasSum hg.hasSum).tsum_eq]
  exact Real.mul_rpow (tsum_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))
    (tsum_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _))

def FockIndex : ℕ → Type
  | 0 => Unit
  | m+1 => ℕ × FockIndex m

def thermalProduct : (m : ℕ) → (Fin m → ℝ) → FockIndex m → ℝ
  | 0, _ => fun _ => 1
  | m+1, r => tensor (thermalWeight (r 0)) (thermalProduct m (fun i => r i.succ))

lemma thermalProduct_nonneg (m : ℕ) (r : Fin m → ℝ) (hr : ∀ i, r i ∈ Set.Ico 0 1) :
    0 ≤ thermalProduct m r := by
  induction m with
  | zero => intro i; simp [thermalProduct]
  | succ m IH =>
    intro i
    exact mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (hr 0).2.le) (pow_nonneg (hr 0).1 i.1))
      (IH (fun j => r j.succ) (fun j => hr j.succ) i.2)

lemma thermalProduct_trace (m : ℕ) (r : Fin m → ℝ) (hr : ∀ i, r i ∈ Set.Ico 0 1) :
    HasSum (thermalProduct m r) 1 := by
  induction m with
  | zero => change HasSum (fun _ : Unit => (1:ℝ)) 1; simp
  | succ m IH =>
    have h := tensor_hasSum (thermal_trace (hr 0).1 (hr 0).2)
      (IH (fun j => r j.succ) (fun j => hr j.succ))
      (fun n => mul_nonneg (sub_nonneg.mpr (hr 0).2.le) (pow_nonneg (hr 0).1 n))
      (thermalProduct_nonneg m _ (fun j => hr j.succ))
    simpa only [thermalProduct, mul_one] using h

lemma thermalProduct_summable (m : ℕ) (r : Fin m → ℝ) (hr : ∀ i, r i ∈ Set.Ico 0 1)
    {q : ℝ} (hq : 0 < q) :
    Summable (fun b => |thermalProduct m r b|^q) := by
  induction m with
  | zero => change Summable (fun _ : Unit => |(1:ℝ)|^q); exact (hasSum_fintype _).summable
  | succ m IH =>
    exact (tensor_power_hasSum q (thermal_power (hr 0).1 (hr 0).2 hq)
      (IH (fun j => r j.succ) (fun j => hr j.succ)).hasSum).summable

lemma thermalProduct_norm_pos (m : ℕ) (r : Fin m → ℝ) (hr : ∀ i, r i ∈ Set.Ico 0 1)
    {q : ℝ} (hq : 0 < q) : 0 < schatten q (thermalProduct m r) := by
  induction m with
  | zero => change 0 < schatten q (fun _ : Unit => 1); norm_num [schatten]
  | succ m IH =>
    change 0 < schatten q (tensor (thermalWeight (r 0)) (thermalProduct m (fun j => r j.succ)))
    rw [schatten_tensor _ _ _ (thermal_power (hr 0).1 (hr 0).2 hq).summable
      (thermalProduct_summable m _ (fun j => hr j.succ) hq)]
    exact mul_pos (schatten_pos hq (hr 0).1 (hr 0).2) (IH _ (fun j => hr j.succ))

def allReplaced {m : ℕ} (s : Fin m → ℝ) (w : FockIndex m → ℝ) (b : FockIndex m) :=
  (∑' j, w j) * thermalProduct m s b

theorem all_replacers_unbounded (m : ℕ) (p q : ℝ) (s : Fin (m+1) → ℝ)
    (hp : 1 < p) (hq : 0 < q) (hs : ∀ j, s j ∈ Set.Ico 0 1) :
    ∀ M : ℝ, ∃ r : Fin (m+1) → ℝ, (∀ j, r j ∈ Set.Ico 0 1) ∧
      HasSum (thermalProduct (m+1) r) 1 ∧
      0 < schatten p (thermalProduct (m+1) r) ∧
      M < schatten q (allReplaced s (thermalProduct (m+1) r)) /
        schatten p (thermalProduct (m+1) r) := by
  intro M
  let B := schatten q (thermalProduct (m+1) s)
  have hB : 0 < B := thermalProduct_norm_pos _ s hs hq
  obtain ⟨r,hr,ht,hn,hu⟩ := zero_gain_unbounded_from_thermal p q 0 hp hq le_rfl zero_lt_one (M/B)
  have hEq : replacer 0 (thermalWeight r) = thermalWeight 0 := by
    funext n
    rw [replacer,ht.tsum_eq,one_mul]
  have hzero (k : ℕ) : schatten p (thermalProduct k (fun _ => 0)) = 1 := by
    have hp0 : 0 < p := by linarith
    have he : ∀ k : ℕ, schatten p (thermalWeight 0) = (1:ℝ) := by
      intro _
      rw [schatten,(thermal_power (r:=0) le_rfl zero_lt_one hp0).tsum_eq]
      simp [Real.zero_rpow hp0.ne']
    induction k with
    | zero => change schatten p (fun _ : Unit => 1) = 1; norm_num [schatten]
    | succ k IH =>
      change schatten p (tensor (thermalWeight 0) (thermalProduct k (fun _ => 0))) = 1
      rw [schatten_tensor _ _ _ (thermal_power (r:=0) le_rfl zero_lt_one hp0).summable
        (thermalProduct_summable k _ (fun _ => ⟨le_rfl,zero_lt_one⟩) hp0), IH, mul_one, he k]
  have hqzero : schatten q (thermalWeight 0) = 1 := by
    rw [schatten,(thermal_power (r:=0) le_rfl zero_lt_one hq).tsum_eq]
    simp [Real.zero_rpow hq.ne']
  rw [hEq,hqzero] at hu
  let rr : Fin (m+1) → ℝ := Fin.cons r (fun _ => 0)
  have hrr (j) : rr j ∈ Set.Ico (0:ℝ) 1 := by
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact hr
    · exact ⟨le_rfl,zero_lt_one⟩
  have htr := thermalProduct_trace _ rr hrr
  refine ⟨rr,hrr,htr,thermalProduct_norm_pos _ rr hrr (by linarith),?_⟩
  have hout : allReplaced s (thermalProduct (m+1) rr) = thermalProduct (m+1) s := by
    funext n
    rw [allReplaced,htr.tsum_eq,one_mul]
  rw [hout]
  change M < B / schatten p (tensor (thermalWeight r) (thermalProduct m (fun _ => 0)))
  have hp0 : 0 < p := by linarith
  rw [schatten_tensor _ _ _ (thermal_power hr.1 hr.2 hp0).summable
    (thermalProduct_summable m _ (fun _ => ⟨le_rfl,zero_lt_one⟩) hp0), hzero, mul_one]
  have haux : M * schatten p (thermalWeight r) / B < 1 := by
    calc M * schatten p (thermalWeight r) / B =
        M/B * schatten p (thermalWeight r) := by ring
      _ < 1 := (lt_div_iff₀ hn).1 hu
  apply (lt_div_iff₀ hn).2
  simpa using (div_lt_iff₀ hB).1 haux


/-- The number-basis ratio of the thermal state with mean occupation `n`. -/
def occupationRatio (n : ℝ) : ℝ := n/(1+n)

def meanOccupation (r : ℝ) : ℝ := r/(1-r)

lemma occupationRatio_mem {n : ℝ} (hn : 0 ≤ n) : occupationRatio n ∈ Set.Ico (0:ℝ) 1 := by
  have hh : 0 < 1+n := by positivity
  exact ⟨div_nonneg hn hh.le, (div_lt_iff₀ hh).2 (by linarith)⟩

/-- Part I §1: on thermal product inputs the channel acts mode by mode by
    `omega_n ↦ omega_(h*n+e)`. Only this thermal restriction is needed. -/
def thermalChannelOutput {k : ℕ} (h e r : Fin k → ℝ) : FockIndex k → ℝ :=
  thermalProduct k (fun j => occupationRatio (h j * meanOccupation (r j) + e j))

theorem product_with_zero_gain_unbounded (m : ℕ) (p q : ℝ) (h e : Fin (m+1) → ℝ)
    (hp : 1 < p) (hq : 1 ≤ q) (hzero : h 0 = 0) (he : ∀ j, 0 ≤ e j) :
    ∀ M : ℝ, ∃ r : Fin (m+1) → ℝ, (∀ j, r j ∈ Set.Ico 0 1) ∧
      HasSum (thermalProduct (m+1) r) 1 ∧
      thermalChannelOutput h e r = thermalProduct (m+1) (fun j => occupationRatio (e j)) ∧
      0 < schatten p (thermalProduct (m+1) r) ∧
      M < schatten q (thermalChannelOutput h e r) / schatten p (thermalProduct (m+1) r) := by
  intro M
  -- The all-replaced witness proof uses a single non-vacuum mode. Reproduce it
  -- explicitly below to retain its number-basis support in the output argument.
  let B := schatten q (thermalProduct (m+1) (fun j => occupationRatio (e j)))
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hB : 0 < B := thermalProduct_norm_pos _ _ (fun j => occupationRatio_mem (he j)) hq0
  obtain ⟨r,hr,ht,hn,hu⟩ := zero_gain_unbounded_from_thermal p q 0 hp hq0 le_rfl zero_lt_one (M/B)
  have hz (a : ℝ) (ha : 0 < a) : schatten a (thermalWeight 0) = 1 := by
    rw [schatten,(thermal_power (r:=0) le_rfl zero_lt_one ha).tsum_eq]
    simp [Real.zero_rpow ha.ne']
  have hvac (k : ℕ) : schatten p (thermalProduct k (fun _ => 0)) = 1 := by
    induction k with
    | zero => change schatten p (fun _ : Unit => 1) = 1; norm_num [schatten]
    | succ k IH =>
      change schatten p (tensor (thermalWeight 0) (thermalProduct k (fun _ => 0))) = 1
      rw [schatten_tensor _ _ _ (thermal_power (r:=0) le_rfl zero_lt_one hp0).summable
        (thermalProduct_summable k _ (fun _ => ⟨le_rfl,zero_lt_one⟩) hp0), IH, mul_one, hz _ hp0]
  let rr : Fin (m+1) → ℝ := Fin.cons r (fun _ => 0)
  have hrr (j) : rr j ∈ Set.Ico (0:ℝ) 1 :=
    Fin.cases hr (fun _ => ⟨le_rfl,zero_lt_one⟩) j
  have heq : thermalChannelOutput h e rr =
      thermalProduct (m+1) (fun j => occupationRatio (e j)) := by
    unfold thermalChannelOutput
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hzero]
    · simp [rr, meanOccupation]
  refine ⟨rr,hrr,thermalProduct_trace _ rr hrr,heq,
    thermalProduct_norm_pos _ rr hrr hp0,?_⟩
  rw [heq]
  change M < B / schatten p (tensor (thermalWeight r) (thermalProduct m (fun _ => 0)))
  rw [schatten_tensor _ _ _ (thermal_power hr.1 hr.2 hp0).summable
    (thermalProduct_summable m _ (fun _ => ⟨le_rfl,zero_lt_one⟩) hp0), hvac, mul_one]
  have hout : replacer 0 (thermalWeight r) = thermalWeight 0 := by
    funext j
    rw [replacer,ht.tsum_eq,one_mul]
  rw [hout,hz _ hq0] at hu
  have haux : M * schatten p (thermalWeight r) / B < 1 := by
    calc M * schatten p (thermalWeight r) / B =
        M/B * schatten p (thermalWeight r) := by ring
      _ < 1 := (lt_div_iff₀ hn).1 hu
  apply (lt_div_iff₀ hn).2
  simpa using (div_lt_iff₀ hB).1 haux

end
end ThermalReplacer
