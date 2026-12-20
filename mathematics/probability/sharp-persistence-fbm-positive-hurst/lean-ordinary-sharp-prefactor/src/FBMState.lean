import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
Section 5 checkpoint of the sharp positive-Hurst fBM persistence manuscript.
The compressed mild-flow coefficients are those of Sections 2–3. The Brownian
construction, fBM law, stationarity and continuity of its realization are not
proved in this file. No spectral statement, prefactor or remainder is claimed.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace PositiveHurstFBM

abbrev Rest := ℝ × (Bool → ℕ → ℝ)
abbrev State := ℝ × Rest

/-- The fast index n is the manuscript's n + 2. True is the H subsystem. -/
def fastRate (H : ℝ) (n : ℕ) : ℝ := (n : ℝ) + 2 - H
def slowRate (H : ℝ) (i : Bool) : ℝ := if i then H else 1 - H
def slowMass (H : ℝ) (i : Bool) : ℝ :=
  (if i then H / 2 else H * (1 - H)) / (H / 2 + H * (1 - H))

def binomTail (H : ℝ) (n : ℕ) : ℝ :=
  ((1 / 2 : ℝ) * (-1 : ℝ) ^ (n + 2)) *
    (∏ j ∈ Finset.range (n + 2), (2 * H - (j : ℝ))) / ((n + 2).factorial : ℝ)

def coupling (H : ℝ) (i : Bool) (n : ℕ) : ℝ :=
  Real.sqrt (slowMass H i * binomTail H n *
    (fastRate H n ^ 2 - slowRate H i ^ 2))

def kappa (H : ℝ) (i : Bool) (n : ℕ) : ℝ :=
  coupling H i n / (slowRate H i + fastRate H n)

def sigmaTerm (H : ℝ) (i : Bool) (n : ℕ) : ℝ :=
  coupling H i n ^ 2 * fastRate H n /
    (slowRate H i * (slowRate H i + fastRate H n) ^ 2)

def sigma (H : ℝ) (i : Bool) : ℝ := Real.sqrt (∑' n : ℕ, sigmaTerm H i n)

def delta (H : ℝ) : ℝ := 1 / sigma H true

def slowNormal (y : State) (i : Bool) : ℝ := if i then y.1 else y.2.1
def fastNormal (y : State) (i : Bool) : ℕ → ℝ := y.2.2 i

/-- The natural partial-sum limit on the set where it exists; the limsup gives
a measurable extension to all sample coordinates. It is not an ℓ² state. -/
def countablePair (c z : ℕ → ℝ) : ℝ :=
  Filter.limsup (fun m : ℕ ↦ ∑ n ∈ Finset.range m, c n * z n) atTop

theorem countablePair_eq_of_tendsto {c z : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.range m, c n * z n) atTop (𝓝 r)) :
    countablePair c z = r :=
  h.limsup_eq

@[fun_prop] theorem measurable_countablePair (c : ℕ → ℝ) :
    Measurable (countablePair c) := by
  unfold countablePair
  exact Measurable.limsup fun m ↦
    (Finset.range m).measurable_fun_sum fun n _ ↦ (measurable_pi_apply n).const_mul _

@[simp] theorem countablePair_zero (z : ℕ → ℝ) : countablePair (fun _ ↦ 0) z = 0 := by
  unfold countablePair
  simp [Filter.limsup_const]

def slowValue (H : ℝ) (y : State) (i : Bool) : ℝ :=
  sigma H i * slowNormal y i + countablePair (kappa H i) (fastNormal y i)

def observe (H : ℝ) (y : State) : ℝ := slowValue H y true + slowValue H y false

@[fun_prop] theorem measurable_fastNormal (i : Bool) : Measurable (fun y ↦ fastNormal y i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)

@[fun_prop] theorem measurable_slowValue (H : ℝ) (i : Bool) :
    Measurable (fun y ↦ slowValue H y i) := by
  cases i <;> unfold slowValue <;> simp only [slowNormal, Bool.false_eq_true, if_false, if_true]
  all_goals fun_prop

/-- In the whitened state only U_H is translated; all fast coordinates are retained. -/
def shift (d : ℝ) (y : State) : State := (y.1 - d, y.2)
def unshift (d : ℝ) (y : State) : State := (y.1 + d, y.2)

@[fun_prop] theorem measurable_shift (d : ℝ) : Measurable (shift d) := by
  unfold shift
  fun_prop

@[fun_prop] theorem measurable_unshift (d : ℝ) : Measurable (unshift d) := by
  unfold unshift
  fun_prop

@[simp] theorem unshift_shift (d : ℝ) (y : State) : unshift d (shift d y) = y := by
  rcases y with ⟨x, r⟩
  simp [unshift, shift]

@[simp] theorem shift_unshift (d : ℝ) (y : State) : shift d (unshift d y) = y := by
  rcases y with ⟨x, r⟩
  simp [unshift, shift]

theorem slowValue_shift_true (H : ℝ) (hσ : sigma H true ≠ 0) (y : State) :
    slowValue H (shift (delta H) y) true = slowValue H y true - 1 := by
  have hv : sigma H true * delta H = 1 := by
    simp [delta, hσ]
  simp only [slowValue, slowNormal, if_true, shift, fastNormal, mul_sub, hv]
  ring

@[simp] theorem slowValue_shift_false (H d : ℝ) (y : State) :
    slowValue H (shift d y) false = slowValue H y false := rfl

def initialCoeff (H : ℝ) (i : Bool) (u : ℝ) (n : ℕ) : ℝ :=
  coupling H i n *
    (Real.exp (-slowRate H i * u) - Real.exp (-fastRate H n * u)) /
    (fastRate H n - slowRate H i)

def slowFuture (H : ℝ) (y : State) (I : Bool → ℝ → ℝ) (i : Bool) (u : ℝ) : ℝ :=
  Real.exp (-slowRate H i * u) * slowValue H y i +
    countablePair (initialCoeff H i u) (fastNormal y i) + I i u

def future (H : ℝ) (y : State) (I : Bool → ℝ → ℝ) (u : ℝ) : ℝ :=
  slowFuture H y I true u + slowFuture H y I false u

theorem future_zero (H : ℝ) (y : State) (I : Bool → ℝ → ℝ) (hI : ∀ i, I i 0 = 0) :
    future H y I 0 = observe H y := by
  have hc : ∀ i, initialCoeff H i 0 = fun _ ↦ 0 := by
    intro i
    funext n
    simp [initialCoeff]
  simp [future, slowFuture, observe, hc, hI]

/-- The exact wall removal in the manuscript, at every real logarithmic time. -/
theorem future_shift (H : ℝ) (hσ : sigma H true ≠ 0) (y : State)
    (I : Bool → ℝ → ℝ) (u : ℝ) :
    future H (shift (delta H) y) I u = future H y I u - Real.exp (-H * u) := by
  simp only [future, slowFuture]
  rw [slowValue_shift_true H hσ, slowValue_shift_false]
  simp only [fastNormal, shift, slowRate, if_true, mul_sub, mul_one]
  ring

def fastFuture (H : ℝ) (y : State) (J : Bool → ℕ → ℝ → ℝ) (i : Bool) (n : ℕ)
    (u : ℝ) : ℝ :=
  Real.exp (-fastRate H n * u) * fastNormal y i n + J i n u

def futureNormal (H : ℝ) (y : State) (I : Bool → ℝ → ℝ) (J : Bool → ℕ → ℝ → ℝ)
    (i : Bool) (u : ℝ) : ℝ :=
  (slowFuture H y I i u - countablePair (kappa H i) (fun n ↦ fastFuture H y J i n u)) /
    sigma H i

def endpoint (H : ℝ) (y : State) (I : Bool → ℝ → ℝ) (J : Bool → ℕ → ℝ → ℝ)
    (u : ℝ) : State :=
  (futureNormal H y I J true u, futureNormal H y I J false u,
    fun i n ↦ fastFuture H y J i n u)

theorem observe_endpoint (H : ℝ) (hσ : ∀ i, sigma H i ≠ 0) (y : State)
    (I : Bool → ℝ → ℝ) (J : Bool → ℕ → ℝ → ℝ) (u : ℝ) :
    observe H (endpoint H y I J u) = future H y I u := by
  have hrow (i : Bool) : slowValue H (endpoint H y I J u) i = slowFuture H y I i u := by
    have algebra (z k : ℝ) : sigma H i * ((z - k) / sigma H i) + k = z := by
      rw [mul_comm (sigma H i), div_mul_cancel₀ _ (hσ i), sub_add_cancel]
    cases i <;> simpa [slowValue, endpoint, futureNormal, slowNormal, fastNormal] using
      algebra (slowFuture H y I _ u) (countablePair (kappa H _) (fun n ↦ fastFuture H y J _ n u))
  simp [observe, future, hrow]

/-- Exact countable wall check on the whole closed interval, endpoints included. -/
def wallCheck (a b c : ℝ) (f : ℝ → ℝ) : Prop :=
  f a ≤ c ∧ f b ≤ c ∧ ∀ q : ℚ, (q : ℝ) ∈ Icc a b → f q ≤ c

theorem wallCheck_iff_all {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (h : ContinuousOn f (Icc a b)) :
    wallCheck a b c f ↔ ∀ r ∈ Icc a b, f r ≤ c := by
  constructor
  · rintro ⟨ha, hb, hq⟩ r hr
    by_cases hra : r = a
    · simpa [hra] using ha
    by_cases hrb : r = b
    · simpa [hrb] using hb
    let U : Set ℝ := Ioo a b
    let R : Set ℝ := range ((↑) : ℚ → ℝ)
    have rU : r ∈ U := ⟨lt_of_le_of_ne hr.1 (Ne.symm hra), lt_of_le_of_ne hr.2 hrb⟩
    have rR : r ∈ closure R := (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)) r
    have rC : r ∈ closure (U ∩ R) := isOpen_Ioo.inter_closure ⟨rU, rR⟩
    have hsub : U ∩ R ⊆ Icc a b := fun _ hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩
    have hmaps : MapsTo f (U ∩ R) (Iic c) := by
      intro x hx
      obtain ⟨q, rfl⟩ := hx.2
      exact hq q (hsub hx)
    have hm := ((h r hr).mono hsub).mem_closure rC hmaps
    rwa [isClosed_Iic.closure_eq] at hm
  · intro hf
    exact ⟨hf a ⟨le_rfl, hab⟩, hf b ⟨hab, le_rfl⟩, fun q hq ↦ hf q hq⟩

theorem measurable_wallCheck {Ω : Type*} [MeasurableSpace Ω] (a b c : ℝ)
    (f : Ω → ℝ → ℝ) (hf : ∀ u, Measurable (fun ω ↦ f ω u)) :
    MeasurableSet {ω | wallCheck a b c (f ω)} := by
  classical
  have hq (q : ℚ) : MeasurableSet {ω | (q : ℝ) ∈ Icc a b → f ω q ≤ c} := by
    by_cases hmem : (q : ℝ) ∈ Icc a b
    · simpa [hmem] using measurableSet_le (hf q) (measurable_const (a := c))
    · simp [hmem]
  let L := {ω | f ω a ≤ c} ∩ {ω | f ω b ≤ c}
  have hL : MeasurableSet L :=
    (measurableSet_le (hf a) measurable_const).inter (measurableSet_le (hf b) measurable_const)
  have heq : {ω | wallCheck a b c (f ω)} =
      L ∩ ⋂ q : ℚ, {ω | (q : ℝ) ∈ Icc a b → f ω q ≤ c} := by
    ext ω
    simp [L, wallCheck, and_assoc]
  rw [heq]
  exact hL.inter (MeasurableSet.iInter hq)

/-- Original-time process, using the supplied original past verbatim up to t=1. -/
def original (H : ℝ) (past : ℝ → ℝ) (y : State) (I : Bool → ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 1 then past r
  else Real.exp (H * Real.log r) * future H y I (Real.log r)

theorem original_ge_one (H : ℝ) (past : ℝ → ℝ) (y : State) (I : Bool → ℝ → ℝ)
    (hp : past 1 = observe H y) (hI : ∀ i, I i 0 = 0) {r : ℝ} (hr : 1 ≤ r) :
    original H past y I r = Real.exp (H * Real.log r) * future H y I (Real.log r) := by
  rcases hr.eq_or_lt with heq | hlt
  · subst r
    simpa [original, future_zero H y I hI] using hp
  · simp [original, not_le_of_gt hlt]

theorem late_wall (H : ℝ) (hσ : sigma H true ≠ 0)
    (past : ℝ → ℝ) (y : State) (I : Bool → ℝ → ℝ)
    (hp : past 1 = observe H y) (hI : ∀ i, I i 0 = 0) {r : ℝ} (hr : 1 ≤ r) :
    original H past y I r ≤ 1 ↔ future H (shift (delta H) y) I (Real.log r) ≤ 0 := by
  rw [original_ge_one H past y I hp hI hr, future_shift H hσ]
  rw [sub_nonpos, neg_mul, Real.exp_neg]
  have hx := Real.exp_pos (H * Real.log r)
  rw [← one_div, le_div_iff₀ hx]
  rw [mul_comm]

/-- A logarithmic-time zero-wall test using a dense set pulled back by log
from original time. The right endpoint is also required to be strictly inside. -/
def lateCheck (H s : ℝ) (y : State) (I : Bool → ℝ → ℝ) : Prop :=
  wallCheck 1 (Real.exp s) 0 (fun r ↦ future H y I (Real.log r)) ∧ future H y I s < 0

theorem original_wall_split (H : ℝ) (hσ : sigma H true ≠ 0)
    (past : ℝ → ℝ) (y : State) (I : Bool → ℝ → ℝ)
    (hp : past 1 = observe H y) (hI : ∀ i, I i 0 = 0)
    {T : ℝ} (hT : 1 ≤ T) (hCt : ContinuousOn (original H past y I) (Icc 0 T))
    (hEnd : original H past y I T ≠ 1) :
    (∀ r ∈ Icc 0 T, original H past y I r ≤ 1) ↔
      wallCheck 0 1 1 past ∧ lateCheck H (Real.log T) (shift (delta H) y) I := by
  have hpast (r : ℝ) (hr : r ≤ 1) : original H past y I r = past r := by
    simp [original, hr]
  have hpc : ContinuousOn past (Icc 0 1) :=
    (hCt.mono fun _ hr ↦ ⟨hr.1, hr.2.trans hT⟩).congr fun r hr ↦ (hpast r hr.2).symm
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  rw [wallCheck_iff_all zero_le_one hpc]
  unfold lateCheck
  rw [Real.exp_log hTpos]
  set A := original H past y I with hA
  set F := fun r : ℝ ↦ future H (shift (delta H) y) I (Real.log r) with hF
  have hf (r : ℝ) (hr : 1 ≤ r) : F r = Real.exp (-H * Real.log r) * (A r - 1) := by
    change future H (shift (delta H) y) I (Real.log r) =
      Real.exp (-H * Real.log r) * (original H past y I r - 1)
    rw [future_shift H hσ, original_ge_one H past y I hp hI hr]
    have hex : Real.exp (-H * Real.log r) * Real.exp (H * Real.log r) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    rw [mul_sub, mul_one, ← mul_assoc, hex, one_mul]
  have hlog : ContinuousOn Real.log (Icc 1 T) :=
    Real.continuousOn_log.mono (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hC1 : ContinuousOn (fun r ↦ Real.exp (-H * Real.log r)) (Icc 1 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog)
  have hC2 : ContinuousOn A (Icc 1 T) :=
    hCt.mono fun _ hr ↦ ⟨zero_le_one.trans hr.1, hr.2⟩
  have hFC : ContinuousOn F (Icc 1 T) :=
    (hC1.mul (hC2.sub continuousOn_const)).congr fun r hr ↦ hf r hr.1
  rw [wallCheck_iff_all hT hFC]
  have hF_T : F T < 0 ↔ A T < 1 := by
    rw [hf T hT]
    have hpos : 0 < Real.exp (-H * Real.log T) := Real.exp_pos _
    constructor
    · intro hn
      rcases mul_neg_iff.mp hn with hh | hh
      · exact sub_neg.mp hh.2
      · exact False.elim (hpos.not_gt hh.1)
    · intro hn
      exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hn)
  change (∀ r ∈ Icc 0 T, A r ≤ 1) ↔
    (∀ r ∈ Icc (0 : ℝ) 1, past r ≤ 1) ∧ (∀ r ∈ Icc 1 T, F r ≤ 0) ∧ F T < 0
  rw [hF_T]
  constructor
  · intro ha
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, lt_of_le_of_ne (ha T ⟨hTpos.le, le_rfl⟩) hEnd⟩
    · rw [← hpast r hr.2]
      exact ha r ⟨hr.1, hr.2.trans hT⟩
    · exact (late_wall H hσ past y I hp hI hr.1).mp (ha r ⟨zero_le_one.trans hr.1, hr.2⟩)
  · rintro ⟨he, hl, -⟩ r hr
    by_cases h : r ≤ 1
    · simpa [hA, original, h] using he r ⟨hr.1, h⟩
    · have hr1 := (lt_of_not_ge h).le
      exact (late_wall H hσ past y I hp hI hr1).mpr (hl r ⟨hr1, hr.2⟩)

#print axioms future_shift
#print axioms observe_endpoint
#print axioms wallCheck_iff_all
#print axioms original_wall_split

end PositiveHurstFBM
