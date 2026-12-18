import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open MeasureTheory Filter Set Function
open scoped Topology
set_option linter.unusedSectionVars false
namespace NishimoriCoexistence
variable {X : Type*} [MeasurableSpace X]

noncomputable def hopfMax (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max 0 (f x + hopfMax T f n (T x))

lemma hopfMax_nonneg (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    0 ≤ hopfMax T f n x := by cases n <;> simp [hopfMax]

lemma hopfMax_mono (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    hopfMax T f n x ≤ hopfMax T f (n+1) x := by
  induction n generalizing x with
  | zero => exact hopfMax_nonneg T f 1 x
  | succ n ih => exact max_le_max le_rfl (add_le_add_left (ih (T x)) _)

lemma hopfMax_measurable {T : X → X} {f : X → ℝ}
    (hT : Measurable T) (hf : Measurable f) (n : ℕ) : Measurable (hopfMax T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

lemma hopfMax_le {f : X → ℝ} (T : X → X) {C : ℝ} (hC : 0≤C)
    (hf : ∀ x, |f x| ≤ C) (n : ℕ) (x : X) : hopfMax T f n x ≤ n*C := by
  induction n generalizing x with
  | zero => simp [hopfMax]
  | succ n ih =>
    change max 0 (f x + hopfMax T f n (T x)) ≤ (↑(n+1):ℝ)*C
    rw [Nat.cast_add, Nat.cast_one,add_mul,one_mul]
    exact max_le (by positivity) (by linarith [(abs_le.mp (hf x)).2,ih (T x)])

lemma birkhoffSum_le_hopfMax (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    birkhoffSum T f n x ≤ hopfMax T f n x := by
  induction n generalizing x with
  | zero => simp [hopfMax]
  | succ n ih =>
    rw [birkhoffSum_succ']
    exact (add_le_add_left (ih (T x)) _).trans (le_max_right _ _)

lemma integral_preserved {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : Measurable g) : (∫ x, g (T x) ∂μ) = ∫ x, g x ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable hg.aestronglyMeasurable, hT.map_eq]

lemma hopf_finite_nonnegative {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0≤C) (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    0 ≤ ∫ x, (if 0 < hopfMax T f (n+1) x then f x else 0) ∂μ := by
  let g := hopfMax T f (n+1)
  let h := hopfMax T f n
  have mg := hopfMax_measurable hT.measurable hf (n+1)
  have mh := hopfMax_measurable hT.measurable hf n
  have ig : Integrable g μ := Integrable.of_bound mg.aestronglyMeasurable ((n+1)*C)
    (Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hopfMax_nonneg T f _ x)]
      simpa only [Nat.cast_succ] using hopfMax_le T hC hb (n+1) x)
  have ih : Integrable (fun x=>h (T x)) μ :=
    Integrable.of_bound (mh.comp hT.measurable).aestronglyMeasurable (n*C)
      (Eventually.of_forall fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hopfMax_nonneg T f _ (T x))]
        exact hopfMax_le T hC hb _ (T x))
  have mf : Measurable (fun x => if 0<g x then f x else 0) :=
    hf.ite (measurableSet_lt measurable_const mg) measurable_const
  have iF : Integrable (fun x=>if 0<g x then f x else 0) μ :=
    Integrable.of_bound mf.aestronglyMeasurable C (Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs]; split <;> simp_all)
  have hp (x : X) : g x-h (T x) ≤ if 0<g x then f x else 0 := by
    split
    next hx =>
      have he : g x = f x+h (T x) := by
        change 0 < max 0 (f x+h (T x)) at hx
        have ha : 0 < f x+h (T x) := by simpa using hx
        exact max_eq_right ha.le
      linarith
    next hx =>
      have hz : g x=0 := le_antisymm (not_lt.mp hx) (hopfMax_nonneg T f _ x)
      rw [hz,zero_sub]
      exact neg_nonpos.mpr (hopfMax_nonneg T f _ (T x))
  have hle := integral_mono (ig.sub ih) iF hp
  change (∫ x, g x-h (T x) ∂μ) ≤ _ at hle
  rw [integral_sub ig ih, integral_preserved hT mh] at hle
  have hi : Integrable h μ := Integrable.of_bound mh.aestronglyMeasurable (n*C)
      (Eventually.of_forall fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hopfMax_nonneg T f _ x)]
        exact hopfMax_le T hC hb _ x)
  have hh := integral_mono hi ig (hopfMax_mono T f n)
  linarith

lemma integral_nonneg_of_some_positive_sum {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0≤C) (hb : ∀ x, |f x| ≤ C)
    (he : ∀ x, ∃ n, 0 < birkhoffSum T f n x) :
    0 ≤ ∫ x, f x ∂μ := by
  let F (n : ℕ) (x : X) := if 0 < hopfMax T f (n+1) x then f x else 0
  have hm (n : ℕ) : Measurable (F n) :=
    hf.ite (measurableSet_lt measurable_const (hopfMax_measurable hT.measurable hf _)) measurable_const
  have hB (n : ℕ) (x : X) : ‖F n x‖ ≤ C := by
    rw [Real.norm_eq_abs]; unfold F; split <;> simp_all
  have hpt (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    obtain ⟨k,hk⟩ := he x
    apply (tendsto_congr' _).mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop k] with n hn
    have H : hopfMax T f k x ≤ hopfMax T f (n+1) x :=
      (monotone_nat_of_le_succ (fun k=>hopfMax_mono T f k x)) (hn.trans (Nat.le_succ _))
    exact if_pos ((hk.trans_le (birkhoffSum_le_hopfMax T f _ _)).trans_le H)
  have hL : Tendsto (fun n=>∫ x,F n x ∂μ) atTop (𝓝 (∫ x,f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _=>C)
      (fun n=>(hm n).aestronglyMeasurable) (integrable_const C)
      (fun n=>Eventually.of_forall (hB n)) (Eventually.of_forall hpt)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hL
    (fun n=>hopf_finite_nonnegative hT hf hC hb n)


lemma average_abs_le (T : X → X) {f : X → ℝ} {C : ℝ} (hC : 0≤C)
    (hf : ∀ x, |f x| ≤ C) (n : ℕ) (x : X) :
    |birkhoffAverage ℝ T f n x|≤C := by
  by_cases hn : n=0
  · simpa [hn] using hC
  change |(n:ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (T^[j] x)|≤C
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
  calc
    _ ≤ (n:ℝ)⁻¹ * (∑ j ∈ Finset.range n, |f (T^[j] x)|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ (n:ℝ)⁻¹ * ((n:ℝ)*C) := by
      gcongr
      simpa using (Finset.sum_le_sum (s:=Finset.range n) (fun j _=>hf (T^[j] x)))
    _ = C := by rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn),one_mul]

private lemma boundedUpper (u : ℕ→ℝ) {C : ℝ} (h : ∀ n, |u n|≤C) :
    atTop.IsBoundedUnder (·≤·) u :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (h n)).2)
private lemma boundedLower (u : ℕ→ℝ) {C : ℝ} (h : ∀ n, |u n|≤C) :
    atTop.IsBoundedUnder (·≥·) u :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (abs_le.mp (h n)).1)

noncomputable def oscUpper (T : X → X) (f : X → ℝ) (x : X) :=
  limsup (fun n : ℕ => birkhoffAverage ℝ T f n x) atTop

lemma oscUpper_abs_le (T : X → X) {f : X → ℝ} {C : ℝ} (hC : 0≤C)
    (hf : ∀ x, |f x|≤C) (x : X) : |oscUpper T f x|≤C := by
  unfold oscUpper
  let u n := birkhoffAverage ℝ T f n x
  have h n := average_abs_le T hC hf n x
  exact abs_le.mpr ⟨le_limsup_of_frequently_le
      ((Eventually.of_forall fun n => (abs_le.mp (h n)).1).frequently) (boundedUpper u h),
    limsup_le_of_le (boundedLower u h).isCoboundedUnder_le
      (Eventually.of_forall fun n => (abs_le.mp (h n)).2)⟩

lemma oscUpper_measurable {T : X → X} {f : X→ℝ} (hT : Measurable T) (hf : Measurable f)
    {C : ℝ} (hC : 0≤C) (hb : ∀ x, |f x|≤C) : Measurable (oscUpper T f) := by
  have he : oscUpper T f = fun x => ⨅ n : ℕ, ⨆ i : ℕ, birkhoffAverage ℝ T f (i+n) x := by
    funext x
    let u n := birkhoffAverage ℝ T f n x
    let v (n : ℕ) := ⨆ i : ℕ, u (i+n)
    have h (n : ℕ) := abs_le.mp (average_abs_le T hC hb n x)
    have hV (n : ℕ) : BddAbove (range fun i : ℕ=>u (i+n)) := ⟨C,by rintro _ ⟨i,rfl⟩; exact (h _).2⟩
    have hl (n : ℕ) : -C≤v n := (h n).1.trans (by simpa using le_ciSup (hV n) 0)
    have hB : BddBelow (range v) := ⟨-C,by rintro _ ⟨n,rfl⟩; exact hl n⟩
    change limsup u atTop = ⨅ n,v n
    apply le_antisymm
    · apply le_ciInf; intro n
      apply limsup_le_of_le (boundedLower u (fun n=>average_abs_le T hC hb n x)).isCoboundedUnder_le
      filter_upwards [eventually_ge_atTop n] with i hi
      have H := le_ciSup (hV n) (i-n)
      simpa [Nat.sub_add_cancel hi] using H
    · apply le_of_forall_pos_le_add; intro ε hε
      obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε)
        (boundedUpper u (fun n=>average_abs_le T hC hb n x)))
      apply (ciInf_le hB n).trans
      apply ciSup_le; intro i
      exact (hn _ (Nat.le_add_left ..)).le
  rw [he]
  apply Measurable.iInf; intro n
  apply Measurable.iSup; intro i
  exact measurable_const.mul (Finset.measurable_sum _ (fun j _ => hf.comp (hT.iterate j)))

lemma oscUpper_invariant (T : X → X) {f : X→ℝ} {C : ℝ} (hC : 0≤C)
    (hf : ∀ x, |f x|≤C) (x : X) : oscUpper T f (T x)=oscUpper T f x := by
  let u n := birkhoffAverage ℝ T f n x
  let v n := birkhoffAverage ℝ T f n (T x)
  let w := v-u
  have hw (n : ℕ) : |w n|≤2*C*(n:ℝ)⁻¹ := by
    change |v n-u n|≤_
    rw [birkhoffAverage_apply_sub_birkhoffAverage,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)⁻¹)]
    have HH := (abs_sub _ _).trans (add_le_add (hf (T^[n] x)) (hf x))
    linarith [mul_le_mul_of_nonneg_left HH (by positivity : 0≤(n:ℝ)⁻¹)]
  have hz : Tendsto w atTop (𝓝 0) := by
    have H := tendsto_inverse_atTop_nhds_zero_nat.const_mul (2*C)
    apply squeeze_zero_norm (fun n=> ?_) (by simpa using H)
    simpa [Real.norm_eq_abs] using hw n
  have hU (n : ℕ) := average_abs_le T hC hf n x
  have hW (n : ℕ) : |w n|≤2*C := by
    change |v n-u n|≤_
    exact (abs_sub _ _).trans (by linarith [average_abs_le T hC hf n (T x),hU n])
  have E : u+w=v := by ext n; change u n+(v n-u n)=v n; ring
  have A := limsup_add_le (u:=u) (v:=w) (boundedLower u hU) (boundedUpper u hU)
    (boundedLower w hW).isCoboundedUnder_le (boundedUpper w hW)
  have B := le_limsup_add (u:=u) (v:=w) (boundedUpper u hU) (boundedLower u hU).isCoboundedUnder_le
    (boundedUpper w hW) (boundedLower w hW)
  rw [E,hz.limsup_eq,add_zero] at A
  rw [E,hz.liminf_eq,add_zero] at B
  exact le_antisymm A B

lemma integral_oscUpper_le {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0≤C) (hb : ∀ x, |f x|≤C) :
    (∫ x,oscUpper T f x ∂μ)≤∫ x,f x ∂μ := by
  let U := oscUpper T f
  have hm := oscUpper_measurable hT.measurable hf hC hb
  have hU := oscUpper_abs_le T hC hb
  have hUi : U ∘ T = U := funext fun x=>oscUpper_invariant T hC hb x
  have ii : Integrable U μ := Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hU x)
  have fi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hb x)
  refine le_of_forall_pos_le_add fun ε hε=> ?_
  let g := f-U+fun _=>ε
  have hmG : Measurable g := (hf.sub hm).add measurable_const
  have hbG (x : X) : |g x|≤C+C+ε := by
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hb x) (hU x)))
      (abs_of_pos hε).le)
  have G (x : X) : ∃ n,0<birkhoffSum T g n x := by
    let s n := birkhoffAverage ℝ T f n x
    have hs n := average_abs_le T hC hb n x
    have H : ∃ᶠ n in atTop, U x-ε<s n := frequently_lt_of_lt_limsup
      (boundedLower s hs).isCoboundedUnder_le (sub_lt_self _ hε)
    obtain ⟨n,hn,hr⟩ := (H.and_eventually (eventually_gt_atTop (0:ℕ))).exists
    have hconst : birkhoffAverage ℝ T (fun _ => ε) n = (fun _ => ε) :=
      birkhoffAverage_of_comp_eq rfl (Nat.ne_of_gt hr)
    have hup : birkhoffAverage ℝ T U n = U := birkhoffAverage_of_comp_eq hUi (Nat.ne_of_gt hr)
    have HH : 0 < birkhoffAverage ℝ T g n x := by
      unfold g
      rw [birkhoffAverage_add, birkhoffAverage_sub]
      change 0 < s n-birkhoffAverage ℝ T U n x+birkhoffAverage ℝ T (fun _=>ε) n x
      rw [hup,hconst]
      change 0 < s n-U x+ε
      linarith
    change 0 < (n:ℝ)⁻¹*birkhoffSum T g n x at HH
    exact ⟨n,pos_of_mul_pos_right HH (by positivity)⟩
  have A := integral_nonneg_of_some_positive_sum hT hmG (by positivity) hbG G
  change 0 ≤ ∫ x, (f-U) x+ε ∂μ at A
  rw [integral_add (fi.sub ii) (integrable_const ε)] at A
  change 0 ≤ (∫ x, f x-U x ∂μ)+(∫ _ : X,ε ∂μ) at A
  rw [integral_sub fi ii,integral_const,measureReal_univ_eq_one,one_smul] at A
  linarith

/-- Bounded pointwise ergodic theorem for a measure-preserving probability-space map. -/
theorem bounded_pointwise_ergodic {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0≤C) (hb : ∀ x, |f x|≤C) :
    ∀ᵐ x ∂μ, Tendsto (fun n=>birkhoffAverage ℝ T f n x) atTop (𝓝 (oscUpper T f x)) := by
  let U := oscUpper T f
  let D := oscUpper T (-f)
  have hbn (x : X) : |(-f) x|≤C := by simpa using hb x
  have hmU := oscUpper_measurable hT.measurable hf hC hb
  have hmD := oscUpper_measurable hT.measurable hf.neg hC hbn
  have Ui : Integrable U μ := Integrable.of_bound hmU.aestronglyMeasurable C
    (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using oscUpper_abs_le T hC hb x)
  have Di : Integrable D μ := Integrable.of_bound hmD.aestronglyMeasurable C
    (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using oscUpper_abs_le T hC hbn x)
  have hlim (x : X) : D x = -liminf (fun n=>birkhoffAverage ℝ T f n x) atTop := by
    let s n := birkhoffAverage ℝ T f n x
    have hh n := average_abs_le T hC hb n x
    change limsup (fun n=>birkhoffAverage ℝ T (-f) n x) atTop = _
    simp_rw [birkhoffAverage_neg,Pi.neg_apply]
    change limsup (fun n=> -s n) atTop = -liminf s atTop
    have H := limsup_const_sub atTop s (0:ℝ) (boundedUpper s hh).isCoboundedUnder_ge (boundedLower s hh)
    simpa [s] using H
  have nonneg (x : X) : 0 ≤ U x+D x := by
    rw [hlim]
    exact sub_nonneg.mpr (liminf_le_limsup
      (boundedUpper _ (fun n=>average_abs_le T hC hb n x))
      (boundedLower _ (fun n=>average_abs_le T hC hb n x)))
  have A := integral_oscUpper_le hT hf hC hb
  have B := integral_oscUpper_le hT hf.neg hC hbn
  change (∫ x,D x ∂μ) ≤ ∫ x, -f x ∂μ at B
  rw [integral_neg] at B
  have hI : (∫ x, U x+D x ∂μ) = 0 := by
    have H := integral_nonneg (f:=fun x=>U x+D x) nonneg (μ:=μ)
    change 0 ≤ ∫ x, U x+D x ∂μ at H
    rw [integral_add Ui Di] at H ⊢
    change (∫ x,U x ∂μ)≤_ at A
    linarith
  have e : (fun x => U x+D x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall nonneg) (Ui.add Di)).mp hI
  filter_upwards [e] with x hx
  apply tendsto_of_liminf_eq_limsup
  · rw [hlim] at hx
    change U x + -liminf (fun n=>birkhoffAverage ℝ T f n x) atTop = 0 at hx
    change liminf (fun n=>birkhoffAverage ℝ T f n x) atTop = U x
    linarith
  · rfl
  · exact boundedUpper _ (fun n=>average_abs_le T hC hb n x)
  · exact boundedLower _ (fun n=>average_abs_le T hC hb n x)
#print axioms bounded_pointwise_ergodic
end NishimoriCoexistence
