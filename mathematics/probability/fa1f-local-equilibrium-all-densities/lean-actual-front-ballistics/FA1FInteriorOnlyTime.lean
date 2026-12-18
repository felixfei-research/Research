import FA1FInteriorOnlyMarkovLimit
import FA1FInteriorOnlyGeneratorDerivative
import FA1FFrontStrongContinuity
open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FA1FFront

lemma actual_interior_markov_norm_le {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontContinuumObs) : ‖actualInteriorOperator hq hQ ht f‖≤‖f‖ :=
  le_of_tendsto_of_tendsto' (actualInteriorOperator_tendsto hq hQ ht f).norm
    tendsto_const_nhds (fun N=>liftedInteriorLinear_norm N hq hQ ht f)

lemma actual_interior_markov_cylinder_small {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (m : ℕ) (f : FrontContinuumObs) (hf : prefixObservable m f) :
    ∀ ε>0, ∃ δ>0, ∀ t (ht : 0≤t), t<δ → ‖actualInteriorOperator hq hQ ht f-f‖<ε := by
  obtain ⟨K,hK,H⟩ := actual_interior_generator_uniform_expansion m hq hQ f hf
  let g := BoundedContinuousFunction.mkOfCompact
    ⟨interiorGenerator m q f,continuous_of_prefixObservable (interiorGenerator_prefix m q f hf)⟩
  intro ε hε
  let C := 1+‖g‖+K
  have hC : 0<C := by have := norm_nonneg g; linarith
  refine ⟨min (1/4) (ε/C),lt_min (by norm_num) (div_pos hε hC),fun t ht hδ=>?_⟩
  have hsmall := (lt_min_iff.mp hδ).1.le
  have htC := (lt_div_iff₀ hC).mp (lt_min_iff.mp hδ).2
  have HG : ‖actualInteriorOperator hq hQ ht f-f‖≤t*‖g‖+K*t^2 := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖actualInteriorOperator hq hQ ht f x-f x‖≤_
    rw [Real.norm_eq_abs,show actualInteriorOperator hq hQ ht f x-f x =
      (actualInteriorOperator hq hQ ht f x-f x-t*g x)+t*g x by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg ht]
    have HE := H t ht hsmall x
    change |actualInteriorOperator hq hQ ht f x-f x-t*g x|≤K*t^2 at HE
    have Hf : |g x|≤‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
    linarith only [HE,mul_le_mul_of_nonneg_left Hf ht]
  exact HG.trans_lt (by
    have H' : t^2≤t := by nlinarith [mul_nonneg ht (show 0≤1-t by linarith)]
    have HK := mul_le_mul_of_nonneg_left H' hK
    dsimp [C] at htC
    nlinarith only [htC,HK,ht])

lemma actual_interior_markov_strong_at_zero {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : FrontContinuumObs) :
    ∀ ε>0, ∃ δ>0, ∀ t (ht : 0≤t), t<δ → ‖actualInteriorOperator hq hQ ht f-f‖<ε := by
  intro ε hε
  have HA := (Metric.tendsto_nhds.mp (truncateObservable_norm_limit f)) (ε/4) (by positivity)
  obtain ⟨m,hm⟩ := HA.exists
  let g := truncateObservable m f
  have hfg : ‖f-g‖<ε/4 := by rw [← dist_eq_norm,dist_comm]; exact hm
  obtain ⟨δ,hδ,H⟩ := actual_interior_markov_cylinder_small hq hQ m g (truncateObservable_prefix m f)
    (ε/2) (by positivity)
  refine ⟨δ,hδ,fun t ht htd=>?_⟩
  let P := actualInteriorOperator hq hQ ht
  have HP := actual_interior_markov_norm_le hq hQ ht (f-g)
  rw [actual_interior_markov_sub] at HP
  change ‖P f-f‖<ε
  rw [show P f-f=(P f-P g)+(P g-g)+(g-f) by abel]
  have HH : ‖g-f‖=‖f-g‖ := norm_sub_rev _ _
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt
    (by linarith only [HP,H t ht htd,HH,hfg])

lemma actual_interior_markov_increment_norm {q s t : ℝ} (hq : 0≤q) (hQ : q≤1)
    (hs : 0≤s) (hst : s≤t) (f : FrontContinuumObs) :
    ‖actualInteriorOperator hq hQ (hs.trans hst) f-actualInteriorOperator hq hQ hs f‖ ≤
      ‖actualInteriorOperator hq hQ (sub_nonneg.mpr hst) f-f‖ := by
  have H : s+(t-s)=t := by ring
  have E : actualInteriorOperator hq hQ (hs.trans hst) f =
      actualInteriorOperator hq hQ (add_nonneg hs (sub_nonneg.mpr hst)) f := by congr 1; exact H.symm
  rw [E,actualInteriorOperator_semigroup,← actual_interior_markov_sub]
  exact actual_interior_markov_norm_le hq hQ hs _

def actualInteriorTime {q : ℝ} (hq : 0≤q) (hQ : q≤1) (t : ℝ) (f : FrontContinuumObs) :
    FrontContinuumObs := actualInteriorOperator hq hQ (le_max_left 0 t) f

lemma actualInteriorTime_nonneg {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (f : FrontContinuumObs) :
    actualInteriorTime hq hQ t f=actualInteriorOperator hq hQ ht f := by
  unfold actualInteriorTime
  congr 1
  exact max_eq_right ht

theorem actual_interior_time_continuous {q : ℝ} (hq : 0≤q) (hQ : q≤1) (f : FrontContinuumObs) :
    Continuous (fun t=>actualInteriorTime hq hQ t f) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := actual_interior_markov_strong_at_zero hq hQ f ε hε
  refine ⟨δ,hδ,fun s hs=>?_⟩
  have hd : dist (max (0:ℝ) s) (max 0 t)≤dist s t := by
    rw [Real.dist_eq,Real.dist_eq]
    by_cases h₁ : 0≤s <;> by_cases h₂ : 0≤t
    · simp [max_eq_right h₁,max_eq_right h₂]
    · rw [max_eq_right h₁,max_eq_left (le_of_not_ge h₂),sub_zero,abs_of_nonneg h₁,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left (le_of_not_ge h₁),max_eq_right h₂,zero_sub,abs_neg,abs_of_nonneg h₂,
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left (le_of_not_ge h₁),max_eq_left (le_of_not_ge h₂)]
  have HH : |max (0:ℝ) s-max 0 t|<δ := hd.trans_lt hs
  rw [dist_eq_norm]
  unfold actualInteriorTime
  by_cases h : max (0:ℝ) t ≤ max 0 s
  · have hh : max (0:ℝ) s-max 0 t<δ := (le_abs_self _).trans_lt HH
    exact (actual_interior_markov_increment_norm hq hQ (le_max_left 0 t) h f).trans_lt
      (H _ (sub_nonneg.mpr h) hh)
  · have h' := le_of_not_ge h
    rw [norm_sub_rev]
    have hh : max (0:ℝ) t-max 0 s<δ := by rw [← neg_sub]; exact (neg_le_abs _).trans_lt HH
    exact (actual_interior_markov_increment_norm hq hQ (le_max_left 0 s) h' f).trans_lt
      (H _ (sub_nonneg.mpr h') hh)

#print axioms actual_interior_time_continuous
end FA1FFront
