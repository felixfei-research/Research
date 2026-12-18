import FA1FMarkedAttemptSeries
open Filter MeasureTheory
open scoped Topology Interval BigOperators
noncomputable section
namespace FA1FFront

def finiteInteriorTime (N : ℕ) (q t : ℝ) (f : FrontObs) : FrontObs :=
  liftFiniteObs N (finiteInteriorSemigroup N q (max 0 t) (f ∘ extendState N))

lemma finiteInteriorTime_eq (N : ℕ) {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f : FrontObs) : finiteInteriorTime N q t f=liftedInteriorOperator N hq hQ ht f := by
  ext x
  change finiteInteriorSemigroup N q (max 0 t) (f ∘ extendState N) (restrictState N x) =
    finiteInteriorSemigroup N q t (f ∘ extendState N) (restrictState N x)
  rw [max_eq_right ht]

lemma finiteInteriorTime_continuous (N : ℕ) (q : ℝ) (f : FrontObs) :
    Continuous (fun t : ℝ => finiteInteriorTime N q t f) := by
  exact (liftFiniteObs N).continuous.comp <|
    (ContinuousLinearMap.apply ℝ (Obs N) (f ∘ extendState N)).continuous.comp <|
      (finite_semigroup_cont N (interiorGenMap N q)).comp (continuous_const.max continuous_id)

lemma finiteInteriorTime_dist (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) (t : ℝ)
    (f g : FrontObs) : dist (finiteInteriorTime N q t f) (finiteInteriorTime N q t g)≤dist f g := by
  have E (h : FrontObs) : finiteInteriorTime N q t h=
      finiteInteriorTime N q (max 0 t) h := by
    unfold finiteInteriorTime
    rw [max_eq_right (le_max_left (0:ℝ) t)]
  rw [E f,E g,finiteInteriorTime_eq N hq hQ (le_max_left 0 t),finiteInteriorTime_eq N hq hQ (le_max_left 0 t)]
  exact liftedInteriorOperator_dist N hq hQ _ f g

lemma finiteInterior_joint_continuous (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1) :
    Continuous (Function.uncurry (finiteInteriorTime N q)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,HD⟩ := Metric.continuousAt_iff.mp
    ((finiteInteriorTime_continuous N q p.2).continuousAt (x:=p.1)) (ε/2) (by positivity)
  refine ⟨min δ (ε/2), lt_min hd (by positivity),?_⟩
  intro p' hp
  rw [Prod.dist_eq] at hp
  have h1 : dist p'.1 p.1<δ := (le_max_left _ _).trans_lt ((lt_min_iff.mp hp).1)
  have h2 : dist p'.2 p.2<ε/2 := (le_max_right _ _).trans_lt ((lt_min_iff.mp hp).2)
  have H := finiteInteriorTime_dist N hq hQ p'.1 p'.2 p.2
  have H' := dist_triangle (finiteInteriorTime N q p'.1 p'.2)
    (finiteInteriorTime N q p'.1 p.2) (finiteInteriorTime N q p.1 p.2)
  change dist (finiteInteriorTime N q p'.1 p'.2) (finiteInteriorTime N q p.1 p.2) < ε
  linarith only [H,H',h2,HD h1]

lemma finiteInteriorTime_norm_le (N : ℕ) {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (t : ℝ) (ht : 0≤t) (f : FrontObs) : ‖finiteInteriorTime N q t f‖≤‖f‖ := by
  rw [finiteInteriorTime_eq N hq hQ ht]
  exact liftedInteriorOperator_le N hq hQ ht f

lemma finiteInterior_apply_tendsto {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    {F : ℕ → FrontObs} {f : FrontObs} (hF : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun N=>finiteInteriorTime N q t (F N)) atTop
      (𝓝 (actualInteriorTime hq hQ t f)) := by
  rw [actualInteriorTime_nonneg hq hQ ht]
  have K : Tendsto (fun N=>finiteInteriorTime N q t f) atTop
      (𝓝 (actualInteriorOperator hq hQ ht f)) := by
    simpa only [finiteInteriorTime_eq _ hq hQ ht] using actualInteriorOperator_tendsto hq hQ ht f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp K (ε/2) (by positivity),
    Metric.tendsto_nhds.mp hF (ε/2) (by positivity)] with N hN hN'
  exact (dist_triangle _ (finiteInteriorTime N q t f) _).trans_lt (by
    have E := finiteInteriorTime_dist N hq hQ t (F N) f
    linarith only [hN,hN',E])

lemma boundaryObs_tendsto {q : ℝ} {f : MarkedFamily} {F : ℕ→MarkedFamily}
    (hF : ∀ z, Tendsto (fun N=>F N z) atTop (𝓝 (f z))) (z : ℤ) :
    Tendsto (fun N=>boundaryObs q (F N) z) atTop (𝓝 (boundaryObs q f z)) := by
  have H := (pushAttemptObs_continuous.tendsto (f (z+1))).comp (hF (z+1))
  have G := (popAttemptObs_continuous.tendsto (f z, f (z-1))).comp ((hF z).prodMk_nhds (hF (z-1)))
  exact (tendsto_const_nhds.smul H).add (tendsto_const_nhds.smul G)

attribute [local irreducible] finiteInteriorTime actualInteriorTime boundaryObs
set_option maxHeartbeats 600000 in
theorem attemptCoefficient_finite_tendsto {q C : ℝ} (hq : 0≤q) (hQ : q≤1) (hC : 0≤C)
    (f : MarkedFamily) (hf : ∀ z, ‖f z‖≤C)
    (k : ℕ) (t : ℝ) (ht : 0≤t) (z : ℤ) :
    Tendsto (fun N => attemptCoefficient (finiteInteriorTime N q) q f k t z) atTop
      (𝓝 (attemptCoefficient (actualInteriorTime hq hQ) q f k t z)) := by
  induction k generalizing t z with
  | zero => exact finiteInterior_apply_tendsto hq hQ ht tendsto_const_nhds
  | succ k ih =>
    let F (N : ℕ) (s : ℝ) := finiteInteriorTime N q s
      (boundaryObs q (attemptCoefficient (finiteInteriorTime N q) q f k (t-s)) z)
    let G (s : ℝ) := actualInteriorTime hq hQ s
      (boundaryObs q (attemptCoefficient (actualInteriorTime hq hQ) q f k (t-s)) z)
    let B (s : ℝ) := C*(t-s)^k/(k.factorial:ℝ)
    change Tendsto (fun N=>∫ s in 0..t,F N s) atTop (𝓝 (∫ s in 0..t,G s))
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (l:=(atTop : Filter ℕ))
      (F:=F) (f:=G) (μ:=volume) (a:=0) (b:=t) B ?_ ?_ ?_ ?_
    · apply Eventually.of_forall
      intro N
      have HB : Continuous (fun s : ℝ=>boundaryObs q
          (attemptCoefficient (finiteInteriorTime N q) q f k (t-s)) z) :=
        boundaryObs_continuous_family q (fun s : ℝ=>attemptCoefficient (finiteInteriorTime N q) q f k (t-s))
          (fun j => (attemptCoefficient_continuous (finiteInteriorTime N q)
            (finiteInterior_joint_continuous N hq hQ) q f k j).comp
              ((continuous_const : Continuous (fun _ : ℝ=>t)).sub continuous_id)) z
      have HC : Continuous (F N) := by
        change Continuous (fun s : ℝ => finiteInteriorTime N q s
          (boundaryObs q (attemptCoefficient (finiteInteriorTime N q) q f k (t-s)) z))
        have E : Continuous (fun p : ℝ × FrontObs => finiteInteriorTime N q p.1 p.2) :=
          finiteInterior_joint_continuous N hq hQ
        simpa only [Function.comp_def] using E.comp ((continuous_id : Continuous (fun s : ℝ=>s)).prodMk HB)
      exact HC.aestronglyMeasurable
    · apply Eventually.of_forall
      intro N
      apply Eventually.of_forall
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      have hB : 0≤B s := div_nonneg (mul_nonneg hC (pow_nonneg (sub_nonneg.mpr hs.2) _)) (by positivity)
      apply (finiteInteriorTime_norm_le N hq hQ s hs.1.le _).trans
      exact boundaryObs_norm_le hq hQ hB _ (fun j=>attemptCoefficient_bound (P:=finiteInteriorTime N q)
        (finiteInterior_joint_continuous N hq hQ) (finiteInteriorTime_norm_le N hq hQ)
        hq hQ hC f hf k (t-s) (sub_nonneg.mpr hs.2) j) z
    · have HT : Continuous (fun s : ℝ=>t-s) := continuous_const.sub continuous_id
      have H : Continuous B :=
        ((continuous_const (y:=C)).mul (HT.pow k)).div_const (k.factorial:ℝ)
      exact H.intervalIntegrable (μ:=(volume : Measure ℝ)) 0 t
    · apply Eventually.of_forall
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      exact finiteInterior_apply_tendsto hq hQ hs.1.le (boundaryObs_tendsto
        (fun j=>ih (t-s) (sub_nonneg.mpr hs.2) j) z)

#print axioms attemptCoefficient_finite_tendsto
end FA1FFront
