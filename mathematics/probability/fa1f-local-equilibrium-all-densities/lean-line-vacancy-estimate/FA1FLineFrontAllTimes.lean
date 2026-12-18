import FA1FLineFrontTaylorLimit
open Filter
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront

lemma lineLimit_contraction_dist {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : LayoutObs) : dist (lineLimit q t f) (lineLimit q t g)≤dist f g :=
  le_of_tendsto_of_tendsto'
    ((lineLimit_tendsto hq hQ ht f).dist (lineLimit_tendsto hq hQ ht g))
    tendsto_const_nhds (fun N=>lineBox_contraction_dist N hq hQ ht f g)

lemma fullMarkedExp_norm {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (N : ℕ) :
    ‖NormedSpace.exp ℝ (t • fullMarkedGen N q)‖≤1 := by
  let c := t*(N+1:ℝ)
  have hc : 0≤c := by positivity
  change ‖NormedSpace.exp ℝ (t • ((N+1:ℝ) • (allMarkStep N q-1)))‖≤_
  rw [smul_smul,clock_exponential_uniformized,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  have H := genericClockExpNorm (c • allMarkStep N q)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc] at H
  have HC : c * ‖allMarkStep N q‖ ≤ c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (allMarkStep_norm_le N hq hQ) hc
  change Real.exp (-c)*‖NormedSpace.exp ℝ (c • allMarkStep N q)‖≤1
  exact (mul_le_mul_of_nonneg_left (H.trans (Real.exp_le_exp.mpr HC)) (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

lemma lineInFiniteFront_sub (f g : LayoutObs) (N : ℕ) :
    lineInFiniteFront f N-lineInFiniteFront g N = lineInFiniteFront (f-g) N := by
  ext x
  rcases x with ⟨u,j⟩
  exact rfl

lemma lineInFiniteFront_norm' (f : LayoutObs) (N : ℕ) : ‖lineInFiniteFront f N‖≤‖f‖ :=
  sampleMarkedFamily_norm_le _ _ (norm_nonneg f) (lineInFrontFamily_norm f)

lemma marked_pullback_contraction {q t : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : 0≤t)
    (f g : LayoutObs) (w : ℤ) (ξ : State) :
    dist (applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily f) t w ξ)
      (applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily g) t w ξ) ≤ dist f g := by
  have Uf := ((BoundedContinuousFunction.continuous_eval_const (x:=ξ)).tendsto _).comp
    (attempt_law_finite_tendsto hq hQ (norm_nonneg f) (lineInFrontFamily f) (lineInFrontFamily_norm f) t ht w)
  have Ug := ((BoundedContinuousFunction.continuous_eval_const (x:=ξ)).tendsto _).comp
    (attempt_law_finite_tendsto hq hQ (norm_nonneg g) (lineInFrontFamily g) (lineInFrontFamily_norm g) t ht w)
  apply le_of_tendsto (Uf.dist Ug)
  refine Eventually.of_forall fun N=>?_
  change dist (applyAttemptLaw (finiteInteriorTime N q) q (lineInFrontFamily f) t w ξ)
    (applyAttemptLaw (finiteInteriorTime N q) q (lineInFrontFamily g) t w ξ)≤dist f g
  rw [finite_exact_attempt_general_test hq hQ N t ht (lineInFrontFamily f) (norm_nonneg f) (lineInFrontFamily_norm f),
    finite_exact_attempt_general_test hq hQ N t ht (lineInFrontFamily g) (norm_nonneg g) (lineInFrontFamily_norm g)]
  let P := NormedSpace.exp ℝ (t • fullMarkedGen N q)
  let x := (restrictState N ξ,w)
  have E : dist f g=‖f-g‖ := dist_eq_norm ..
  rw [Real.dist_eq,E,← Real.norm_eq_abs]
  change ‖P (lineInFiniteFront f N) x-P (lineInFiniteFront g N) x‖≤_
  have H := (P (lineInFiniteFront f N-lineInFiniteFront g N)).norm_coe_le_norm x
  rw [map_sub,BoundedContinuousFunction.sub_apply] at H
  apply H.trans
  rw [←map_sub,lineInFiniteFront_sub]
  apply (P.le_opNorm _).trans
  exact (mul_le_mul (fullMarkedExp_norm hq hQ ht N) (lineInFiniteFront_norm' (f-g) N)
    (norm_nonneg _) zero_le_one).trans_eq (by ring)

theorem line_marked_intertwining_small_general {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (ht' : t<Real.exp (-4)) (f : LayoutObs)
    (w : ℤ) (ξ : State) :
    applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily f) t w ξ =
      lineLimit q t f (absoluteLayout w ξ) := by
  let Q (g : LayoutObs) := applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily g) t w ξ
  let P (g : LayoutObs) := lineLimit q t g (absoluteLayout w ξ)
  have hQ' : LipschitzWith 1 Q := LipschitzWith.of_dist_le_mul (fun a b=>by
    simpa only [NNReal.coe_one,one_mul] using marked_pullback_contraction hq hQ ht a b w ξ)
  have hP' : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul (fun a b=>by
    simp only [NNReal.coe_one,one_mul]
    exact (BoundedContinuousFunction.dist_coe_le_dist (absoluteLayout w ξ)).trans
      (lineLimit_contraction_dist hq hQ ht a b))
  have A := (hQ'.continuous.tendsto f).comp (truncateLayoutObs_tendsto f)
  have B := (hP'.continuous.tendsto f).comp (truncateLayoutObs_tendsto f)
  have HE (N : ℕ) : Q (truncateLayoutObs N f)=P (truncateLayoutObs N f) :=
    line_marked_intertwining_small hq hQ ht ht' _ (truncateLayoutObs_depends N f) w ξ
  exact tendsto_nhds_unique A (B.congr (fun N=>(HE N).symm))

/-- Exact all-time line/right-front reconstruction for arbitrary bounded
continuous layout tests. The equality connects the actual absolute-line
Feller limit and actual marked boundary-attempt process, with no common
independent-left/right trajectory assumption. -/
theorem actual_line_right_front_intertwining {q t : ℝ}
    (hq : 0≤q) (hQ : q≤1) (ht : 0≤t) (f : LayoutObs) (w : ℤ) (ξ : State) :
    applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily f) t w ξ =
      lineLimit q t f (absoluteLayout w ξ) := by
  have Step (s : ℝ) (hs : 0≤s) (hs' : s<Real.exp (-4)) (n : ℕ) :
      ∀ (g : LayoutObs) (u : ℤ) (η : State),
        applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily g) ((n:ℝ)*s) u η =
          lineLimit q ((n:ℝ)*s) g (absoluteLayout u η) := by
    induction n with
    | zero =>
      intro g u η
      simpa only [Nat.cast_zero,zero_mul] using
        line_marked_intertwining_small_general hq hQ (t:=0) le_rfl (Real.exp_pos _) g u η
    | succ n ih =>
      intro g u η
      have H : (n.succ:ℝ)*s=s+(n:ℝ)*s := by push_cast; ring
      rw [H,← actual_attemptLaw_semigroup hq hQ s ((n:ℝ)*s) hs (by positivity) (lineInFrontFamily g)
        (norm_nonneg g) (lineInFrontFamily_norm g),lineLimit_semigroup hq hQ hs (by positivity)]
      have E : applyAttemptLaw (actualInteriorTime hq hQ) q (lineInFrontFamily g) ((n:ℝ)*s) =
          lineInFrontFamily (lineLimit q ((n:ℝ)*s) g) := by
        funext v
        ext ζ
        exact ih g v ζ
      rw [E]
      exact line_marked_intertwining_small_general hq hQ hs hs' _ u η
  obtain ⟨n,hn⟩ := exists_nat_gt (t / Real.exp (-4))
  have hn1 : 0<(n:ℝ)+1 := by positivity
  let s := t/(n+1)
  have hs : 0≤s := div_nonneg ht hn1.le
  have hs' : s<Real.exp (-4) := (div_lt_iff₀ hn1).mpr (by
    have H := (div_lt_iff₀ (Real.exp_pos (-4))).mp hn
    nlinarith only [H,Real.exp_pos (-4)])
  have E : ((n+1:ℕ):ℝ)*s=t := by unfold s; push_cast; field_simp
  simpa only [E] using Step s hs hs' (n+1) f w ξ

#print axioms actual_line_right_front_intertwining
end FA1FLine
