import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Function MeasureTheory Metric
open scoped ENNReal

namespace CriticalRange
namespace HLYTwoWindowCover
noncomputable section

private theorem charge_disjoint_closed_balls
    {E X J : Type*} [MeasurableSpace E] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure E) (x : E → X) (hx : Measurable x)
    (D K : Set E) (hD : MeasurableSet D)
    (u : Set J) (hu : u.Countable) (z : J → X) (r : J → ℝ)
    (hDisj : u.PairwiseDisjoint (fun j => closedBall (z j) (r j)))
    (hK : ∀ j ∈ u, D ∩ x ⁻¹' closedBall (z j) (r j) ⊆ K)
    (G : J → ℝ≥0∞) (C : ℝ≥0∞)
    (hG : ∀ j ∈ u, G j ≤ C*μ (D ∩ x ⁻¹' closedBall (z j) (r j))) :
    (∑' j : u, G j.val) ≤ C*μ K := by
  letI : Countable u := hu.to_subtype
  let F (j : u) := D ∩ x ⁻¹' closedBall (z j.val) (r j.val)
  have hF : Pairwise (Disjoint on F) := by
    intro i j hij
    have hneq : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    apply Set.disjoint_left.2
    intro p hp hq
    exact Set.disjoint_left.mp (hDisj i.property j.property hneq) hp.2 hq.2
  have hFm (j : u) : MeasurableSet (F j) :=
    hD.inter (isClosed_closedBall.measurableSet.preimage hx)
  have hSub : (⋃ j : u, F j) ⊆ K :=
    iUnion_subset (fun j => hK _ j.property)
  calc
    _ ≤ ∑' j : u, C*μ (F j) :=
      ENNReal.tsum_le_tsum (fun j => hG j.val j.property)
    _ = C*∑' j : u, μ (F j) := ENNReal.tsum_mul_left
    _ = C*μ (⋃ j : u, F j) := by rw [measure_iUnion hF hFm]
    _ ≤ _ := mul_le_mul_left' (measure_mono hSub) C

/-- Deterministic two-window closed-ball charging. Mathlib's closed
Vitali lemma gives 4-enlargements of the selected original disks.
A fine original meeting a coarse 4-enlargement lies inside that
coarse ball's 6-enlargement. The remaining fine originals can only
charge coarse-bad parameter mass. Boundaries are retained. -/
theorem charged_two_window_closed_vitali
    {E X I J : Type*} [MeasurableSpace E] [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure E) (x : E → X) (hx : Measurable x)
    (D_c D_f G_c : Set E) (hDc : MeasurableSet D_c) (hDf : MeasurableSet D_f)
    (S : Set I) (T : Set J) (z_c : I → X) (z_f : J → X)
    (r_c : I → ℝ) (r_f : J → ℝ) (R_c R_f : ℝ)
    (hRc : ∀ i ∈ S, 0 < r_c i ∧ r_c i ≤ R_c)
    (hRf : ∀ j ∈ T, 0 < r_f j ∧ r_f j ≤ R_f)
    (hOrder : ∀ j ∈ T, ∀ i ∈ S, r_f j ≤ r_c i)
    (hGood : x '' G_c ⊆ ⋃ i ∈ S, closedBall (z_c i) (r_c i))
    (cost_c : I → ℝ≥0∞) (cost_f : J → ℝ≥0∞) (C_c C_f : ℝ≥0∞)
    (hCostc : ∀ i ∈ S,
      cost_c i ≤ C_c*μ (D_c ∩ x ⁻¹' closedBall (z_c i) (r_c i)))
    (hCostf : ∀ j ∈ T,
      cost_f j ≤ C_f*μ (D_f ∩ x ⁻¹' closedBall (z_f j) (r_f j))) :
    ∃ (U : Set I) (V : Set J), U ⊆ S ∧ V ⊆ T ∧ U.Countable ∧ V.Countable ∧
      (∀ i ∈ S, ∃ u ∈ U, closedBall (z_c i) (r_c i) ⊆ closedBall (z_c u) (4*r_c u)) ∧
      (∀ j ∈ T, closedBall (z_f j) (r_f j) ⊆
        (⋃ u ∈ U, closedBall (z_c u) (6*r_c u)) ∪
        (⋃ v ∈ V, closedBall (z_f v) (4*r_f v))) ∧
      (∑' i : U, cost_c i.val) ≤ C_c*μ D_c ∧
      (∑' j : V, cost_f j.val) ≤ C_f*μ (D_f \ G_c) := by
  classical
  let Bc (i : I) := closedBall (z_c i) (r_c i)
  let Qc (i : I) := closedBall (z_c i) (4*r_c i)
  let Bf (j : J) := closedBall (z_f j) (r_f j)
  obtain ⟨U,hUS,hUD,hUC⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S z_c r_c R_c
      (fun i hi => (hRc i hi).2) 4 (by norm_num)
  let T₀ : Set J := {j ∈ T | ∀ u ∈ U, Disjoint (Bf j) (Qc u)}
  obtain ⟨V,hVT₀,hVD,hVC⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall T₀ z_f r_f R_f
      (fun j hj => (hRf j hj.1).2) 4 (by norm_num)
  have hVT : V ⊆ T := fun j hj => (hVT₀ hj).1
  have hCountU : U.Countable := hUD.countable_of_nonempty_interior (fun u hu => by
    have hsub := interior_mono (Metric.ball_subset_closedBall (x:=z_c u) (ε:=r_c u))
    apply (Set.Nonempty.mono hsub)
    rw [Metric.isOpen_ball.interior_eq]
    exact ⟨z_c u,Metric.mem_ball_self (hRc u (hUS hu)).1⟩)
  have hCountV : V.Countable := hVD.countable_of_nonempty_interior (fun v hv => by
    have hsub := interior_mono (Metric.ball_subset_closedBall (x:=z_f v) (ε:=r_f v))
    apply (Set.Nonempty.mono hsub)
    rw [Metric.isOpen_ball.interior_eq]
    exact ⟨z_f v,Metric.mem_ball_self (hRf v (hVT hv)).1⟩)
  have hFineMiss (j : J) (hj : j ∈ V) : D_f ∩ x ⁻¹' Bf j ⊆ D_f \ G_c := by
    rintro t ⟨ht,hxt⟩
    refine ⟨ht,?_⟩
    intro htG
    have hXR : x t ∈ ⋃ i ∈ S, Bc i := hGood ⟨t,htG,rfl⟩
    rcases Set.mem_iUnion.mp hXR with ⟨i,hXR⟩
    rcases Set.mem_iUnion.mp hXR with ⟨hi,hxi⟩
    obtain ⟨u,hu,hIncl⟩ := hUC i hi
    exact Set.disjoint_left.mp ((hVT₀ hj).2 u hu) hxt (hIncl hxi)
  refine ⟨U,V,hUS,hVT,hCountU,hCountV,hUC,?_ ,?_ ,?_⟩
  · intro j hj
    by_cases hj₀ : j ∈ T₀
    · obtain ⟨v,hv,hSub⟩ := hVC j hj₀
      intro y hy
      exact Or.inr (Set.mem_iUnion.2 ⟨v,Set.mem_iUnion.2 ⟨hv,hSub hy⟩⟩)
    · have hNeg : ∃ u ∈ U, ¬ Disjoint (Bf j) (Qc u) := by
        by_contra hn
        apply hj₀
        refine ⟨hj, fun u hu => ?_⟩
        exact not_not.mp (fun hD => hn ⟨u,hu,hD⟩)
      obtain ⟨u,hu,hMeet⟩ := hNeg
      have hdist : dist (z_f j) (z_c u) ≤ r_f j+4*r_c u :=
        Metric.dist_le_add_of_nonempty_closedBall_inter_closedBall
          (not_disjoint_iff_nonempty_inter.mp hMeet)
      have hSub : Bf j ⊆ closedBall (z_c u) (6*r_c u) :=
        Metric.closedBall_subset_closedBall' (by linarith only [hdist,hOrder j hj u (hUS hu)])
      intro y hy
      exact Or.inl (Set.mem_iUnion.2 ⟨u,Set.mem_iUnion.2 ⟨hu,hSub hy⟩⟩)
  · exact charge_disjoint_closed_balls μ x hx D_c D_c hDc U hCountU z_c r_c hUD
      (fun _ _ => inter_subset_left) cost_c C_c (fun i hi => hCostc i (hUS hi))
  · exact charge_disjoint_closed_balls μ x hx D_f (D_f \ G_c) hDf V hCountV z_f r_f hVD
      hFineMiss cost_f C_f (fun j hj => hCostf j (hVT hj))

end
end HLYTwoWindowCover
end CriticalRange

#print axioms CriticalRange.HLYTwoWindowCover.charged_two_window_closed_vitali

open Set MeasureTheory Metric
open scoped BigOperators ENNReal

namespace CriticalRange
namespace HLYClosedWindowCharge
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coordinateClosedBox (N : ℕ) (u v : ℝ) : Set (E N) :=
  {t | ∀ c : Fin N, u ≤ t c ∧ t c ≤ v}

private theorem coordinateClosedBox_measurable (N : ℕ) (u v : ℝ) :
    MeasurableSet (coordinateClosedBox N u v) := by
  have he : coordinateClosedBox N u v = ⋂ c : Fin N, {t : E N | t c ∈ Set.Icc u v} := by
    ext t
    simp only [coordinateClosedBox, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Icc]
  rw [he]
  exact MeasurableSet.iInter (fun c =>
    measurableSet_Icc.preimage
      (PiLp.continuous_apply (2:ENNReal) (fun _ : Fin N => ℝ) c).measurable)

private theorem coordinateClosedBox_ball_collar {N : ℕ} {u v : ℝ} {t : E N}
    (ht : t ∈ coordinateClosedBox N u v) :
    ball t 1 ⊆ coordinateClosedBox N (u-1) (v+1) := by
  intro z hz c
  have hz' := PiLp.norm_apply_le (z-t) c
  rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hz'
  have h : |z c - t c| ≤ 1 := hz'.trans (Metric.mem_ball.mp hz).le
  exact ⟨by linarith only [(abs_le.mp h).1, (ht c).1],
    by linarith only [(abs_le.mp h).2, (ht c).2]⟩

def anchoredBoxHit {N d : ℕ} (f : E N → E d) (t : E N) (s : ℝ) : Set (E N) :=
  {z | ∀ c : Fin d, ‖f z c - f t c‖ ≤ s}

def originalClosedBoxMass {N d : ℕ} (f : E N → E d) (t : E N) (R s : ℝ) : ℝ :=
  ((volume : Measure (E N)).restrict (Metric.ball t R)).real (anchoredBoxHit f t s)

private theorem anchoredBoxHit_measurable {N d : ℕ} (f : E N → E d)
    (hf : Measurable f) (t : E N) (s : ℝ) :
    MeasurableSet (anchoredBoxHit f t s) := by
  let Q (c : Fin d) : Set (E N) := {z | ‖f z c - f t c‖ ≤ s}
  have hcoord (c : Fin d) : Measurable (fun z : E N => f z c - f t c) :=
    ((PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin d => ℝ) c).measurable.comp hf).sub
      measurable_const
  have hQ : ∀ c : Fin d, MeasurableSet (Q c) :=
    fun c => measurableSet_le (hcoord c).norm measurable_const
  have he : anchoredBoxHit f t s = ⋂ c, Q c := by
    ext z
    simp only [anchoredBoxHit, Set.mem_setOf_eq, Set.mem_iInter, Q]
  rw [he]
  exact MeasurableSet.iInter hQ

private theorem coordinate_distance_bound {n : ℕ} (x y : E n) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ c : Fin n, |x c-y c| ≤ s) :
    dist x y ≤ ((n:ℝ)+1)*s := by
  rw [← sq_le_sq₀ dist_nonneg (show 0 ≤ ((n:ℝ)+1)*s by positivity),
    EuclideanSpace.dist_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, s^2 := by
      apply Finset.sum_le_sum
      intro c _
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (h c) 2
    _ = (n:ℝ)*s^2 := by simp
    _ ≤ (((n:ℝ)+1)*s)^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [sq_nonneg (n:ℝ), (show (0:ℝ) ≤ n by positivity)]

def circumscribedRadius (d : ℕ) (r : ℝ) : ℝ := 3*((d:ℝ)+1)*r

/-- With the unchanged original-law aperture, a successful real box-hit
mass closes the preimage charge in the next parameter collar. This is
an inclusion of literal sets on the same path, not a distributional
replacement and not a charge from the finite grid. -/
theorem original_window_threshold_le_closed_preimage
    {N d : ℕ} (f : E N → E d) (hf : Measurable f) (t : E N)
    {u v R r m : ℝ} (ht : t ∈ coordinateClosedBox N u v)
    (hR : R ≤ 1) (hr : 0 ≤ r) (hm : m ≤ originalClosedBoxMass f t R (3*r)) :
    ENNReal.ofReal m ≤ (volume : Measure (E N))
      (coordinateClosedBox N (u-1) (v+1) ∩
        f ⁻¹' closedBall (f t) (circumscribedRadius d r)) := by
  let μ : Measure (E N) := volume
  let B := anchoredBoxHit f t (3*r)
  let V := μ (B ∩ Metric.ball t R)
  have hSub : B ∩ Metric.ball t R ⊆
      coordinateClosedBox N (u-1) (v+1) ∩
        f ⁻¹' closedBall (f t) (circumscribedRadius d r) := by
    intro z hz
    refine ⟨coordinateClosedBox_ball_collar ht (Metric.ball_subset_ball hR hz.2), ?_⟩
    change dist (f z) (f t) ≤ circumscribedRadius d r
    have hx := coordinate_distance_bound (f z) (f t) (show 0 ≤ 3*r by positivity)
      (fun c => by simpa only [Real.norm_eq_abs] using hz.1 c)
    exact hx.trans_eq (by unfold circumscribedRadius; ring)
  have hle : V ≤ μ (Metric.ball t R) := measure_mono inter_subset_right
  have hVfin : V ≠ ∞ := ne_top_of_le_ne_top measure_ball_ne_top hle
  have hMeas : MeasurableSet B := anchoredBoxHit_measurable f hf t (3*r)
  change m ≤ (μ.restrict (Metric.ball t R)).real B at hm
  rw [measureReal_restrict_apply hMeas] at hm
  have hM : m ≤ V.toReal := hm
  have hLower := ENNReal.ofReal_le_ofReal hM
  rw [ENNReal.ofReal_toReal hVfin] at hLower
  exact hLower.trans (measure_mono hSub)

def windowCandidate {N d : ℕ} {B : Type*} (f : E N → E d) (D : Set (E N))
    (R r m : B → ℝ) : Set (E N × B) :=
  {p | p.1 ∈ D ∧ m p.2 ≤ originalClosedBoxMass f p.1 (R p.2) (3*r p.2)}

def windowGood {N d : ℕ} {B : Type*} (f : E N → E d) (D : Set (E N))
    (R r m : B → ℝ) : Set (E N) :=
  {t | ∃ j : B, (t,j) ∈ windowCandidate f D R r m}

/-- Literal successful original-law windows give countable charged coarse
and fine balls. Coarse centers lie in the one-unit collar of the unit
cube. Fine original balls entirely outside the selected coarse
four-enlargements are charged only to the actual coarse-bad volume.
The remaining fine balls are absorbed in coarse six-enlargements.
The result covers every fine original ball, including its boundary;
one still needs the separate dyadic residual cover to cover the
entire image of the unit cube. -/
theorem original_two_window_charged_closed_ball_cover
    {N d : ℕ} {B C : Type*} (f : E N → E d) (hf : Measurable f)
    (Rc rc mc : B → ℝ) (Rf rf mf : C → ℝ)
    (bound : ℝ)
    (hRc : ∀ b, Rc b ≤ 1) (hRf : ∀ c, Rf c ≤ 1)
    (hrc : ∀ b, 0 < rc b ∧ rc b ≤ bound) (hrf : ∀ c, 0 < rf c ∧ rf c ≤ bound)
    (hOrder : ∀ c b, rf c ≤ rc b)
    (gc gf : ℝ → ℝ≥0∞) (Cc Cf : ℝ≥0∞)
    (hGc : ∀ b, gc (6*circumscribedRadius d (rc b)) ≤ Cc*ENNReal.ofReal (mc b))
    (hGf : ∀ c, gf (4*circumscribedRadius d (rf c)) ≤ Cf*ENNReal.ofReal (mf c)) :
    let S := windowCandidate f (coordinateClosedBox N (-1) 2) Rc rc mc
    let T := windowCandidate f (coordinateClosedBox N 0 1) Rf rf mf
    let G := windowGood f (coordinateClosedBox N (-1) 2) Rc rc mc
    let z_c := fun p : E N × B => f p.1
    let z_f := fun p : E N × C => f p.1
    let s_c := fun p : E N × B => circumscribedRadius d (rc p.2)
    let s_f := fun p : E N × C => circumscribedRadius d (rf p.2)
    ∃ (U : Set (E N × B)) (V : Set (E N × C)),
      U ⊆ S ∧ V ⊆ T ∧ U.Countable ∧ V.Countable ∧
      (∀ i ∈ S, ∃ u ∈ U, closedBall (z_c i) (s_c i) ⊆ closedBall (z_c u) (4*s_c u)) ∧
      (∀ j ∈ T, closedBall (z_f j) (s_f j) ⊆
        (⋃ u ∈ U, closedBall (z_c u) (6*s_c u)) ∪
        (⋃ v ∈ V, closedBall (z_f v) (4*s_f v))) ∧
      (∑' i : U, gc (6*s_c i.val)) ≤ Cc*(volume : Measure (E N)) (coordinateClosedBox N (-2) 3) ∧
      (∑' j : V, gf (4*s_f j.val)) ≤ Cf*(volume : Measure (E N)) (coordinateClosedBox N (-1) 2 \ G) := by
  classical
  intro S T G z_c z_f s_c s_f
  let μ : Measure (E N) := volume
  let V := coordinateClosedBox N (-1) 2
  let W := coordinateClosedBox N (-2) 3
  have hRpos (r : ℝ) (hr : 0 < r) : 0 < circumscribedRadius d r := by
    unfold circumscribedRadius
    positivity
  have hRmono {r s : ℝ} (h : r ≤ s) : circumscribedRadius d r ≤ circumscribedRadius d s :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have hC (p : E N × B) (_ : p ∈ S) : 0 < s_c p ∧ s_c p ≤ circumscribedRadius d bound :=
    ⟨hRpos _ (hrc p.2).1, hRmono (hrc p.2).2⟩
  have hF (p : E N × C) (_ : p ∈ T) : 0 < s_f p ∧ s_f p ≤ circumscribedRadius d bound :=
    ⟨hRpos _ (hrf p.2).1, hRmono (hrf p.2).2⟩
  have hRos (j : E N × C) (_ : j ∈ T) (i : E N × B) (_ : i ∈ S) : s_f j ≤ s_c i :=
    hRmono (hOrder j.2 i.2)
  have hG : f '' G ⊆ ⋃ p ∈ S, closedBall (z_c p) (s_c p) := by
    rintro _ ⟨t, h, rfl⟩
    change ∃ b : B, (t,b) ∈ S at h
    obtain ⟨b, hb⟩ := h
    exact Set.mem_iUnion.2 ⟨(t,b), Set.mem_iUnion.2 ⟨hb, Metric.mem_closedBall_self (hC (t,b) hb).1.le⟩⟩
  have hPriceC (p : E N × B) (hp : p ∈ S) :
      gc (6*s_c p) ≤ Cc*μ (W ∩ f ⁻¹' closedBall (z_c p) (s_c p)) := by
    change p.1 ∈ V ∧ mc p.2 ≤ originalClosedBoxMass f p.1 (Rc p.2) (3*rc p.2) at hp
    have hcharge := original_window_threshold_le_closed_preimage f hf p.1
      (u := -1) (v := 2) (R := Rc p.2) (r := rc p.2) (m := mc p.2)
      hp.1 (hRc p.2) (hrc p.2).1.le hp.2
    have hsame : ENNReal.ofReal (mc p.2) ≤ μ (W ∩ f ⁻¹' closedBall (z_c p) (s_c p)) := by
      norm_num [W, z_c, s_c, μ] at hcharge ⊢ <;> exact hcharge
    exact (hGc p.2).trans (mul_le_mul_left' hsame _)
  have hPriceF (p : E N × C) (hp : p ∈ T) :
      gf (4*s_f p) ≤ Cf*μ (V ∩ f ⁻¹' closedBall (z_f p) (s_f p)) := by
    change p.1 ∈ coordinateClosedBox N 0 1 ∧
      mf p.2 ≤ originalClosedBoxMass f p.1 (Rf p.2) (3*rf p.2) at hp
    have hcharge := original_window_threshold_le_closed_preimage f hf p.1
      (u := 0) (v := 1) (R := Rf p.2) (r := rf p.2) (m := mf p.2)
      hp.1 (hRf p.2) (hrf p.2).1.le hp.2
    have hsame : ENNReal.ofReal (mf p.2) ≤ μ (V ∩ f ⁻¹' closedBall (z_f p) (s_f p)) := by
      norm_num [V, z_f, s_f, μ] at hcharge ⊢ <;> exact hcharge
    exact (hGf p.2).trans (mul_le_mul_left' hsame _)
  exact HLYTwoWindowCover.charged_two_window_closed_vitali μ f hf W V G
    (coordinateClosedBox_measurable N (-2) 3) (coordinateClosedBox_measurable N (-1) 2)
    S T z_c z_f s_c s_f (circumscribedRadius d bound) (circumscribedRadius d bound)
    hC hF hRos hG (fun p => gc (6*s_c p)) (fun p => gf (4*s_f p))
    Cc Cf hPriceC hPriceF

end
end HLYClosedWindowCharge
end CriticalRange

#print axioms CriticalRange.HLYClosedWindowCharge.original_window_threshold_le_closed_preimage
#print axioms CriticalRange.HLYClosedWindowCharge.original_two_window_charged_closed_ball_cover

open Set MeasureTheory Metric Function
open scoped ENNReal BigOperators

namespace CriticalRange
namespace HLYClosedDyadicStage
noncomputable section

open HLYClosedWindowCharge

abbrev unitDyadicCellIndex (N j : ℕ) := Fin N → Fin (2^j)

def unitDyadicMesh (j : ℕ) : ℝ := 1/(2:ℝ)^j

def unitDyadicClosedCell {N j : ℕ} (i : unitDyadicCellIndex N j) : Set (E N) :=
  {t | ∀ c : Fin N, ((i c).val:ℝ)/(2:ℝ)^j ≤ t c ∧
    t c ≤ (((i c).val:ℝ)+1)/(2:ℝ)^j}

def unitDyadicHalfOpenCell {N j : ℕ} (i : unitDyadicCellIndex N j) : Set (E N) :=
  {t | ∀ c : Fin N, ((i c).val:ℝ)/(2:ℝ)^j < t c ∧
    t c ≤ (((i c).val:ℝ)+1)/(2:ℝ)^j}

def unitDyadicCellLeftCorner {N j : ℕ} (i : unitDyadicCellIndex N j) : E N :=
  WithLp.toLp 2 (fun c => ((i c).val:ℝ)/(2:ℝ)^j)

private theorem unitDyadicClosedCell_subset_cube {N j : ℕ} (i : unitDyadicCellIndex N j) :
    unitDyadicClosedCell i ⊆ coordinateClosedBox N 0 1 := by
  intro t ht c
  have hc : ((i c).val:ℝ)+1 ≤ (2:ℝ)^j := by
    exact_mod_cast (Nat.succ_le_of_lt (i c).isLt)
  exact ⟨(show 0 ≤ ((i c).val:ℝ)/(2:ℝ)^j by positivity).trans (ht c).1,
    (ht c).2.trans ((div_le_one (by positivity)).2 hc)⟩

private theorem halfOpenCell_subset_closed {N j : ℕ} (i : unitDyadicCellIndex N j) :
    unitDyadicHalfOpenCell i ⊆ unitDyadicClosedCell i :=
  fun _ ht c => ⟨(ht c).1.le, (ht c).2⟩

private theorem halfOpenCell_disjoint {N j : ℕ} :
    Pairwise (Disjoint on (unitDyadicHalfOpenCell (N := N) (j := j))) := by
  classical
  intro i k hik
  have h : ∃ c : Fin N, (i c).val ≠ (k c).val := by
    by_contra H
    apply hik
    funext c
    apply Fin.ext
    by_contra hc
    exact H ⟨c, hc⟩
  obtain ⟨c, hc⟩ := h
  apply Set.disjoint_left.2
  intro t ht₁ ht₂
  have hD : 0 < (2:ℝ)^j := by positivity
  rcases lt_or_gt_of_ne hc with hc | hc
  · have hcc : ((i c).val:ℝ)+1 ≤ ((k c).val:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hc)
    have hs := (ht₁ c).2.trans (div_le_div_of_nonneg_right hcc hD.le)
    exact not_lt_of_ge hs (ht₂ c).1
  · have hcc : ((k c).val:ℝ)+1 ≤ ((i c).val:ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hc)
    have hs := (ht₂ c).2.trans (div_le_div_of_nonneg_right hcc hD.le)
    exact not_lt_of_ge hs (ht₁ c).1

private theorem halfOpenCell_measurable_volume {N j : ℕ} (i : unitDyadicCellIndex N j) :
    MeasurableSet (unitDyadicHalfOpenCell i) ∧
    (volume : Measure (E N)) (unitDyadicHalfOpenCell i) =
      (ENNReal.ofReal (unitDyadicMesh j))^N := by
  let U : Set (Fin N → ℝ) := univ.pi fun c =>
    Ioc (((i c).val:ℝ)/(2:ℝ)^j) ((((i c).val:ℝ)+1)/(2:ℝ)^j)
  have hU : MeasurableSet U := MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)
  let f : E N → (Fin N → ℝ) := WithLp.ofLp
  have hf : MeasurePreserving f volume volume := PiLp.volume_preserving_ofLp (Fin N)
  have hEq : unitDyadicHalfOpenCell i = f ⁻¹' U := by
    ext t
    simp only [unitDyadicHalfOpenCell, Set.mem_setOf_eq, Set.mem_preimage, U,
      Set.mem_univ_pi, Set.mem_Ioc, f] <;> rfl
  have hOne (c : Fin N) :
      (volume : Measure ℝ) (Ioc (((i c).val:ℝ)/(2:ℝ)^j)
         ((((i c).val:ℝ)+1)/(2:ℝ)^j)) = ENNReal.ofReal (unitDyadicMesh j) := by
    rw [Real.volume_Ioc]
    congr 1
    unfold unitDyadicMesh
    ring
  refine ⟨hEq.symm ▸ hf.measurable hU, ?_⟩
  calc
    _ = (Measure.map f volume) U := by rw [hEq, Measure.map_apply hf.measurable hU]
    _ = (volume : Measure (Fin N → ℝ)) U := by rw [hf.map_eq]
    _ = _ := by
      unfold U
      simp only [volume_pi_pi, hOne, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem cube_covered_by_closed_cells (N j : ℕ) :
    coordinateClosedBox N 0 1 ⊆ ⋃ i : unitDyadicCellIndex N j, unitDyadicClosedCell i := by
  classical
  intro t ht
  have hJ : 0 < (2:ℝ)^j := by positivity
  have hJnat : 0 < (2:ℕ)^j := by positivity
  have hCell (c : Fin N) : ∃ i : Fin (2^j),
      ((i.val:ℝ)/(2:ℝ)^j) ≤ t c ∧ t c ≤ ((i.val:ℝ)+1)/(2:ℝ)^j := by
    have hLo : 0 ≤ t c*(2:ℝ)^j := mul_nonneg (ht c).1 hJ.le
    have hHi : t c*(2:ℝ)^j ≤ (2:ℝ)^j := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (ht c).2 hJ.le
    by_cases h : t c*(2:ℝ)^j < (2:ℝ)^j
    · let b := ⌊t c*(2:ℝ)^j⌋₊
      have hb : b < (2:ℕ)^j := by
        apply (Nat.floor_lt hLo).2
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      refine ⟨⟨b, hb⟩, (div_le_iff₀ hJ).2 (Nat.floor_le hLo), ?_⟩
      exact (le_div_iff₀ hJ).2 (Nat.lt_floor_add_one _).le
    · have he := hHi.antisymm (not_lt.mp h)
      let b := (2:ℕ)^j-1
      have hb : b < (2:ℕ)^j := Nat.sub_lt hJnat zero_lt_one
      refine ⟨⟨b, hb⟩, ?_, ?_⟩
      · apply (div_le_iff₀ hJ).2
        rw [he]
        exact_mod_cast (Nat.sub_le ((2:ℕ)^j) 1)
      · apply (le_div_iff₀ hJ).2
        rw [he]
        have hEq : b+1 = (2:ℕ)^j := Nat.sub_add_cancel (Nat.succ_le_of_lt hJnat)
        exact_mod_cast hEq.ge
  let i : unitDyadicCellIndex N j := fun c => Classical.choose (hCell c)
  exact Set.mem_iUnion.2 ⟨i, fun c => Classical.choose_spec (hCell c)⟩

private theorem unitDyadicCellLeftCorner_mem {N j : ℕ} (i : unitDyadicCellIndex N j) :
    unitDyadicCellLeftCorner i ∈ unitDyadicClosedCell i := by
  intro c
  refine ⟨le_rfl, ?_⟩
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (show 0 ≤ (2:ℝ)^j by positivity)

def unitDyadicResidual {N j : ℕ} (G : Set (E N)) : Set (unitDyadicCellIndex N j) :=
  {i | Disjoint (unitDyadicClosedCell i) G}

/-- Residual balls cover the images of the whole closed missed cells.
The half-open cells are used only to charge their full, disjoint
parameter volume, including at points shared by several closed cells. -/
theorem original_closed_residual_cells_charge
    {N j : ℕ} {X : Type*} [PseudoMetricSpace X]
    (x : E N → X) (G : Set (E N)) (ρ : ℝ)
    (hMod : ∀ i : unitDyadicCellIndex N j, ∀ s ∈ unitDyadicClosedCell i,
      ∀ t ∈ unitDyadicClosedCell i, dist (x s) (x t) ≤ ρ)
    (cost C : ℝ≥0∞) (hCost : cost ≤ C*(ENNReal.ofReal (unitDyadicMesh j))^N) :
    (∀ i : unitDyadicCellIndex N j, i ∈ unitDyadicResidual G →
        x '' unitDyadicClosedCell i ⊆ closedBall (x (unitDyadicCellLeftCorner i)) ρ) ∧
    (∑' _ : (unitDyadicResidual G : Set (unitDyadicCellIndex N j)), cost) ≤
      C*(volume : Measure (E N)) (coordinateClosedBox N 0 1 \ G) := by
  classical
  let S : Set (unitDyadicCellIndex N j) := unitDyadicResidual G
  let F (i : S) := unitDyadicHalfOpenCell i.val
  constructor
  · rintro i _ _ ⟨s, hs, rfl⟩
    exact Metric.mem_closedBall.2 (hMod i s hs (unitDyadicCellLeftCorner i)
      (unitDyadicCellLeftCorner_mem i))
  · change (∑' _ : S, cost) ≤ _
    have hFD : Pairwise (Disjoint on F) := by
      intro i k hik
      exact halfOpenCell_disjoint (fun he => hik (Subtype.ext he))
    have hFM (i : S) : MeasurableSet (F i) := (halfOpenCell_measurable_volume i.val).1
    have hSF : (⋃ i : S, F i) ⊆ coordinateClosedBox N 0 1 \ G := by
      apply iUnion_subset
      intro i t ht
      have hc := halfOpenCell_subset_closed i.val ht
      have hd : Disjoint (unitDyadicClosedCell i.val) G := i.property
      exact ⟨unitDyadicClosedCell_subset_cube i.val hc, fun hG => Set.disjoint_left.mp hd hc hG⟩
    calc
      _ ≤ ∑' i : S, C*(volume : Measure (E N)) (F i) :=
        ENNReal.tsum_le_tsum (fun i => by
          change cost ≤ C*(volume : Measure (E N)) (unitDyadicHalfOpenCell i.val)
          rw [(halfOpenCell_measurable_volume i.val).2]
          exact hCost)
      _ = C*(volume : Measure (E N)) (⋃ i : S, F i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hFD hFM]
      _ ≤ _ := mul_le_mul_left' (measure_mono hSF) C

/-- A literal full-image closed-ball row at one fixed dyadic level.
The coarse/fine windows are the original-law coordinate-mass ones.
The only remaining points are missed closed dyadic cells; their
image is charged by the exact fine-bad parameter volume. The cost
function is a function of closed-ball radius supplied by the caller;
for a Hausdorff gauge it is evaluated at the diameter bound 2r. -/
theorem original_two_window_residual_closed_cover
    {N d j : ℕ} {B C : Type} (f : E N → E d) (hf : Measurable f)
    (Rc rc mc : B → ℝ) (Rf rf mf : C → ℝ)
    (bound ρ : ℝ)
    (hRc : ∀ b, Rc b ≤ 1) (hRf : ∀ c, Rf c ≤ 1)
    (hrc : ∀ b, 0 < rc b ∧ rc b ≤ bound) (hrf : ∀ c, 0 < rf c ∧ rf c ≤ bound)
    (hOrder : ∀ c b, rf c ≤ rc b)
    (hρ₀ : 0 ≤ ρ) (hρBound : ρ ≤ circumscribedRadius d bound)
    (hρFine : ∀ c, ρ ≤ circumscribedRadius d (rf c))
    (hMod : ∀ i : unitDyadicCellIndex N j, ∀ s ∈ unitDyadicClosedCell i,
      ∀ t ∈ unitDyadicClosedCell i, dist (f s) (f t) ≤ ρ)
    (g : ℝ → ℝ≥0∞) (Cc Cf Cr : ℝ≥0∞)
    (hGc : ∀ b, g (6*circumscribedRadius d (rc b)) ≤ Cc*ENNReal.ofReal (mc b))
    (hGf : ∀ c, g (4*circumscribedRadius d (rf c)) ≤ Cf*ENNReal.ofReal (mf c))
    (hGr : g ρ ≤ Cr*(ENNReal.ofReal (unitDyadicMesh j))^N) :
    let Gc := windowGood f (coordinateClosedBox N (-1) 2) Rc rc mc
    let Gf := windowGood f (coordinateClosedBox N 0 1) Rf rf mf
    ∃ (L : Type) (_ : Countable L) (z : L → E d) (r : L → ℝ),
      (f '' coordinateClosedBox N 0 1 ⊆ ⋃ l, closedBall (z l) (r l)) ∧
      (∀ l, 0 ≤ r l) ∧
      (∀ l, ENNReal.ofReal (2*r l) ≤ ENNReal.ofReal (12*circumscribedRadius d bound)) ∧
      (∑' l, g (r l)) ≤
        Cc*(volume : Measure (E N)) (coordinateClosedBox N (-2) 3) +
        Cf*(volume : Measure (E N)) (coordinateClosedBox N (-1) 2 \ Gc) +
        Cr*(volume : Measure (E N)) (coordinateClosedBox N 0 1 \ Gf) := by
  classical
  intro Gc Gf
  let Q : Set (unitDyadicCellIndex N j) := unitDyadicResidual Gf
  obtain ⟨U, V, _, _, hUC, hVC, _, hCoverF, hSumC, hSumF⟩ :=
    original_two_window_charged_closed_ball_cover f hf Rc rc mc Rf rf mf
      bound hRc hRf hrc hrf hOrder g g Cc Cf hGc hGf
  obtain ⟨hResCover, hSumR⟩ := original_closed_residual_cells_charge f Gf ρ hMod
    (g ρ) Cr hGr
  letI : Countable U := hUC.to_subtype
  letI : Countable V := hVC.to_subtype
  let z : (U ⊕ V) ⊕ Q → E d := Sum.elim
    (Sum.elim (fun u => f u.val.1) (fun v => f v.val.1))
    (fun q => f (unitDyadicCellLeftCorner q.val))
  let r : (U ⊕ V) ⊕ Q → ℝ := Sum.elim
    (Sum.elim (fun u => 6*circumscribedRadius d (rc u.val.2))
      (fun v => 4*circumscribedRadius d (rf v.val.2))) (fun _ => ρ)
  refine ⟨(U ⊕ V) ⊕ Q, inferInstance, z, r, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cube_covered_by_closed_cells N j ht)
    by_cases hQ : i ∈ Q
    · exact Set.mem_iUnion.2 ⟨Sum.inr ⟨i, hQ⟩, hResCover i hQ ⟨t, hi, rfl⟩⟩
    · change ¬ Disjoint (unitDyadicClosedCell i) Gf at hQ
      obtain ⟨s, hs⟩ := not_disjoint_iff_nonempty_inter.mp hQ
      have hsCell : s ∈ unitDyadicClosedCell i := hs.1
      have hsg : s ∈ Gf := hs.2
      change ∃ b : C, (s,b) ∈ windowCandidate f (coordinateClosedBox N 0 1) Rf rf mf at hsg
      obtain ⟨b, hb⟩ := hsg
      have hBall : f t ∈ closedBall (f s) (circumscribedRadius d (rf b)) :=
        Metric.mem_closedBall.2 ((hMod i t hi s hsCell).trans (hρFine b))
      have hChosen :=
        (Set.mem_union (f t)
          (⋃ u ∈ U, closedBall (f u.1) (6*circumscribedRadius d (rc u.2)))
          (⋃ v ∈ V, closedBall (f v.1) (4*circumscribedRadius d (rf v.2)))).mp
          (hCoverF (s,b) hb hBall)
      rcases hChosen with hc | hfin
      · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hc
        obtain ⟨huU, htu⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.2 ⟨Sum.inl (Sum.inl ⟨u, huU⟩), htu⟩
      · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hfin
        obtain ⟨hvV, htv⟩ := Set.mem_iUnion.mp hv
        exact Set.mem_iUnion.2 ⟨Sum.inl (Sum.inr ⟨v, hvV⟩), htv⟩
  · intro l
    rcases l with (u | v) | q
    · change 0 ≤ 6*circumscribedRadius d (rc u.val.2)
      have hu := (hrc u.val.2).1
      unfold circumscribedRadius
      positivity
    · change 0 ≤ 4*circumscribedRadius d (rf v.val.2)
      have hv := (hrf v.val.2).1
      unfold circumscribedRadius
      positivity
    · exact hρ₀
  · intro l
    apply ENNReal.ofReal_le_ofReal
    have hR₀ : 0 ≤ circumscribedRadius d bound := hρ₀.trans hρBound
    have hMono {a b : ℝ} (h : a ≤ b) : circumscribedRadius d a ≤ circumscribedRadius d b :=
      mul_le_mul_of_nonneg_left h (by positivity)
    rcases l with (u | v) | q
    · change 2*(6*circumscribedRadius d (rc u.val.2)) ≤ 12*circumscribedRadius d bound
      linarith only [hMono (hrc u.val.2).2]
    · change 2*(4*circumscribedRadius d (rf v.val.2)) ≤ 12*circumscribedRadius d bound
      linarith only [hMono (hrf v.val.2).2, hR₀]
    · change 2*ρ ≤ 12*circumscribedRadius d bound
      linarith only [hρBound, hR₀]
  · change (∑' l : (U ⊕ V) ⊕ Q, g (r l)) ≤ _
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    change (∑' l : U ⊕ V, g (r (Sum.inl l))) + (∑' _ : Q, g ρ) ≤ _
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact add_le_add (add_le_add hSumC hSumF) hSumR

end
end HLYClosedDyadicStage
end CriticalRange

#print axioms CriticalRange.HLYClosedDyadicStage.original_closed_residual_cells_charge
#print axioms CriticalRange.HLYClosedDyadicStage.original_two_window_residual_closed_cover
