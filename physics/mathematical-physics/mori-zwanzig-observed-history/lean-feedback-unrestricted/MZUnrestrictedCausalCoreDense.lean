import MZUnrestrictedCausalClosed

open MeasureTheory Set Filter
open scoped ENNReal Topology SchwartzMap ContDiff
noncomputable section
namespace MZFeedbackUnrestricted
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "L2" => MeasureTheory.Lp E 2 (volume : Measure ℝ)

def positiveCompactCore : Set L2 :=
  {f | ∃ s : 𝓢(ℝ,E), HasCompactSupport s ∧ (∀ t≤0,s t=0) ∧ s.toLp 2 volume = f}

def halfCutCenter (n : ℕ) : ℝ := (n:ℝ)+3
def halfCutGap (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem halfCutGap_pos (n : ℕ) : 0<halfCutGap n := by unfold halfCutGap; positivity
theorem halfCutGap_le (n : ℕ) : halfCutGap n≤1 := by
  unfold halfCutGap
  exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])

def halfCut (n : ℕ) : ContDiffBump (halfCutCenter n) :=
  ⟨halfCutCenter n-2*halfCutGap n,halfCutCenter n-halfCutGap n,
    by unfold halfCutCenter; linarith [Nat.cast_nonneg (α:=ℝ) n,halfCutGap_le n],
    by linarith [halfCutGap_pos n]⟩

theorem halfCut_zero (n : ℕ) (t : ℝ) (ht : t≤0) : halfCut n t=0 := by
  apply (halfCut n).zero_of_le_dist
  change halfCutCenter n-halfCutGap n ≤ dist t (halfCutCenter n)
  rw [Real.dist_eq,abs_of_nonpos (by unfold halfCutCenter; linarith [Nat.cast_nonneg (α:=ℝ) n])]
  linarith [halfCutGap_pos n]

theorem halfCut_eventually_one (t : ℝ) (ht : 0<t) : ∀ᶠ n : ℕ in atTop, halfCut n t=1 := by
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop t
  have hl : Tendsto halfCutGap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂ := hl.eventually (eventually_lt_nhds (show (0:ℝ)<t/2 by linarith))
  filter_upwards [h₁,h₂] with n hn hg
  apply (halfCut n).one_of_mem_closedBall
  change dist t (halfCutCenter n) ≤ halfCutCenter n-2*halfCutGap n
  rw [Real.dist_eq,abs_of_nonpos (by unfold halfCutCenter; linarith)]
  linarith

theorem restrict_schwartz_in_positive_closure (g : 𝓢(ℝ,E)) :
    restrictL2 (Ioi 0) measurableSet_Ioi (g.toLp 2 volume) ∈ closure (positiveCompactCore (E:=E)) := by
  let F := fun n (t : ℝ) => halfCut n t • g t
  let q := (Ioi (0:ℝ)).indicator (fun t => g t)
  have hq : MemLp q 2 volume := (g.memLp 2 volume).indicator measurableSet_Ioi
  have hF (n : ℕ) : MemLp (F n) 2 volume := by
    have hc : Continuous (F n) := (halfCut n).continuous.smul g.continuous
    apply (g.memLp 2 volume).of_le_mul (c:=1) hc.aestronglyMeasurable
    filter_upwards [] with x
    change ‖halfCut n x • g x‖≤(1:ℝ)*‖g x‖
    rw [norm_smul,Real.norm_of_nonneg (halfCut n).nonneg]
    exact mul_le_mul_of_nonneg_right (halfCut n).le_one (norm_nonneg _)
  have he (n : ℕ) : (hF n).toLp (F n) ∈ positiveCompactCore (E:=E) := by
    have hcomp : HasCompactSupport (F n) := (halfCut n).hasCompactSupport.smul_right
    have hd : ContDiff ℝ ∞ (F n) := (halfCut n).contDiff.smul g.smooth'
    refine ⟨hcomp.toSchwartzMap hd,hcomp,?_,rfl⟩
    intro t ht
    change halfCut n t • g t = 0
    rw [halfCut_zero n t ht,zero_smul]
  have hconv : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hq.toLp q)) := by
    apply lp_ae_dominated_sequence q F hq hF (fun x => 4*‖g x‖^2)
    · exact ((memLp_two_iff_integrable_sq_norm (g.memLp 2 volume).aestronglyMeasurable).mp
        (g.memLp 2 volume)).const_mul _
    · intro n
      filter_upwards [] with x
      have hf' : ‖F n x‖≤‖g x‖ := by
        change ‖halfCut n x • g x‖≤_
        rw [norm_smul,Real.norm_of_nonneg (halfCut n).nonneg]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (halfCut n).le_one (norm_nonneg (g x))
      have hq' : ‖q x‖≤‖g x‖ := by
        by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [q,hx]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hf' hq')) 2).trans_eq (by ring)
    · filter_upwards [] with x
      apply tendsto_const_nhds.congr'
      by_cases hx : 0<x
      · filter_upwards [halfCut_eventually_one x hx] with n hn
        change q x=F n x
        simp [q,F,indicator_of_mem (show x∈Ioi (0:ℝ) from hx),hn]
      · exact Filter.Eventually.of_forall fun n => by
          change q x=F n x
          simp [q,F,indicator_of_notMem (show x∉Ioi (0:ℝ) from hx),halfCut_zero n x (le_of_not_gt hx)]
  have hq' : hq.toLp q = restrictL2 (Ioi 0) measurableSet_Ioi (g.toLp 2 volume) := by
    apply Lp.ext
    filter_upwards [hq.coeFn_toLp, restrictL2_ae (Ioi 0) measurableSet_Ioi (g.toLp 2 volume),
      (g.memLp 2 (volume : Measure ℝ)).coeFn_toLp] with x h1 h2 he
    rw [h1,h2]
    change (g.toLp 2 volume) x = g x at he
    by_cases hx : x∈Ioi (0:ℝ) <;> simp [q,hx,he]
  rw [← hq']
  exact isClosed_closure.mem_of_tendsto hconv (Filter.Eventually.of_forall fun n => subset_closure (he n))

#print axioms restrict_schwartz_in_positive_closure
end MZFeedbackUnrestricted
