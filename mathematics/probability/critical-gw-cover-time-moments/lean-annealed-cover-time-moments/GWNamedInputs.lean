import GWAnnealedClock

open scoped BigOperators ENNReal NNReal
open Finset SimpleGraph GWFringe MeasureTheory Set Filter Topology
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

theorem weighted_reward_le_unity {I : Type*} [Fintype I] (p : ℕ→ℝ≥0∞)
    (F : (I→ℕ)→ℝ≥0∞) (hF : ∀ x,F x≤1) :
    weighted p F ≤ weighted p (fun _ : I → ℕ =>1) :=
  ENNReal.tsum_le_tsum fun x=>mul_le_mul_left' (hF x) _

theorem balancedMass_lt_top (p : ℕ→ℝ≥0∞) (hp : ∑' j,p j=1) (k : ℕ) :
    balancedMass p k<⊤ := by
  unfold balancedMass
  apply (weighted_reward_le_unity p _ (fun x=>by unfold restrictWord; split <;> simp)).trans_lt
  rw [iid_weight_one p hp]
  exact ENNReal.one_lt_top

theorem tallReward_le_treeMass {n : ℕ} (p : ℕ→ℝ≥0∞) (r : ℕ) (m : Fin (n+1)) :
    rewardMass p (fun _=>tallReward r) m ≤ treeMass (n:=m.val) p := by
  unfold rewardMass treeMass weighted
  refine ENNReal.tsum_le_tsum fun x=>mul_le_mul_left' ?_ _
  unfold restrictWord tallReward
  split_ifs <;> norm_num
  split <;> norm_num

theorem tallReward_lt_top {n : ℕ} (p : ℕ→ℝ≥0∞) (hp : ∑' j,p j=1)
    (r : ℕ) (m : Fin (n+1)) : rewardMass p (fun _=>tallReward r) m<⊤ :=
  (tallReward_le_treeMass p r m).trans_lt ((treeMass_le_one p hp).trans_lt ENNReal.one_lt_top)

structure FringePrior (p : ℕ→ℝ≥0∞) (n : ℕ) (A B C : ℝ) : Prop where
  /-- Lattice local central limit ratio on an admissible conditioning size. -/
  ratio : ∀ m≤n+1, (balancedMass p (n+1-m)).toReal / (totalMass (n:=n) p).toReal ≤
    A*Real.sqrt (n+1:ℕ) / Real.sqrt ((n+1-m:ℕ)+1:ℝ)
  /-- Local CLT plus the checked cycle-lemma size conversion. -/
  size : ∀ k : ℕ, (treeMass (n:=k) p).toReal ≤ B/((k+1:ℕ)*Real.sqrt (k+1:ℕ))
  /-- Integrated finite-variance critical survival upper bound, before conditioning. -/
  survival : ∀ r : ℕ, 1≤r →
    (∑ m : Fin (n+1), (rewardMass p (fun _=>tallReward r) m).toReal)≤C/r

theorem actual_tall_of_prior {n : ℕ} (p : ℕ→ℝ≥0∞)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (A B C : ℝ) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (h : FringePrior p n A B C) :
    ∀ r : ℕ, 1≤r → r*r≤n+1 →
      (∫⁻ x, ((wordTall x r).card:ℝ≥0∞) ∂treeLaw (n:=n) p) ≤
        ENNReal.ofReal ((2*A*C+16*A*B)*(n+1:ℕ)/r) := by
  intro r hr hrn
  refine expected_tall_actual p hp hn hr hrn (tallReward_lt_top p hp r)
    (balancedMass_lt_top p hp) hA hB hC h.ratio ?_ (h.survival r hr)
  intro m
  exact (ENNReal.toReal_mono ((treeMass_le_one p hp).trans_lt ENNReal.one_lt_top).ne
    (tallReward_le_treeMass p r m)).trans (h.size m.val)

def namedGFF {n : ℕ} (A : Word n→ℝ) (x : Word n) : ℝ :=
  if GoodWord x ∧ n≠0 then A x else 0

theorem named_dudley_extend {n : ℕ} (A : Word n→ℝ) (b : ℝ) (hb : 0≤b)
    (h : ∀ x : Word n, GoodWord x → n≠0 →
      A x ≤ b*(∫ u in (0:ℝ)..Real.sqrt (normalizedDiameter x),entropyIntegrand (continuousCover x) u)) :
    ∀ x, namedGFF A x ≤ b*(∫ u in (0:ℝ)..Real.sqrt (normalizedDiameter x),entropyIntegrand (continuousCover x) u) := by
  intro x
  unfold namedGFF
  split
  · rename_i h'
    exact h x h'.1 h'.2
  · exact mul_nonneg hb (intervalIntegral.integral_nonneg_of_forall
      (Real.sqrt_nonneg _) (fun _=>Real.sqrt_nonneg _))

theorem named_dlp_extend {n : ℕ} (A : Word n→ℝ) (d : ℝ)
    (h : ∀ x : Word n, GoodWord x → n≠0 →
      worstCoverMean x≤ENNReal.ofReal (normalizedStepScale n*(d*A x^2))) :
    ∀ x,worstCoverMean x≤ENNReal.ofReal (normalizedStepScale n*(d*namedGFF A x^2)) := by
  intro x
  unfold namedGFF
  split
  · rename_i h'
    exact h x h'.1 h'.2
  · rename_i hg
    simp [worstCoverMean,hg]

theorem graph_diameter_le_height {n : ℕ} (x : Word n) (hg : GoodWord x) :
    ((Finset.univ : Finset (Fin (n+1)×Fin (n+1))).sup fun z=>(wordGraph x).dist z.1 z.2)
      ≤ 2*wordHeight x 0 := by
  apply Finset.sup_le
  rintro ⟨u,v⟩ _
  obtain ⟨k,w⟩ := root_downPath x hg u
  obtain ⟨l,w'⟩ := root_downPath x hg v
  have hu := w.dist_le.trans (downPath_height_le w)
  have hv := w'.dist_le.trans (downPath_height_le w')
  have hw := (wordGraph_connected x hg).dist_triangle (u:=u) (v:=0) (w:=v)
  rw [SimpleGraph.dist_comm (u:=u) (v:=0)] at hw
  change (wordGraph x).dist u v ≤ _
  omega

theorem normalized_height_controls_diameter {n : ℕ} (x : Word n) (hg : GoodWord x) (q : ℕ) :
    (normalizedDiameter x)^q ≤ 1+2^q*((wordHeight x 0:ℝ)/Real.sqrt (n+1:ℕ))^q := by
  let H := (wordHeight x 0:ℝ)/Real.sqrt (n+1:ℕ)
  have hp : 0<Real.sqrt (n+1:ℕ) := Real.sqrt_pos.mpr (by positivity)
  have hH : 0≤H := div_nonneg (by positivity) hp.le
  have hf : (normalizedDiameter x)^q≤(max 1 (2*H))^q := by
    unfold normalizedDiameter
    apply pow_le_pow_left₀ ((show (0:ℝ)≤1 by norm_num).trans (le_max_left _ _))
    apply max_le_max le_rfl
    have hh : (((Finset.univ : Finset (Fin (n+1)×Fin (n+1))).sup (fun z=>(wordGraph x).dist z.1 z.2) : ℕ):ℝ)
        ≤ 2*(wordHeight x 0:ℝ) := by exact_mod_cast graph_diameter_le_height x hg
    exact (div_le_div_of_nonneg_right hh hp.le).trans_eq (by dsimp [H] <;> ring)
  refine hf.trans ?_
  by_cases he : 2*H≤1
  · rw [max_eq_left he,one_pow]
    have h0 : 0≤2^q*H^q := by positivity
    exact le_add_of_nonneg_right h0
  · rw [max_eq_right (le_of_not_ge he),mul_pow]
    exact le_add_of_nonneg_left (by norm_num)

theorem actual_diameter_moment {n : ℕ} (p : ℕ→ℝ≥0∞)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (q : ℕ) (H : ℝ≥0∞)
    (h : (∫⁻ x : Word n,ENNReal.ofReal (((wordHeight x 0:ℝ)/Real.sqrt (n+1:ℕ))^q) ∂treeLaw p)≤H) :
    (∫⁻ x : Word n,ENNReal.ofReal ((normalizedDiameter x)^q) ∂treeLaw p)≤1+2^q*H := by
  letI := treeLaw_isProbability p hp hn
  have he : ∀ᵐ x : Word n ∂treeLaw p, ENNReal.ofReal (normalizedDiameter x^q) ≤
      1+2^q*ENNReal.ofReal (((wordHeight x 0:ℝ)/Real.sqrt (n+1:ℕ))^q) := by
    filter_upwards [treeLaw_ae_good (n:=n) p] with x hx
    have hh := ENNReal.ofReal_le_ofReal (normalized_height_controls_diameter x hx.2 q)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity : (0:ℝ)≤2^q),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)] at hh
    simpa using hh
  refine (lintegral_mono_ae he).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_one,measure_univ,
    lintegral_const_mul'' _ (measurable_of_countable _).aemeasurable]
  exact add_le_add_left (mul_le_mul_left' h _) _

#print axioms actual_tall_of_prior
#print axioms actual_diameter_moment
end GWCover
