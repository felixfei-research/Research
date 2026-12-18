import GWFringeTallLaw

open scoped BigOperators ENNReal
open Finset SimpleGraph GWFringe MeasureTheory Set
noncomputable section
namespace GWCover
attribute [local instance] Classical.propDecidable

abbrev Word (n : ℕ) := Fin (n+1)→ℕ

def treeLaw {n : ℕ} (p : ℕ→ℝ≥0∞) : Measure (Word n) :=
  Measure.sum fun x=>treeSampleWeight p x • Measure.dirac x

theorem treeLaw_lintegral {n : ℕ} (p : ℕ→ℝ≥0∞) (F : Word n→ℝ≥0∞) :
    (∫⁻ x,F x ∂treeLaw p) = ∑' x,treeSampleWeight p x * F x := by
  unfold treeLaw
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]

theorem treeLaw_isProbability {n : ℕ} (p : ℕ→ℝ≥0∞) (hp : ∑' j,p j=1)
    (hn : totalMass (n:=n) p≠0) : IsProbabilityMeasure (treeLaw (n:=n) p) := by
  constructor
  rw [←lintegral_one,treeLaw_lintegral]
  simp only [mul_one]
  exact conditioned_tree_normalized p hp hn

theorem treeLaw_ae_good {n : ℕ} (p : ℕ→ℝ≥0∞) :
    ∀ᵐ x ∂treeLaw (n:=n) p, Total x ∧ GoodWord x := by
  rw [ae_iff]
  unfold treeLaw
  rw [Measure.sum_apply_of_countable]
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  by_cases hx : Total x ∧ GoodWord x
  · rw [Measure.smul_apply,Measure.dirac_apply]; simp [hx]
  · simp [treeSampleWeight,restrictWord,hx]

theorem wordCoverNumber_le_size {n : ℕ} (x : Word n) (s : ℕ) : wordCoverNumber x s≤n+1 := by
  classical
  unfold wordCoverNumber FringePruning.coverNumber
  have he : ∃ S : Finset (Fin (n+1)),S.card=n+1 ∧
      ∀ v,∃ c∈S,(wordGraph x).dist c v≤s :=
    ⟨Finset.univ,by simp,fun v=>⟨v,Finset.mem_univ _,by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩⟩
  exact @Nat.find_min' _ (fun _=>Classical.propDecidable _) (wordCoverExists x s) _ he

theorem wordCoverNumber_antitone {n : ℕ} (x : Word n) : Antitone (wordCoverNumber x) := by
  classical
  intro s t h
  obtain ⟨S,hS,hCov⟩ := @Nat.find_spec _ (fun _=>Classical.propDecidable _) (wordCoverExists x s)
  unfold wordCoverNumber FringePruning.coverNumber
  exact @Nat.find_min' _ (fun _=>Classical.propDecidable _) (wordCoverExists x t) _
    ⟨S,hS,fun v=>by obtain ⟨c,hc,hcv⟩ := hCov v; exact ⟨c,hc,hcv.trans h⟩⟩

theorem expected_tall_actual {n r : ℕ} (p : ℕ→ℝ≥0∞)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0)
    (hr : 1≤r) (hrn : r*r≤n+1)
    (hf : ∀ m : Fin (n+1),rewardMass p (fun _=>tallReward r) m < ⊤)
    (hb : ∀ k,balancedMass p k<⊤)
    {A B C : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hRatio : ∀ m≤n+1, (balancedMass p (n+1-m)).toReal / (totalMass (n:=n) p).toReal ≤
      A*Real.sqrt (n+1:ℕ) / Real.sqrt ((n+1-m:ℕ)+1:ℝ))
    (hSize : ∀ m : Fin (n+1), (rewardMass p (fun _=>tallReward r) m).toReal
      ≤ B/((m.val+1:ℕ)*Real.sqrt (m.val+1:ℕ)))
    (hSurv : (∑ m : Fin (n+1), (rewardMass p (fun _=>tallReward r) m).toReal)≤C/r) :
    (∫⁻ x, ((wordTall x r).card:ℝ≥0∞) ∂treeLaw (n:=n) p) ≤
      ENNReal.ofReal ((2*A*C+16*A*B)*(n+1:ℕ)/r) := by
  letI := treeLaw_isProbability p hp hn
  have hfin : (∫⁻ x, ((wordTall x r).card:ℝ≥0∞) ∂treeLaw (n:=n) p) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n+1))
    calc
      _ ≤ ∫⁻ _ : Word n, ((n+1:ℕ):ℝ≥0∞) ∂treeLaw (n:=n) p :=
        lintegral_mono fun x=>by exact_mod_cast ((Finset.card_le_univ (wordTall x r)).trans_eq (by simp))
      _ = _ := by simp
  apply (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).mpr
  rw [treeLaw_lintegral,actual_tall_expectation]
  exact conditioned_word_fringe_growth p (fun _=>tallReward r) hr hrn hf hb hA hB hC hRatio hSize hSurv

theorem expected_cover_from_tall {n r : ℕ} (p : ℕ→ℝ≥0∞) (hr : 0<r)
    {Z : ℝ≥0∞} (hZ : ∫⁻ x, ((wordTall x r).card:ℝ≥0∞) ∂treeLaw (n:=n) p ≤ Z)
    (hp : ∑' j,p j=1) (hn : totalMass (n:=n) p≠0) :
    (∫⁻ x, (wordCoverNumber x (2*r):ℝ≥0∞) ∂treeLaw (n:=n) p) ≤
      1 + 2*Z/r := by
  letI := treeLaw_isProbability p hp hn
  let μ := treeLaw (n:=n) p
  have hrc : (r:ℝ≥0∞)≠0 := by exact_mod_cast hr.ne'
  have hpoint : ∀ᵐ x∂μ, (wordCoverNumber x (2*r):ℝ≥0∞) ≤ 1 + 2*(wordTall x r).card/r := by
    filter_upwards [treeLaw_ae_good (n:=n) p] with x hx
    have he : (r:ℝ≥0∞)*wordCoverNumber x (2*r)≤ r+2*(wordTall x r).card := by
      exact_mod_cast word_cover_pruning x hx.2 r hr
    have hE : (wordCoverNumber x (2*r):ℝ≥0∞) ≤
        ((r:ℝ≥0∞)+2*(wordTall x r).card)/r :=
      (ENNReal.le_div_iff_mul_le (Or.inl hrc) (Or.inl (ENNReal.natCast_ne_top r))).mpr
        (by rwa [mul_comm])
    rwa [ENNReal.add_div,ENNReal.div_self hrc (ENNReal.natCast_ne_top r)] at hE
  calc
    _ ≤ ∫⁻ x : Word n, 1 + 2*((wordTall x r).card:ℝ≥0∞)/r ∂μ := lintegral_mono_ae hpoint
    _ = 1+2*(∫⁻ x : Word n, ((wordTall x r).card:ℝ≥0∞) ∂μ)/r := by
      have hmeas : Measurable (fun x : Word n=>((wordTall x r).card:ℝ≥0∞)) :=
        measurable_of_countable _
      simp_rw [div_eq_mul_inv]
      rw [lintegral_add_left measurable_const,lintegral_const, measure_univ,mul_one,
        lintegral_mul_const'' _ (measurable_const.mul hmeas).aemeasurable,
        lintegral_const_mul'' _ hmeas.aemeasurable]
    _ ≤ _ := by gcongr

#print axioms expected_tall_actual
#print axioms expected_cover_from_tall
end GWCover
