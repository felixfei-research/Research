import GibbsQuotientTriangle
open scoped BigOperators
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary
variable {k : ℕ}

noncomputable def pairOrbitTerm (a : ℕ→ℝ) (r : ℕ) : OrbitTerm where
  supp := {0,r}
  nonempty := ⟨0,by simp⟩
  value := fun x =>
    -(a r * GibbsFlip.spin (x ⟨0,by simp⟩) * GibbsFlip.spin (x ⟨r,by simp⟩))

theorem pairOrbitTerm_cap (a : ℕ→ℝ) (r : ℕ) : (pairOrbitTerm a r).cap≤|a r| := by
  classical
  unfold OrbitTerm.cap
  apply (Finset.sup'_le_iff _ _).mpr
  intro b _
  unfold pairOrbitTerm
  dsimp only
  rw [abs_neg,abs_mul,abs_mul]
  let i0 : ({0,r}:Finset ℕ) := ⟨0,Finset.mem_insert_self _ _⟩
  let ir : ({0,r}:Finset ℕ) := ⟨r,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  change |a r| * |GibbsFlip.spin (b i0)| * |GibbsFlip.spin (b ir)| ≤ _
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left
    (mul_le_mul (spin_abs_le_one (b i0)) (spin_abs_le_one (b ir)) (abs_nonneg _) zero_le_one)
    (abs_nonneg (a r))

theorem pairOrbitTerm_norm (a : ℕ→ℝ) (r : ℕ) : (pairOrbitTerm a r).normB≤2*|a r| := by
  unfold OrbitTerm.normB
  have hc : ((pairOrbitTerm a r).supp.card:ℝ)≤2 := by
    change ((({0,r}:Finset ℕ).card:ℝ))≤2
    have h : ({0,r}:Finset ℕ).card≤2 := (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast h
  exact mul_le_mul hc (pairOrbitTerm_cap a r) (OrbitTerm.cap_nonneg _) (by norm_num)

noncomputable def pairInteraction (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) : AbsInteraction where
  term := pairOrbitTerm a
  summable_norm := Summable.of_nonneg_of_le
    (fun r=>(pairOrbitTerm a r).normB_nonneg) (pairOrbitTerm_norm a) (ha.mul_left 2)

theorem pairInteraction_norm_bound (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|)) :
    (pairInteraction a ha).normB≤2*(∑' r,|a r|) := by
  rw [← tsum_mul_left]
  exact (pairInteraction a ha).summable_norm.tsum_le_tsum (pairOrbitTerm_norm a) (ha.mul_left 2)

theorem pairInteraction_density_explicit (a : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (x : Configuration) :
    (pairInteraction a ha).density x =
      ∑' r, -(a r * GibbsFlip.spin (x 0) * GibbsFlip.spin (x (r:ℤ))) := rfl

theorem finitePairInteraction_matches_block (a : Fin (k+1)→ℝ) :
    PhysicallyEquivalent (blockInteraction (finitePairPotential a))
      (pairInteraction (coeffExtend a) (coeffExtend_summable_abs a)) := by
  refine ⟨0,?_⟩
  intro ν _ _
  have he (x : Configuration) :
      (blockInteraction (finitePairPotential a)).density x =
        (pairInteraction (coeffExtend a) (coeffExtend_summable_abs a)).density x := by
    rw [blockInteraction_density,pairInteraction_density_explicit,
      tsum_eq_sum (s:=Finset.range (k+1)) (fun r hr=>by
        have h : ¬r<k+1 := by simpa using hr
        simp [coeffExtend,h]),← Fin.sum_univ_eq_sum_range]
    unfold finitePairPotential
    apply Finset.sum_congr rfl
    intro r _
    rw [coeffExtend_fin]
    unfold bond cut
    simp only [Fin.val_zero,Nat.cast_zero]
    ring
  have hh := integral_congr_ae (μ:=ν) (Eventually.of_forall he)
  rw [hh,sub_self]

theorem pairInteraction_density_add (a b : ℕ→ℝ) (ha : Summable (fun r=>|a r|))
    (hb : Summable (fun r=>|b r|)) (hab : Summable (fun r=>|a r+b r|)) (x : Configuration) :
    (pairInteraction (fun r=>a r+b r) hab).density x =
      (pairInteraction a ha).density x+(pairInteraction b hb).density x := by
  simp only [pairInteraction_density_explicit,add_mul,neg_add]
  exact ((pairInteraction a ha).summable_density x).tsum_add ((pairInteraction b hb).summable_density x)
#print axioms finitePairInteraction_matches_block
end GibbsFit.Binary

