import GibbsCanonicalBlock
open scoped BigOperators ENNReal
open Set Filter MeasureTheory Function
namespace GibbsFit.Binary

theorem canonicalSupport_le {R : ℕ} {S : Finset ℕ}
    (hS : S ∈ canonicalRangeSupports R) (j : canonicalSupport S) : j.val≤R := by
  have hJ := j.property
  simp only [canonicalSupport,Finset.mem_insert,Finset.mem_image] at hJ
  obtain h | ⟨i,hi,he⟩ := hJ
  · omega
  · have hsub : S ⊆ Finset.range R := Finset.mem_powerset.mp hS
    have hiR := Finset.mem_range.mp (hsub hi)
    omega

def embeddedBlock (m : ℕ) (b : Block m) : Configuration :=
  fun z => if h : 0≤z ∧ z≤(m:ℤ) then b ⟨z.toNat,by omega⟩ else false

theorem cut_embeddedBlock (m : ℕ) (b : Block m) : cut (m+1) (embeddedBlock m b)=b := by
  funext j
  simp [cut,embeddedBlock,show (j.val:ℤ)≤(m:ℤ) by have h:=j.isLt; omega]

noncomputable def canonicalFiniteEval (m : ℕ) : CanonicalB1 →ₗ[ℝ] (Block m→ℝ) where
  toFun D := fun b => ∑ S ∈ canonicalRangeSupports m,
    D S (fun j=>embeddedBlock m b (j.val:ℤ))/(canonicalSupport S).card
  map_add' D E := by
    funext b
    change (∑ S ∈ canonicalRangeSupports m,
      (D S (fun j=>embeddedBlock m b (j.val:ℤ))+E S (fun j=>embeddedBlock m b (j.val:ℤ)))/
        (canonicalSupport S).card) = _
    simp [add_div,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' c D := by
    funext b
    change (∑ S ∈ canonicalRangeSupports m,
      (c*D S (fun j=>embeddedBlock m b (j.val:ℤ)))/(canonicalSupport S).card) = _
    simp [mul_div_assoc,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]

theorem canonicalFiniteEval_density (m : ℕ) (D : CanonicalB1) (hD : D∈canonicalRangeSpace m)
    (x : Configuration) :
    (canonicalB1_to_interaction D).density x=canonicalFiniteEval m D (cut (m+1) x) := by
  rw [canonicalInteraction_density_tsum,
    tsum_eq_sum (s:=canonicalRangeSupports m) (fun S hS => by
      rw [(canonicalRangeSpace_iff m D).mp hD S hS]
      simp)]
  apply Finset.sum_congr rfl
  intro S hS
  congr 2
  apply congrArg (D S)
  funext j
  have hj := canonicalSupport_le hS j
  simp [embeddedBlock,cut,show (j.val:ℤ)≤(m:ℤ) by exact_mod_cast hj]

theorem canonicalFiniteEval_on_block (m : ℕ) (f : Block m→ℝ) :
    canonicalFiniteEval m (canonicalBlockInteraction m f)=f := by
  funext b
  have h := canonicalFiniteEval_density m _ (canonicalBlockInteraction_in_range f) (embeddedBlock m b)
  rw [canonicalBlockInteraction_density,cut_embeddedBlock] at h
  exact h.symm

theorem canonicalFiniteEval_width_lift {R m : ℕ} (h : R≤m) (D : CanonicalB1)
    (hD : D∈canonicalRangeSpace R) :
    canonicalFiniteEval m D = liftBlock h (canonicalFiniteEval R D) := by
  funext b
  have h₁ := canonicalFiniteEval_density m D (canonicalRangeSpace_mono h hD) (embeddedBlock m b)
  have h₂ := canonicalFiniteEval_density R D hD (embeddedBlock m b)
  rw [cut_embeddedBlock] at h₁
  rw [← prefix_cut_identity h,cut_embeddedBlock] at h₂
  exact h₁.symm.trans h₂

theorem canonicalFiniteEval_range_exact {R m : ℕ} (h : R≤m) :
    (canonicalRangeSpace R).map (canonicalFiniteEval m) =
      (⊤ : Submodule ℝ (Block R→ℝ)).map (liftBlockLM h) := by
  ext f
  constructor
  · rintro ⟨D,hD,rfl⟩
    exact ⟨canonicalFiniteEval R D,Submodule.mem_top,(canonicalFiniteEval_width_lift h D hD).symm⟩
  · rintro ⟨g,hg,rfl⟩
    refine ⟨canonicalBlockInteraction R g,canonicalBlockInteraction_in_range g,?_⟩
    rw [canonicalFiniteEval_width_lift h _ (canonicalBlockInteraction_in_range g),
      canonicalFiniteEval_on_block]
    rfl
#print axioms canonicalFiniteEval_range_exact
end GibbsFit.Binary

