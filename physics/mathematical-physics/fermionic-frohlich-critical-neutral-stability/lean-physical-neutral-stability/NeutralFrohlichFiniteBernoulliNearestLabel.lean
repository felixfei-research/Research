import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
The literal independent fair anchor/probe coins used in §5.1 of the
fermionic neutral Fröhlich stability paper. We use the finite uniform mean
over all Bool label masks, prove the 1/2 and 1/4 constants by explicit
coordinate flips, and choose an actual closest-label witness via a finite
maximum of reciprocal squared distances. Collisions, continuous Hardy and
Lieb–Thirring inequalities, and Fock-space forms are outside this file.
-/

noncomputable section
open scoped BigOperators NNReal

namespace NeutralFrohlichSplit

def uniformMean {β : Type*} [Fintype β] (f : β → ℝ) : ℝ :=
  (∑ z, f z) / (Fintype.card β : ℝ)

theorem uniformMean_const {β : Type*} [Fintype β] [Nonempty β] (r : ℝ) :
    uniformMean (fun _ : β => r) = r := by
  have hC : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := β)).ne'
  simp only [uniformMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hC] <;> ring

theorem uniformMean_add {β : Type*} [Fintype β] (f g : β → ℝ) :
    uniformMean (fun z => f z + g z) = uniformMean f + uniformMean g := by
  simp only [uniformMean, Finset.sum_add_distrib, add_div]

theorem uniformMean_mul_right {β : Type*} [Fintype β] (f : β → ℝ) (r : ℝ) :
    uniformMean (fun z => f z * r) = uniformMean f * r := by
  simp only [uniformMean, ← Finset.sum_mul]
  ring

theorem uniformMean_mono {β : Type*} [Fintype β] {f g : β → ℝ} (h : ∀ z, f z ≤ g z) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z _ => h z)) (Nat.cast_nonneg _)

theorem uniformMean_finset_sum {α β : Type*} [Fintype β] (s : Finset α) (f : α → β → ℝ) :
    uniformMean (fun z => ∑ j ∈ s, f j z) = ∑ j ∈ s, uniformMean (f j) := by
  calc
    _ = (∑ j ∈ s, ∑ z, f j z) / (Fintype.card β : ℝ) := by
      unfold uniformMean
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [uniformMean, div_eq_mul_inv, Finset.sum_mul]

private theorem uniformMean_reindex {β : Type*} [Fintype β] (e : β ≃ β) (f : β → ℝ) :
    uniformMean (fun z => f (e z)) = uniformMean f :=
  congrArg (fun w : ℝ => w / (Fintype.card β : ℝ)) (e.sum_comp f)

abbrev Mask (ι : Type*) := ι → Bool

section FiniteLabels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def flipMask (i : ι) (σ : Mask ι) : Mask ι :=
  fun j => if j = i then !(σ j) else σ j

private def flipEquiv (i : ι) : Mask ι ≃ Mask ι where
  toFun := flipMask i
  invFun := flipMask i
  left_inv := by
    intro σ
    funext j
    by_cases h : j = i <;> simp [flipMask, h]
  right_inv := by
    intro σ
    funext j
    by_cases h : j = i <;> simp [flipMask, h]

def bitIndicator (i : ι) (v : Bool) (σ : Mask ι) : ℝ :=
  if σ i = v then 1 else 0

def pairIndicator (i j : ι) (σ : Mask ι) : ℝ :=
  if σ i = false ∧ σ j = true then 1 else 0

/-- Each exact bit of the independent finite label mask is fair. -/
theorem uniformMean_bitIndicator (i : ι) (v : Bool) : uniformMean (bitIndicator i v) = 1 / 2 := by
  letI : Nonempty (Mask ι) := ⟨fun _ => false⟩
  have hEq (σ : Mask ι) : bitIndicator i v σ + bitIndicator i v (flipMask i σ) = 1 := by
    cases v <;> cases h : σ i <;> simp [bitIndicator, flipMask, h]
  have hR : uniformMean (fun σ => bitIndicator i v (flipMask i σ)) =
      uniformMean (bitIndicator i v) := uniformMean_reindex (flipEquiv i) (bitIndicator i v)
  have h :
      uniformMean (fun σ => bitIndicator i v σ + bitIndicator i v (flipMask i σ)) = 1 :=
    (congrArg uniformMean (funext hEq)).trans (uniformMean_const 1)
  rw [uniformMean_add, hR] at h
  linarith

/-- The exact event “i is a probe and the chosen distinct j is an anchor”
has probability 1/4. This is an exact reindexing, not an independence
assumption or a bound on a particular configuration. -/
theorem uniformMean_pairIndicator (i j : ι) (hij : i ≠ j) :
    uniformMean (pairIndicator i j) = 1 / 4 := by
  letI : Nonempty (Mask ι) := ⟨fun _ => false⟩
  have hEq (σ : Mask ι) :
      pairIndicator i j σ + pairIndicator i j (flipMask i σ) +
        pairIndicator i j (flipMask j σ) + pairIndicator i j (flipMask i (flipMask j σ)) = 1 := by
    cases hi : σ i <;> cases hj : σ j <;>
      simp [pairIndicator, flipMask, hi, hj, hij, Ne.symm hij]
  have hI : uniformMean (fun σ => pairIndicator i j (flipMask i σ)) = uniformMean (pairIndicator i j) :=
    uniformMean_reindex (flipEquiv i) (pairIndicator i j)
  have hJ : uniformMean (fun σ => pairIndicator i j (flipMask j σ)) = uniformMean (pairIndicator i j) :=
    uniformMean_reindex (flipEquiv j) (pairIndicator i j)
  have hIJ : uniformMean (fun σ => pairIndicator i j (flipMask i (flipMask j σ))) =
      uniformMean (pairIndicator i j) :=
    uniformMean_reindex ((flipEquiv j).trans (flipEquiv i)) (pairIndicator i j)
  have h :
      uniformMean (fun σ => pairIndicator i j σ + pairIndicator i j (flipMask i σ) +
        pairIndicator i j (flipMask j σ) + pairIndicator i j (flipMask i (flipMask j σ))) = 1 :=
    (congrArg uniformMean (funext hEq)).trans (uniformMean_const 1)
  simp only [uniformMean_add, hI, hJ, hIJ] at h
  linarith

def anchorSet (σ : Mask ι) : Finset ι := Finset.univ.filter (fun i => σ i = true)

/-- For reciprocal squared distances, a finite maximum is the inverse square
of the nearest distinct label. The empty maximum is exactly zero, as in the
paper's infinite-distance convention for zero/one anchors. -/
def nearestPenalty (W : ι → ι → ℝ≥0) (S : Finset ι) (i : ι) : ℝ≥0 := (S.erase i).sup (W i)

def fullPenalty (W : ι → ι → ℝ≥0) (i : ι) : ℝ≥0 := nearestPenalty W Finset.univ i

def probeContribution (W : ι → ι → ℝ≥0) (i : ι) (σ : Mask ι) : ℝ :=
  if σ i = false then (nearestPenalty W (anchorSet σ) i : ℝ) else 0

def anchorContribution (W : ι → ι → ℝ≥0) (i : ι) (σ : Mask ι) : ℝ :=
  if σ i = true then (nearestPenalty W (anchorSet σ) i : ℝ) else 0

def probePenalty (W : ι → ι → ℝ≥0) (σ : Mask ι) : ℝ := ∑ i, probeContribution W i σ
def anchorPenalty (W : ι → ι → ℝ≥0) (σ : Mask ι) : ℝ := ∑ i, anchorContribution W i σ
def totalPenalty (W : ι → ι → ℝ≥0) : ℝ := ∑ i, (fullPenalty W i : ℝ)

theorem nearestPenalty_le_full (W : ι → ι → ℝ≥0) (S : Finset ι) (i : ι) :
    nearestPenalty W S i ≤ fullPenalty W i := by
  unfold nearestPenalty fullPenalty
  apply Finset.sup_le
  intro j hj
  exact Finset.le_sup (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩)

theorem uniformMean_probeContribution_ge_quarter (W : ι → ι → ℝ≥0) (i : ι) :
    (1 / 4 : ℝ) * (fullPenalty W i : ℝ) ≤ uniformMean (probeContribution W i) := by
  by_cases hs : (Finset.univ.erase i : Finset ι).Nonempty
  · obtain ⟨j, hj, hMax⟩ := Finset.exists_mem_eq_sup (Finset.univ.erase i) hs (W i)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hFull : fullPenalty W i = W i j := hMax
    have hPt (σ : Mask ι) : pairIndicator i j σ * (fullPenalty W i : ℝ) ≤ probeContribution W i σ := by
      by_cases hp : σ i = false ∧ σ j = true
      · have hmem : j ∈ (anchorSet σ).erase i :=
          Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩
        have hLe : W i j ≤ nearestPenalty W (anchorSet σ) i := Finset.le_sup hmem
        have hReal : (W i j : ℝ) ≤ (nearestPenalty W (anchorSet σ) i : ℝ) :=
          NNReal.coe_le_coe.mpr hLe
        simpa only [pairIndicator, if_pos hp, probeContribution, if_pos hp.1, one_mul, hFull] using hReal
      · rw [pairIndicator, if_neg hp, zero_mul, probeContribution]
        split_ifs <;> positivity
    have hav := uniformMean_mono hPt
    rw [uniformMean_mul_right, uniformMean_pairIndicator i j (Ne.symm hji)] at hav
    exact hav
  · have hEmpty : (Finset.univ.erase i : Finset ι) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hFull : fullPenalty W i = 0 := by simp [fullPenalty, nearestPenalty, hEmpty]
    have hPt (σ : Mask ι) : (0 : ℝ) ≤ probeContribution W i σ := by
      unfold probeContribution
      split_ifs <;> positivity
    have hav : uniformMean (fun _ : Mask ι => (0 : ℝ)) ≤ uniformMean (probeContribution W i) :=
      uniformMean_mono hPt
    simpa only [uniformMean, Finset.sum_const_zero, zero_div, hFull, NNReal.coe_zero, mul_zero] using hav

/-- The literal probe cost in the original paper has expected value at
least one quarter of the full nearest-label cost, pointwise in geometry. -/
theorem uniformMean_probePenalty_ge_quarter (W : ι → ι → ℝ≥0) :
    (1 / 4 : ℝ) * totalPenalty W ≤ uniformMean (probePenalty W) := by
  change (1 / 4 : ℝ) * (∑ i, (fullPenalty W i : ℝ)) ≤
    uniformMean (fun σ => ∑ i, probeContribution W i σ)
  rw [Finset.mul_sum, uniformMean_finset_sum]
  exact Finset.sum_le_sum (fun i _ => uniformMean_probeContribution_ge_quarter W i)

/-- The true internal anchor cost is bounded by one half of the full cost.
This uses the monotonicity of nearest label under restricting the anchors. -/
theorem uniformMean_anchorPenalty_le_half (W : ι → ι → ℝ≥0) :
    uniformMean (anchorPenalty W) ≤ (1 / 2 : ℝ) * totalPenalty W := by
  have hPt (σ : Mask ι) (i : ι) :
      anchorContribution W i σ ≤ bitIndicator i true σ * (fullPenalty W i : ℝ) := by
    by_cases h : σ i = true
    · simpa only [anchorContribution, bitIndicator, if_pos h, one_mul] using
        (NNReal.coe_le_coe.mpr (nearestPenalty_le_full W (anchorSet σ) i))
    · simp only [anchorContribution, bitIndicator, if_neg h, zero_mul, le_refl]
  calc
    _ ≤ uniformMean (fun σ : Mask ι => ∑ i, bitIndicator i true σ * (fullPenalty W i : ℝ)) :=
      uniformMean_mono (fun σ => Finset.sum_le_sum fun i _ => hPt σ i)
    _ = _ := by
      rw [uniformMean_finset_sum]
      simp only [uniformMean_mul_right, uniformMean_bitIndicator, totalPenalty, Finset.mul_sum]

def probeKinetic (T : ι → ℝ) (σ : Mask ι) : ℝ := ∑ i, bitIndicator i false σ * T i

/-- Each actual labelled kinetic term occurs with mean exactly 1/2. -/
theorem uniformMean_probeKinetic (T : ι → ℝ) :
    uniformMean (probeKinetic T) = (1 / 2 : ℝ) * ∑ i, T i := by
  unfold probeKinetic
  rw [uniformMean_finset_sum]
  simp only [uniformMean_mul_right, uniformMean_bitIndicator, Finset.mul_sum]

end FiniteLabels
end NeutralFrohlichSplit

#print axioms NeutralFrohlichSplit.uniformMean_pairIndicator
#print axioms NeutralFrohlichSplit.uniformMean_probePenalty_ge_quarter
#print axioms NeutralFrohlichSplit.uniformMean_anchorPenalty_le_half
