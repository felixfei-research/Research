import RubinsteinDukeExactSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

open Finset
open scoped BigOperators
namespace RubinsteinDuke

section OneMark
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sumSingle (g : MarkWeights ι) : MarkWeights ι :=
  fun S J => ∑ r ∈ J, g S {r}

omit [Fintype ι] in
theorem markedEdge_sumSingle (i j : ι) (g : MarkWeights ι) (S J : Finset ι) :
    markedEdge i j (sumSingle g) S J = ∑ r ∈ J, markedEdge i j g S {r} := by
  by_cases h : activeEdge i j S
  · simp only [markedEdge, if_pos h, transportWeights, sumSingle, Finset.sum_map,
      Finset.map_singleton, Finset.sum_sub_distrib]
  · simp [markedEdge,h]

omit [Fintype ι] in
theorem markedEnd_sumSingle_le (i : ι) (d : ℝ) (g : MarkWeights ι) (S J : Finset ι)
    (hJ : J ⊆ S) (hg : ∀ S r, r ∈ S → 0 ≤ g S {r}) :
    markedEnd d i (sumSingle g) S J ≤ ∑ r ∈ J, markedEnd d i g S {r} := by
  by_cases hs : i ∈ S
  · simp only [markedEnd, if_pos hs, killedDeathWeights, sumSingle, Finset.sum_sub_distrib,
      Finset.mem_singleton]
    by_cases hj : i ∈ J
    · rw [if_pos hj, zero_sub]
      have hn : 0 ≤ ∑ r ∈ J, if i = r then 0 else g (S.erase i) {r} := by
        apply Finset.sum_nonneg
        intro r hr
        split_ifs with he
        · exact le_rfl
        · exact hg _ _ (mem_erase.mpr ⟨Ne.symm he,hJ hr⟩)
      linarith
    · rw [if_neg hj]
      have he : (∑ r ∈ J, if i = r then 0 else g (S.erase i) {r}) =
          ∑ r ∈ J, g (S.erase i) {r} := by
        apply Finset.sum_congr rfl
        intro r hr
        have hn : i ≠ r := fun he => hj (he.symm ▸ hr)
        simp [hn]
      rw [he]
  · simp only [markedEnd, if_neg hs, birthWeights, sumSingle, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
theorem sumSingle_positive (g : MarkWeights ι) (S J : Finset ι)
    (hJ : J ⊆ S) (hJn : J.Nonempty) (hg : ∀ S r, r ∈ S → 0 < g S {r}) :
    0 < sumSingle g S J := by
  unfold sumSingle
  exact Finset.sum_pos (fun r hr => hg _ _ (hJ hr)) hJn

omit [Fintype ι] in
theorem markedEdge_monotone_at_contact (f g : MarkWeights ι) (S J : Finset ι)
    (hJ : J ⊆ S)
    (hle : ∀ T K, K ⊆ T → K.card = J.card → f T K ≤ g T K)
    (heq : f S J = g S J) (i j : ι) :
    markedEdge i j f S J ≤ markedEdge i j g S J := by
  by_cases h : activeEdge i j S
  · simp only [markedEdge, if_pos h, transportWeights, heq]
    exact sub_le_sub_right (hle _ _ (Finset.map_subset_map.mpr hJ) (by simp)) _
  · simp [markedEdge,h]

omit [Fintype ι] in
theorem markedEnd_monotone_at_contact (f g : MarkWeights ι) (S J : Finset ι)
    (hJ : J ⊆ S) (d : ℝ) (hd : 0 ≤ d)
    (hle : ∀ T K, K ⊆ T → K.card = J.card → f T K ≤ g T K)
    (heq : f S J = g S J) (i : ι) :
    markedEnd d i f S J ≤ markedEnd d i g S J := by
  by_cases hs : i ∈ S
  · simp only [markedEnd, if_pos hs, killedDeathWeights, heq]
    by_cases hj : i ∈ J
    · simp [hj]
    · simp only [if_neg hj]
      exact sub_le_sub_right (hle _ _ (fun r hr => mem_erase.mpr
        ⟨fun hh => hj (by simpa [hh] using hr), hJ hr⟩) rfl) _
  · simp only [markedEnd, if_neg hs, birthWeights, heq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (hle _ _ (fun r hr => mem_insert_of_mem (hJ hr)) rfl) _) (by positivity)

omit [Fintype ι] in
theorem markedEdge_scale (a : ℝ) (f : MarkWeights ι) (S J : Finset ι) (i j : ι) :
    markedEdge i j (fun S J => a * f S J) S J = a * markedEdge i j f S J := by
  by_cases h : activeEdge i j S
  · simp [markedEdge,h,transportWeights]
    ring
  · simp [markedEdge,h]

omit [Fintype ι] in
theorem markedEnd_scale (a : ℝ) (f : MarkWeights ι) (S J : Finset ι) (d : ℝ) (i : ι) :
    markedEnd d i (fun S J => a * f S J) S J = a * markedEnd d i f S J := by
  by_cases hs : i ∈ S <;> by_cases hj : i ∈ J <;>
    simp [markedEnd,hs,hj,killedDeathWeights,birthWeights] <;> ring

end OneMark

theorem actual_one_mark_generator_domination (n : ℕ) (d : ℝ)
    (g : MarkWeights (Fin (n + 1))) (S J : Finset (Fin (n + 1)))
    (hJ : J ⊆ S) (hg : ∀ S r, r ∈ S → 0 ≤ g S {r}) :
    markedKilledGenerator n d (sumSingle g) S J ≤
      ∑ r ∈ J, markedKilledGenerator n d g S {r} := by
  simp only [markedKilledGenerator, markedEdge_sumSingle, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact add_le_add (add_le_add le_rfl (markedEnd_sumSingle_le _ d g S J hJ hg))
    (markedEnd_sumSingle_le _ d g S J hJ hg)

theorem actual_marked_generator_monotone_at_contact (n : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (f g : MarkWeights (Fin (n + 1))) (S J : Finset (Fin (n + 1))) (hJ : J ⊆ S)
    (hle : ∀ T K, K ⊆ T → K.card = J.card → f T K ≤ g T K) (heq : f S J = g S J) :
    markedKilledGenerator n d f S J ≤ markedKilledGenerator n d g S J := by
  unfold markedKilledGenerator
  exact add_le_add
    (add_le_add (Finset.sum_le_sum (fun i _ => markedEdge_monotone_at_contact f g S J
      hJ hle heq i.castSucc i.succ)) (markedEnd_monotone_at_contact f g S J hJ d hd hle heq 0))
    (markedEnd_monotone_at_contact f g S J hJ d hd hle heq (Fin.last n))

theorem markedKilledGenerator_scale (n : ℕ) (d a : ℝ)
    (f : MarkWeights (Fin (n + 1))) (S J : Finset (Fin (n + 1))) :
    markedKilledGenerator n d (fun T K => a * f T K) S J =
      a * markedKilledGenerator n d f S J := by
  simp [markedKilledGenerator, markedEdge_scale, markedEnd_scale, Finset.mul_sum, mul_add]

theorem one_mark_positive_supersolution_lifts (n : ℕ) (d a : ℝ)
    (g : MarkWeights (Fin (n + 1)))
    (hg : ∀ S r, r ∈ S → 0 < g S {r})
    (hSuper : ∀ S r, r ∈ S →
      markedKilledGenerator n d g S {r} ≤ -a * g S {r})
    (S J : Finset (Fin (n + 1))) (hJ : J ⊆ S) :
    markedKilledGenerator n d (sumSingle g) S J ≤ -a * sumSingle g S J := by
  calc
    _ ≤ ∑ r ∈ J, markedKilledGenerator n d g S {r} :=
      actual_one_mark_generator_domination n d g S J hJ (fun S r hr => (hg S r hr).le)
    _ ≤ ∑ r ∈ J, -a * g S {r} := Finset.sum_le_sum (fun r hr => hSuper S r (hJ hr))
    _ = _ := by rw [← Finset.mul_sum, sumSingle]

abbrev ValidMarks (ι : Type*) [DecidableEq ι] (k : ℕ) :=
  {p : Finset ι × Finset ι // p.2 ⊆ p.1 ∧ p.2.card = k}

/-- A strictly positive one-mark supersolution bounds every actual occupied
positive-degree eigenvalue from below. This finite comparison is independent
of a uniform-in-length norm equivalence. -/
theorem actual_one_mark_supersolution_dominates_every_marked_eigenvalue
    (n k : ℕ) (hk : 0 < k) (d a b : ℝ) (hd : 0 ≤ d)
    (g f : MarkWeights (Fin (n + 1)))
    (hg : ∀ S r, r ∈ S → 0 < g S {r})
    (hSuper : ∀ S r, r ∈ S →
      markedKilledGenerator n d g S {r} ≤ -a * g S {r})
    (hf : ∀ S J, J ⊆ S → J.card = k →
      markedKilledGenerator n d f S J = -b * f S J)
    (hnz : ∃ S J, J ⊆ S ∧ J.card = k ∧ f S J ≠ 0) : a ≤ b := by
  classical
  let U := sumSingle g
  let r : ValidMarks (Fin (n + 1)) k → ℝ := fun p => |f p.val.1 p.val.2| / U p.val.1 p.val.2
  have hU (S J : Finset (Fin (n + 1))) (hJ : J ⊆ S) (hcard : J.card = k) :
      0 < U S J := sumSingle_positive g S J hJ (Finset.card_pos.mp (hcard ▸ hk)) hg
  obtain ⟨S₀,J₀,hJ₀,hc₀,hn₀⟩ := hnz
  let p₀ : ValidMarks (Fin (n + 1)) k := ⟨(S₀,J₀), hJ₀,hc₀⟩
  have hnr : (Finset.univ : Finset (ValidMarks (Fin (n + 1)) k)).Nonempty := ⟨p₀,mem_univ _⟩
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image Finset.univ r hnr
  let S := p.val.1
  let J := p.val.2
  have hJ : J ⊆ S := p.property.1
  have hc : J.card = k := p.property.2
  let R := r p
  have hR : 0 < R := by
    have hpos : 0 < r p₀ := div_pos (abs_pos.mpr hn₀) (hU S₀ J₀ hJ₀ hc₀)
    exact hpos.trans_le (hmax p₀ (mem_univ _))
  let e : ℝ := if 0 ≤ f S J then 1 else -1
  have hcontact : e * f S J = R * U S J := by
    have hAbs : e * f S J = |f S J| := by
      unfold e
      split_ifs with he
      · simp [abs_of_nonneg he]
      · simp [abs_of_neg (lt_of_not_ge he)]
    rw [hAbs]
    change |f S J| = (|f S J| / U S J) * U S J
    field_simp [(hU S J hJ hc).ne']
  have hle (T K : Finset (Fin (n + 1))) (hK : K ⊆ T) (hk' : K.card = J.card) :
      e * f T K ≤ R * U T K := by
    have hk'' : K.card = k := hk'.trans hc
    let q : ValidMarks (Fin (n + 1)) k := ⟨(T,K), hK,hk''⟩
    have hratio : r q ≤ R := hmax q (mem_univ _)
    have hUF := hU T K hK hk''
    have habs : |f T K| ≤ R * U T K := (div_le_iff₀ hUF).mp hratio
    have he : e * f T K ≤ |f T K| := by
      unfold e
      split_ifs <;> simp [le_abs_self, neg_le_abs]
    exact he.trans habs
  have hL := actual_marked_generator_monotone_at_contact n d hd
    (fun T K => e * f T K) (fun T K => R * U T K) S J hJ hle hcontact
  rw [markedKilledGenerator_scale, markedKilledGenerator_scale, hf S J hJ hc] at hL
  have hSuperU : markedKilledGenerator n d U S J ≤ -a * U S J :=
    one_mark_positive_supersolution_lifts n d a g hg hSuper S J hJ
  have hh := hL.trans (mul_le_mul_of_nonneg_left hSuperU hR.le)
  have hh' : -b * (R * U S J) ≤ -a * (R * U S J) := by
    calc
      _ = e * (-b * f S J) := by rw [← hcontact]; ring
      _ ≤ R * (-a * U S J) := hh
      _ = _ := by ring
  have hpos : 0 < R * U S J := mul_pos hR (hU S J hJ hc)
  exact neg_le_neg_iff.mp ((mul_le_mul_iff_left₀ hpos).mp hh')

end RubinsteinDuke

#print axioms RubinsteinDuke.actual_one_mark_generator_domination
#print axioms RubinsteinDuke.one_mark_positive_supersolution_lifts
#print axioms RubinsteinDuke.actual_one_mark_supersolution_dominates_every_marked_eigenvalue
