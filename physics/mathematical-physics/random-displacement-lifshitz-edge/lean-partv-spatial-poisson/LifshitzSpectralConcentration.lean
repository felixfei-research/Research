import LifshitzPhysicalPoisson
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators
namespace LifshitzEnergy

noncomputable def tailCoefficientMass (w : ℕ→ℕ→ℝ) (r i : ℕ) : ℝ :=
  1 - ∑ k∈Finset.range r,w i k

lemma spectral_budget_cut {w : ℕ→ℕ→ℝ} {lam A : ℕ→ℝ} {r : ℕ} {σ η : ℝ}
    (hn : 0<σ)
    (hcol : ∀ k<r,∑ i∈Finset.range r,w i k≤1)
    (hgap : ∀ k<r,σ≤lam r-lam k)
    (hform : ∀ i<r,
      (∑ k∈Finset.range r,lam k*w i k)+lam r*tailCoefficientMass w r i≤A i)
    (hComp : ∀ i<r,A i≤lam i+η) :
    σ*(∑ i∈Finset.range r,tailCoefficientMass w r i)≤(r:ℝ)*η := by
  let S := Finset.range r
  let q := fun k=>∑ i∈S,w i k
  have hc (k : ℕ) (hk : k∈S) : 0≤1-q k := sub_nonneg.mpr (hcol k (Finset.mem_range.mp hk))
  have hsum : (∑ i∈S,tailCoefficientMass w r i) = ∑ k∈S,(1-q k) := by
    simp only [tailCoefficientMass,S,q,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f:=w)]
  have hkey : σ*(∑ k∈S,(1-q k))≤∑ k∈S,((lam r-lam k)*(1-q k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk=>mul_le_mul_of_nonneg_right (hgap k (Finset.mem_range.mp hk)) (hc k hk))
  have hformSum := Finset.sum_le_sum (s:=S) (fun i hi=>hform i (Finset.mem_range.mp hi))
  have hUpper := Finset.sum_le_sum (s:=S) (fun i hi=>hComp i (Finset.mem_range.mp hi))
  have hFirst : (∑ i∈S,∑ k∈S,lam k*w i k)=∑ k∈S,lam k*q k := by
    rw [Finset.sum_comm]
    simp only [q,Finset.mul_sum]
  have hF : (∑ k∈S,lam k*q k)+lam r*(∑ k∈S,(1-q k))≤∑ i∈S,A i := by
    rw [Finset.sum_add_distrib,hFirst,←Finset.mul_sum,hsum] at hformSum
    exact hformSum
  have hT : (∑ k∈S,((lam r-lam k)*(1-q k))) =
      (∑ k∈S,lam k*q k)+lam r*(∑ k∈S,(1-q k))-(∑ k∈S,lam k) := by
    calc
      _ = ∑ k∈S,(lam k*q k+lam r*(1-q k)-lam k) := Finset.sum_congr rfl fun k _=>by ring
      _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hUpper
  change σ*(∑ i∈S,tailCoefficientMass w r i)≤(r:ℝ)*η
  rw [hsum]
  exact hkey.trans (hT.le.trans (by linarith))

/-- The exact spectral-gap-to-individual-mode estimate behind (21).
Only normalized rows, Bessel's column bounds, the spectral theorem lower
energy estimate above a cut, and the IMS energy comparison are inputs. -/
theorem actual_equation21_single_mode {w : ℕ→ℕ→ℝ} {lam A : ℕ→ℝ} {j : ℕ} {σ η : ℝ}
    (hσ : 0<σ)
    (hw : ∀ i k,0≤w i k)
    (hrows : ∀ r i,0≤tailCoefficientMass w r i)
    (hcols : ∀ k,∑ i∈Finset.range (j+1),w i k≤1)
    (hgap1 : ∀ k<j+1,σ≤lam (j+1)-lam k)
    (hgap0 : ∀ k<j,σ≤lam j-lam k)
    (hform : ∀ r∈({j,j+1}:Set ℕ),∀ i<r,
      (∑ k∈Finset.range r,lam k*w i k)+lam r*tailCoefficientMass w r i≤A i)
    (hComp : ∀ i<j+1,A i≤lam i+η) :
    1-(((j:ℝ)+1)+j)*η/σ ≤ w j j := by
  classical
  have hfull := spectral_budget_cut hσ (fun k _=>hcols k) hgap1
    (hform (j+1) (Or.inr rfl)) hComp
  have hprev := spectral_budget_cut hσ
    (fun k _=>(Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ j))
      (fun i _ _=>hw i k)).trans (hcols k)) hgap0 (hform j (Or.inl rfl))
      (fun i hi=>hComp i (Nat.lt.step hi))
  have hJ : tailCoefficientMass w (j+1) j≤(((j:ℝ)+1)*η)/σ := by
    apply (le_div_iff₀ hσ).2
    have hB := Finset.single_le_sum (f:=tailCoefficientMass w (j+1))
      (fun i _=>hrows _ _) (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have hM := mul_le_mul_of_nonneg_left hB hσ.le
    push_cast at hfull
    nlinarith only [hM,hfull]
  have hLow : (∑ k∈Finset.range j,w j k)≤((j:ℝ)*η)/σ := by
    have hpoint k : w j k≤1-∑ i∈Finset.range j,w i k := by
      have h := hcols k
      rw [Finset.sum_range_succ] at h
      linarith
    have hhh := Finset.sum_le_sum (s:=Finset.range j) (fun k _=>hpoint k)
    have hSwap : (∑ k∈Finset.range j,(1-∑ i∈Finset.range j,w i k)) =
        ∑ i∈Finset.range j,tailCoefficientMass w j i := by
      simp only [tailCoefficientMass,Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f:=w)]
    rw [hSwap] at hhh
    refine hhh.trans ((le_div_iff₀ hσ).2 ?_)
    nlinarith only [hprev]
  unfold tailCoefficientMass at hJ
  rw [Finset.sum_range_succ] at hJ
  rw [add_mul,add_div]
  linarith only [hJ,hLow]

end LifshitzEnergy
