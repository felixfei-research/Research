import XYActualNear
open Finset
noncomputable section
namespace MarginalXY

def farBonds {n : ℕ} (G : Geometry n) (x : Fin n) :=
  (bonds n).filter fun p => shellL G x p+2 ≤ shellR G x p

def shellGap {n : ℕ} (G : Geometry n) (x : Fin n) (p : Fin n × Fin n) :=
  shellR G x p-shellL G x p

lemma sum_Icc_band (f : ℕ → ℝ) (j d : ℕ) :
    (∑ i ∈ Icc j (j+d), f i) = ∑ r ∈ range (d+1), f (j+r) := by
  have h : Icc j (j+d)=Ico j (j+(d+1)) := by
    ext i
    simp only [mem_Icc,mem_Ico]
    omega
  rw [h,range_eq_Ico]
  simpa [Nat.add_comm] using (sum_Ico_add' f 0 (d+1) (c:=j)).symm

theorem far_cost_actual {n : ℕ} (G : Geometry n) (x : Fin n) (m : ℕ)
    (ε B : ℝ) (he : 0 ≤ ε) (he' : ε ≤ Real.log (3/2)) (hB : 0 ≤ B)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hg' : ∀ i, g i ≤ 1)
    (K : Fin n → Fin n → ℝ)
    (hK : ∀ p ∈ bonds n, 0 ≤ K p.1 p.2 ∧ K p.1 p.2 ≤ B/(1+G.d p.1 p.2)^4) :
    (∑ p ∈ farBonds G x, K p.1 p.2 *
      (Real.cosh (radialShift ε m g (radial G x p.1)-radialShift ε m g (radial G x p.2))-1)) ≤
      (10000*B*ε^2)*(384/7:ℝ) * ∑ i ∈ range m, (g i)^2 := by
  classical
  let P := farBonds G x
  let jT := shellL G x
  let dT := shellGap G x
  let N := 1+∑ p ∈ P, jT p
  let D := 1+∑ p ∈ P, dT p
  let a := fun u => radialShift ε m g (radial G x u)
  let w := fun p : Fin n × Fin n => K p.1 p.2*(Real.cosh (a p.1-a p.2)-1)
  have hP : P ⊆ bonds n := filter_subset _ _
  have ht : ∀ p ∈ P, jT p < N ∧ dT p < D := by
    intro p hp
    have hj := single_le_sum (f:=jT) (fun _ _ => Nat.zero_le _) hp
    have hd := single_le_sum (f:=dT) (fun _ _ => Nat.zero_le _) hp
    exact ⟨by dsimp [N]; omega,by dsimp [D]; omega⟩
  have hdT : ∀ p ∈ P, 2 ≤ dT p := by
    intro p hp
    have h := (mem_filter.mp hp).2
    change shellL G x p+2 ≤ shellR G x p at h
    dsimp [dT,shellGap]
    omega
  apply actual_far_sum_reduction P jT dT N D m ε (10000*B*ε^2) he' (by positivity) g w ht hdT
  intro j hj d hd
  let S := P.filter (fun p => jT p=j ∧ dT p=d)
  let Q := S.image (oriented G x)
  have hS : S ⊆ bonds n := (filter_subset _ _).trans hP
  have htags (p) (hp : p ∈ S) : shellL G x p=j ∧ shellR G x p=j+d := by
    have hcell : jT p=j ∧ dT p=d := (mem_filter.mp hp).2
    have hh : shellL G x p+2 ≤ shellR G x p := (mem_filter.mp (mem_filter.mp hp).1).2
    change shellL G x p=j ∧ shellR G x p-shellL G x p=d at hcell
    omega
  by_cases hdn : 2 ≤ d
  · have hcountN := oriented_double_ball_count G x S hS (2^(j+1)) (2^(j+d+1))
      (fun p hp => by
        have ht' := htags p hp
        have hr := (dyadic_contains (radial_ge_one G x (oriented G x p).1)).2
        have hs := (dyadic_contains (radial_ge_one G x (oriented G x p).2)).2
        change _ < (2:ℝ)^(shellL G x p+1) at hr
        change _ < (2:ℝ)^(shellR G x p+1) at hs
        rw [ht'.1] at hr; rw [ht'.2] at hs
        push_cast
        unfold radial at hr hs
        exact ⟨by linarith,by linarith⟩)
    have hcountN' := hcountN.trans (Nat.mul_le_mul (dyadic_card_factor j) (dyadic_card_factor (j+d)))
    have hcountR' : (Q.card:ℝ) ≤ (25*((2:ℝ)^j)^2)*(25*((2:ℝ)^(j+d))^2) := by exact_mod_cast hcountN'
    have hcountR : (Q.card:ℝ) ≤ 625*((2:ℝ)^j)^2*((2:ℝ)^(j+d))^2 := by convert hcountR' using 1 <;> ring
    have hh := separated_cell_cost Q (radial G x) G.d (pairSym K) ε B he hB
      m j d hdn g hg hg' hcountR (fun q hq => by
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
        have ht' := htags p hp
        have hr := dyadic_contains (radial_ge_one G x (oriented G x p).1)
        have hs := dyadic_contains (radial_ge_one G x (oriented G x p).2)
        change (2:ℝ)^shellL G x p ≤ _ ∧ _ < (2:ℝ)^(shellL G x p+1) at hr
        change (2:ℝ)^shellR G x p ≤ _ ∧ _ < (2:ℝ)^(shellR G x p+1) at hs
        rw [ht'.1] at hr; rw [ht'.2] at hs
        have hdiff := radial_diff_dist G x (oriented G x p).1 (oriented G x p).2
        have hineq := (abs_le.mp hdiff).1
        rw [pairSym_oriented G x K p (hS hp), oriented_dist]
        rw [oriented_dist] at hineq
        exact ⟨hr.1,hr.2.le,hs.1,hs.2.le,by linarith,(hK _ (hS hp)).1,(hK _ (hS hp)).2⟩)
    rw [sum_Icc_band] at hh
    rw [sum_image] at hh
    · convert hh using 1
      apply sum_congr rfl
      intro p hp
      rw [pairSym_oriented G x K p (hS hp)]
      change w p = K p.1 p.2*(Real.cosh (a (oriented G x p).1-a (oriented G x p).2)-1)
      rw [oriented_cosh G x a p]
    · exact (oriented_injOn G x).mono fun _ hp => hS hp
  · have hz : S = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact hdn (hh.2 ▸ hdT p hp)
    change (∑ p ∈ S, w p) ≤ _
    rw [hz,sum_empty]
    have hnn : 0 ≤ ∑ i ∈ range (d+1), XYShell.profile m g (j+i) := by
      apply sum_nonneg
      intro i _
      unfold XYShell.profile
      split <;> positivity
    positivity

#print axioms far_cost_actual
end MarginalXY
