import FA1FLineFrontOneGenerator
open scoped BigOperators Topology
noncomputable section
namespace FA1FLine
open FA1FFront

lemma refresh_reads_box (m : ℕ) (x y : Layout)
    (h : ∀ j∈lineBox (m+1), x j=y j) (a : Ring) (_ha : a.1∈lineBox m)
    (j : ℤ) (hj : j∈lineBox m) : refresh a x j=refresh a y j := by
  apply refresh_equal_of_read_eq
  · exact h j (lineBox_mono (by omega) hj)
  · intro he; exact h (j-1) (by
      simp only [lineBox,Finset.mem_Icc] at hj ⊢; omega)
  · intro he; exact h (j+1) (by
      simp only [lineBox,Finset.mem_Icc] at hj ⊢; omega)

theorem physicalGenerator_cylinder (m : ℕ) (q : ℝ) (f : LayoutObs)
    (h : DependsOn f (lineBox m)) :
    DependsOn (physicalSiteGenerator (lineBox m) q f) (lineBox (m+1)) := by
  intro x y hm
  simp only [physicalSiteGenerator_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have H (b : Bool) : f (refresh (i,b) x)=f (refresh (i,b) y) :=
    h _ _ (fun j hj=>refresh_reads_box m x y hm (i,b) hi j hj)
  have HE : f x=f y := h _ _ (fun j hj=>hm j (lineBox_mono (by omega) hj))
  rw [H true,H false,HE]

theorem physicalGenerator_support_stable (m N : ℕ) (hm : m≤N) (q : ℝ) (f : LayoutObs)
    (h : DependsOn f (lineBox m)) :
    physicalSiteGenerator (lineBox N) q f=physicalSiteGenerator (lineBox m) q f := by
  ext x
  simp only [physicalSiteGenerator_apply]
  symm
  apply Finset.sum_subset (lineBox_mono hm)
  intro i hi hn
  have H (b : Bool) : f (refresh (i,b) x)=f x :=
    h _ _ (fun j hj=>by have E : j≠i := fun he=>hn (he ▸ hj); simp [refresh,E])
  simp [H]

def linePower (q : ℝ) (m : ℕ) (f : LayoutObs) : ℕ→LayoutObs
  | 0 => f
  | k+1 => physicalSiteGenerator (lineBox (m+k)) q (linePower q m f k)

lemma linePower_support (q : ℝ) (m : ℕ) (f : LayoutObs) (h : DependsOn f (lineBox m)) (k : ℕ) :
    DependsOn (linePower q m f k) (lineBox (m+k)) := by
  induction k with
  | zero => exact h
  | succ k ih => exact physicalGenerator_cylinder _ q _ ih

theorem line_power_finite_agrees (q : ℝ) (m N : ℕ) (f : LayoutObs)
    (h : DependsOn f (lineBox m)) (k : ℕ) (hk : m+k≤N) :
    ((physicalSiteGenerator (lineBox N) q)^k) f = linePower q m f k := by
  induction k with
  | zero => simp [linePower]
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih (by omega)]
    exact physicalGenerator_support_stable (m+k) N (by omega) q _ (linePower_support _ _ _ h _)

lemma finiteMarkedAction_position_le (N : ℕ) (a : FrontAction N) (u : FiniteState N) (w : ℤ) :
    (finiteMarkedAction a (u,w)).2.natAbs ≤ w.natAbs+1 := by
  change (w+actionDisplacement a u).natAbs≤w.natAbs+1
  apply (Int.natAbs_add_le ..).trans
  have H : (actionDisplacement a u).natAbs≤1 := by
    rcases a with ⟨i,b⟩
    cases i <;> cases b <;> simp [actionDisplacement]
    split <;> decide
  exact Nat.add_le_add_left H _

/-- The actual finite marked process and finite absolute-line process have
the same original generator powers on any tested cylinder, provided the
rear cutoff has not reached its finite influence region. -/
theorem fullMarkedGen_line_power_exact (q : ℝ) (m N : ℕ) (f : LayoutObs)
    (h : DependsOn f (lineBox m)) (k : ℕ) (u : FiniteState N) (w : ℤ)
    (H : w.natAbs + m+2*k+1≤N) :
    ((fullMarkedGen N q)^k) (lineInFiniteFront f N) (u,w) =
      lineInFiniteFront (linePower q m f k) N (u,w) := by
  induction k generalizing w u with
  | zero => simp [linePower]
  | succ k ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,fullMarkedGen_apply]
    have HE (a : FrontAction N) :
        ((fullMarkedGen N q)^k) (lineInFiniteFront f N) (finiteMarkedAction a (u,w)) =
          lineInFiniteFront (linePower q m f k) N (finiteMarkedAction a (u,w)) := by
      let Z := finiteMarkedAction a (u,w)
      have HZ := finiteMarkedAction_position_le N a u w
      exact ih Z.1 Z.2 (by change Z.2.natAbs≤w.natAbs+1 at HZ; omega)
    rw [ih u w (by omega)]
    simp_rw [HE]
    rw [←fullMarkedGen_apply]
    have HC (j : ℤ) (hj : j∈lineBox (m+k)) : w+1-(N:ℤ)≤j := by
      simp only [lineBox,Finset.mem_Icc] at hj
      omega
    rw [fullMarkedGen_lineInFiniteFront _ _ (linePower_support _ _ _ h k) _ _ _ _ HC]
    rfl

#print axioms fullMarkedGen_line_power_exact
end FA1FLine
