import GibbsDiscrepancy
open scoped BigOperators
open Function Set
namespace GibbsFit.Binary
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem exact_finite_heat_bath_comparison (w v : Word I→ℝ)
    (hw : ∀ x,0<w x) (hv : ∀ x,0<v x) (hws : ∑ x,w x=1) (hvs : ∑ x,v x=1)
    (C : I → I → ℝ) (δ θ : ℝ) (hC : ∀ i j,0≤C i j)
    (hδ : 0≤δ) (hθ : θ<1) (hrow : ∀ i, ∑ j, C i j≤θ)
    (hcond : ∀ i (x y : Word I), |plusKernel w i x-plusKernel v i y| ≤
      δ+∑ j, if x j≠y j then C i j else 0) :
    ∃ m ∈ couplingSet w v, ∀ i, discrepancy i m ≤ δ/(1-θ) := by
  classical
  obtain ⟨m,hm,hopt⟩ := exists_optimal_hamming_coupling w v (fun x=>(hw x).le)
    (fun x=>(hv x).le) hws hvs
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty (discrepancy · m)
  have hd (i : I) : discrepancy i m ≤ D := Finset.le_sup' (fun j => discrepancy j m) (Finset.mem_univ i)
  obtain ⟨i₀,hi₀,hD⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (discrepancy · m)
  change D = discrepancy i₀ m at hD
  have hn : 0≤D := by
    rw [hD]
    exact Finset.sum_nonneg (fun z _ => by split; exact hm.1 z; exact le_rfl)
  have hmass : ∑ z, m z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hm.2.1]
    exact hws
  have hlin (i : I) :
      (∑ z, m z*(δ+∑ j, if z.1 j≠z.2 j then C i j else 0)) =
      δ+∑ j, C i j*discrepancy j m := by
    simp only [mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,hmass,one_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold discrepancy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z.1 j≠z.2 j <;> simp [hz,mul_comm]
  have hi : D ≤ δ+θ*D := by
    calc
      D = _ := hD
      _ ≤ _ := optimal_hamming_site_bound w v hw hv m hm hopt i₀
      _ ≤ ∑ z, m z*(δ+∑ j, if z.1 j≠z.2 j then C i₀ j else 0) :=
        Finset.sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (hcond i₀ z.1 z.2) (hm.1 z))
      _ = _ := hlin i₀
      _ ≤ δ+∑ j, C i₀ j*D :=
        add_le_add_left (Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hd j) (hC i₀ j))) δ
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (hrow i₀) hn) δ
  refine ⟨m,hm,fun i => (hd i).trans ((le_div_iff₀ (sub_pos.mpr hθ)).mpr ?_)⟩
  nlinarith
#print axioms exact_finite_heat_bath_comparison
noncomputable def marginalWordMass {J : Type*} [Fintype J] (a : J → I) (b : J → Bool)
    (w : Word I→ℝ) : ℝ := by
  classical
  exact ∑ x, if x ∘ a=b then w x else 0

theorem cylinder_mass_controlled_by_coupled_sites (w v : Word I→ℝ) (m : Coupling I)
    (hm : m ∈ couplingSet w v) {J : Type*} [Fintype J] (a : J→I) (b : J→Bool) :
    |marginalWordMass a b w - marginalWordMass a b v| ≤ ∑ j, discrepancy (a j) m := by
  classical
  let H (x : Word I) : ℝ := if x ∘ a=b then 1 else 0
  have hw := pairedMass_expect_left m w v hm.2 H
  have hv := pairedMass_expect_right m w v hm.2 H
  have hW : (∑ x, w x * H x) = marginalWordMass a b w := by simp [H,marginalWordMass,mul_ite]
  have hV : (∑ x, v x * H x) = marginalWordMass a b v := by simp [H,marginalWordMass,mul_ite]
  rw [← hW,← hV,← hw,← hv,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ z, |m z * (H z.1 - H z.2)| := by
      simp_rw [← mul_sub]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, ∑ j : J, if z.1 (a j)≠z.2 (a j) then m z else 0 := by
      apply Finset.sum_le_sum
      intro z _
      rw [abs_mul,abs_of_nonneg (hm.1 z)]
      by_cases hsame : z.1 ∘ a=z.2 ∘ a
      · simp only [H,hsame,sub_self,abs_zero,mul_zero]
        exact Finset.sum_nonneg (fun j _ => by split; exact hm.1 z; exact le_rfl)
      · have hex : ∃ j, z.1 (a j)≠z.2 (a j) := by
          by_contra! hd
          exact hsame (funext hd)
        obtain ⟨j,hj⟩ := hex
        have ho : |H z.1-H z.2|≤1 := by
          unfold H
          split <;> split <;> norm_num
        have ht := Finset.single_le_sum (f:=fun j : J => if z.1 (a j)≠z.2 (a j) then m z else 0)
          (fun l _=>by dsimp only; split; exact hm.1 z; exact le_rfl) (Finset.mem_univ j)
        dsimp only at ht
        rw [if_pos hj] at ht
        exact ((mul_le_mul_of_nonneg_left ho (hm.1 z)).trans_eq (mul_one _)).trans ht
    _ = _ := Finset.sum_comm

theorem exact_finite_cylinder_heat_bath_comparison (w v : Word I→ℝ)
    (hw : ∀ x,0<w x) (hv : ∀ x,0<v x) (hws : ∑ x,w x=1) (hvs : ∑ x,v x=1)
    (C : I → I → ℝ) (δ θ : ℝ) (hC : ∀ i j,0≤C i j)
    (hδ : 0≤δ) (hθ : θ<1) (hrow : ∀ i, ∑ j, C i j≤θ)
    (hcond : ∀ i (x y : Word I), |plusKernel w i x-plusKernel v i y| ≤
      δ+∑ j, if x j≠y j then C i j else 0)
    {J : Type*} [Fintype J] (a : J→I) (b : J→Bool) :
    |marginalWordMass a b w - marginalWordMass a b v| ≤ Fintype.card J * (δ/(1-θ)) := by
  obtain ⟨m,hm,hd⟩ := exact_finite_heat_bath_comparison w v hw hv hws hvs C δ θ hC hδ hθ hrow hcond
  exact (cylinder_mass_controlled_by_coupled_sites w v m hm a b).trans
    (by simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hd (a j))))
#print axioms exact_finite_cylinder_heat_bath_comparison
end GibbsFit.Binary

