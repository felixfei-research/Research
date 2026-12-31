import LLLLandauTile
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology BigOperators

theorem landau_tile_twisted {L : ℝ} {M : ℕ} (harea : L^2=2*Real.pi*(M:ℝ))
    (g : ℝ × ℝ → ℂ) : landauTwisted L (landauTile L g) := by
  constructor
  · intro x y
    unfold landauTile
    rw [← tsum_mul_left]
    rw [← (Equiv.addRight ((-1,0):ℤ×ℤ)).tsum_eq (fun n=>landauPhase L y*landauTileTerm L g n (x,y))]
    apply tsum_congr
    intro n
    obtain ⟨i,j⟩ := n
    unfold landauTileTerm landauPhase
    change Complex.exp (-I*((i:ℝ)*L:ℝ)*(y:ℂ))*g (x+L-(i:ℝ)*L,y-(j:ℝ)*L) =
      Complex.exp (-I*(L:ℂ)*(y:ℂ))*(Complex.exp (-I*(((i+(-1):ℤ):ℝ)*L:ℝ)*(y:ℂ))*g (x-((i+(-1):ℤ):ℝ)*L,y-((j+0:ℤ):ℝ)*L))
    have H : x+L-(i:ℝ)*L=x-((i+(-1):ℤ):ℝ)*L := by push_cast;ring
    simp only [add_zero,H,← mul_assoc]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro x y
    unfold landauTile
    rw [← (Equiv.addRight ((0,-1):ℤ×ℤ)).tsum_eq (fun n=>landauTileTerm L g n (x,y))]
    apply tsum_congr
    intro n
    obtain ⟨i,j⟩ := n
    unfold landauTileTerm
    change Complex.exp (-I*((i:ℝ)*L:ℝ)*((y+L:ℝ):ℂ))*g (x-(i:ℝ)*L,y+L-(j:ℝ)*L) =
      Complex.exp (-I*(((i+0:ℤ):ℝ)*L:ℝ)*(y:ℂ))*g (x-((i+0:ℤ):ℝ)*L,y-((j+(-1):ℤ):ℝ)*L)
    have H : y+L-(j:ℝ)*L=y-((j+(-1):ℤ):ℝ)*L := by push_cast;ring
    rw [H]
    simp only [add_zero]
    congr 1
    have harea' : (L:ℂ)^2=2*(Real.pi:ℂ)*(M:ℂ) := by exact_mod_cast harea
    have E : -I*((i:ℝ)*L:ℝ)*((y+L:ℝ):ℂ) =
      -I*(i:ℂ)*(L:ℂ)*(y:ℂ) + ((-i*(M:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)*I) := by
      push_cast
      linear_combination (-I*(i:ℂ))*harea'
    rw [E,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    push_cast
    congr 1
    ring

theorem landau_tile_agrees_interior {L : ℝ} (hL : 0<L)
    {g : ℝ × ℝ → ℂ} (hs : Function.support g ⊆ landauInterior L)
    {p : ℝ × ℝ} (hp : p∈landauInterior L) :
    landauTile L g p=g p := by
  unfold landauTile
  have H (n : ℤ × ℤ) (hn : n≠0) : landauTileTerm L g n p=0 := by
    by_contra hne
    obtain ⟨h1,h2,h3,h4⟩ := landau_tileTerm_support hs hne
    have Hx : -(1:ℝ)<(n.1:ℝ) ∧ (n.1:ℝ)<1 := by
      constructor
      · exact lt_of_mul_lt_mul_right (show (-1:ℝ)*L<(n.1:ℝ)*L by linarith [hp.1.1,h2]) hL.le
      · exact lt_of_mul_lt_mul_right (show (n.1:ℝ)*L<(1:ℝ)*L by linarith [hp.1.2,h1]) hL.le
    have Hy : -(1:ℝ)<(n.2:ℝ) ∧ (n.2:ℝ)<1 := by
      constructor
      · exact lt_of_mul_lt_mul_right (show (-1:ℝ)*L<(n.2:ℝ)*L by linarith [hp.2.1,h4]) hL.le
      · exact lt_of_mul_lt_mul_right (show (n.2:ℝ)*L<(1:ℝ)*L by linarith [hp.2.2,h3]) hL.le
    have hnx : n.1=0 := by
      have h := (show (-1:ℤ)<n.1 from by exact_mod_cast Hx.1)
      have h' := (show n.1<(1:ℤ) from by exact_mod_cast Hx.2)
      omega
    have hny : n.2=0 := by
      have h := (show (-1:ℤ)<n.2 from by exact_mod_cast Hy.1)
      have h' := (show n.2<(1:ℤ) from by exact_mod_cast Hy.2)
      omega
    exact hn (Prod.ext hnx hny)
  rw [tsum_eq_single 0 H]
  simp [landauTileTerm]

theorem landau_interior_ae (L : ℝ) :
    ∀ᵐ p ∂landauSquareMeasure L, p∈landauInterior L := by
  unfold landauSquareMeasure landauLineMeasure landauInterior
  rw [← restrict_Ioo_eq_restrict_Ioc,Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

#print axioms landau_tile_twisted
#print axioms landau_tile_agrees_interior
end
end LLLCharge
