import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
open Set
namespace Sloshing
theorem bracket_bijection {ι : Type*} (D : Set ℝ) (a b : ι → ℝ)
    (f u : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hab : ∀ i, a i < b i)
    (hD : ∀ i, Icc (a i) (b i) ⊆ D)
    (hdisj : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hcont : ContinuousOn u D)
    (hclose : ∀ x ∈ D, |u x-f x| < ε)
    (hbr : ∀ i, (f (a i) ≤ -ε ∧ ε ≤ f (b i) ∧ StrictMonoOn u (Icc (a i) (b i))) ∨
      (ε ≤ f (a i) ∧ f (b i) ≤ -ε ∧ StrictAntiOn u (Icc (a i) (b i))))
    (hout : ∀ x ∈ D, (∀ i, x ∉ Icc (a i) (b i)) → ε ≤ |f x|) :
    ∃ e : ι ≃ {x : ℝ // x ∈ D ∧ u x = 0}, ∀ i, (e i).val ∈ Ioo (a i) (b i) := by
  classical
  have hbr' (i : ι) : ∃! x, x ∈ Icc (a i) (b i) ∧ u x=0 := by
    have ha := abs_lt.mp (hclose (a i) (hD i ⟨le_rfl,(hab i).le⟩))
    have hb := abs_lt.mp (hclose (b i) (hD i ⟨(hab i).le,le_rfl⟩))
    have hc := hcont.mono (hD i)
    rcases hbr i with ⟨hl,hr,hm⟩ | ⟨hl,hr,hm⟩
    · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc (hab i).le hc
        (show (0:ℝ) ∈ Icc (u (a i)) (u (b i)) from ⟨by linarith [ha.2],by linarith [hb.1]⟩)
      exact ⟨x,⟨hx,hz⟩,fun y hy => hm.injOn hy.1 hx (hy.2.trans hz.symm)⟩
    · obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (hab i).le hc
        (show (0:ℝ) ∈ Icc (u (b i)) (u (a i)) from ⟨by linarith [hb.2],by linarith [ha.1]⟩)
      exact ⟨x,⟨hx,hz⟩,fun y hy => hm.injOn hy.1 hx (hy.2.trans hz.symm)⟩
  choose z hz hu using hbr'
  let w (i : ι) : {x : ℝ // x ∈ D ∧ u x = 0} := ⟨z i,hD i (hz i).1,(hz i).2⟩
  have hj : Function.Bijective w := by
    constructor
    · intro i j h
      by_contra hn
      have hh := congrArg Subtype.val h
      change z i = z j at hh
      exact Set.disjoint_left.mp (hdisj hn) (hz i).1 (hh.symm ▸ (hz j).1)
    · intro x
      have hx : ∃ i, x.val ∈ Icc (a i) (b i) := by
        by_contra! hn
        have hh := hclose x.val x.prop.1
        rw [x.prop.2,zero_sub,abs_neg] at hh
        exact (not_lt_of_ge (hout x.val x.prop.1 hn)) hh
      obtain ⟨i,hi⟩ := hx
      exact ⟨i,Subtype.ext (hu i x ⟨hi,x.prop.2⟩).symm⟩
  refine ⟨Equiv.ofBijective w hj,fun i => ?_⟩
  change z i ∈ Ioo (a i) (b i)
  have ha := abs_lt.mp (hclose (a i) (hD i ⟨le_rfl,(hab i).le⟩))
  have hb := abs_lt.mp (hclose (b i) (hD i ⟨(hab i).le,le_rfl⟩))
  have hn (x : ℝ) (hx : u x ≠ 0) : z i ≠ x := fun h => hx (h ▸ (hz i).2)
  have hna : u (a i) ≠ 0 := by rcases hbr i with h|h <;> intro hh <;> linarith [h.1,ha.1,ha.2]
  have hnb : u (b i) ≠ 0 := by rcases hbr i with h|h <;> intro hh <;> linarith [h.2.1,hb.1,hb.2]
  exact ⟨lt_of_le_of_ne (hz i).1.1 (Ne.symm (hn _ hna)),lt_of_le_of_ne (hz i).1.2 (hn _ hnb)⟩
end Sloshing
#print axioms Sloshing.bracket_bijection
