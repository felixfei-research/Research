import ZwartPhysicalReplay
import Mathlib.Topology.Order.LiminfLimsup

open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace ZwartFixed
noncomputable section

/-- Clearance controls the empty-start observation for all late shifts.
It does not assert any asymptotic stationary or mixed process law. -/
def LateReset (S : ℕ→ℝ) (E : ℕ→ℝ→ℝ) :=
  ∀ ε>0, ∃ T≥0, ∀ᶠ n in atTop, ∀ t≥T, |S n-E n t|≤ε

theorem no_convergent_empty_windows_of_two_subseq
    (S : ℕ→ℝ) (E : ℕ→ℝ→ℝ) (a b : ℕ→ℕ)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (P L : ℝ) (hDistinct : P≠L)
    (hp : Tendsto (S ∘ a) atTop (𝓝 P)) (hl : Tendsto (S ∘ b) atTop (𝓝 L))
    (hReset : LateReset S E) :
    ¬ (∀ T≥0, ∃ z, Tendsto (fun n=>E n T) atTop (𝓝 z)) := by
  intro hg
  let δ := |P-L|/4
  have hδ : 0<δ := by
    unfold δ
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hDistinct)) (by norm_num)
  obtain ⟨T,hT,he⟩ := hReset δ hδ
  obtain ⟨z,hz⟩ := hg T hT
  have hp' := (hp.sub (hz.comp ha)).abs
  have hl' := (hl.sub (hz.comp hb)).abs
  have hep : ∀ᶠ j : ℕ in atTop, |(S∘a) j-(fun n=>E n T) (a j)|≤δ := by
    filter_upwards [ha he] with j hj
    exact hj T le_rfl
  have hel : ∀ᶠ j : ℕ in atTop, |(S∘b) j-(fun n=>E n T) (b j)|≤δ := by
    filter_upwards [hb he] with j hj
    exact hj T le_rfl
  have p : |P-z|≤δ := le_of_tendsto hp' hep
  have l : |L-z|≤δ := le_of_tendsto hl' hel
  have heq : |P-L|≤2*δ := by
    have hm := abs_sub_le P z L
    rw [abs_sub_comm z L] at hm
    linarith
  dsimp [δ] at heq hδ
  linarith

variable {R : Type} {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]

theorem actual_mixed_distinct_limits (r : ℕ→ℝ) (hr : Tendsto r atTop atTop)
    (law : PhysicalMarkedLaw (R:=R) r W) (lo hi : W→ℝ) (a b : ℝ) (ha : 0<a)
    (hRender : ∀ n θ xs q, q∈xs →
      lo (law.rendering n θ xs) ≤ (q.length:ℝ)/r n ∧ (q.length:ℝ)/r n ≤ hi (law.rendering n θ xs))
    (F : W→ᵇ ℝ) (hF : ∀ x, lo x<a ∨ b<hi x → F x=0)
    {P L : ℝ}
    (hPS : Tendsto (stationary_window_expectation r law F (fun _=>true)) atTop (𝓝 P))
    (hLCFS : Tendsto (stationary_window_expectation r law F (fun _=>false)) atTop (𝓝 L)) :
    let S := stationary_window_expectation r law F (oneFixedPolicy r hr)
    Tendsto (fun j=>S (subseq r hr (2*j))) atTop (𝓝 P) ∧
    Tendsto (fun j=>S (subseq r hr (2*j+1))) atTop (𝓝 L) := by
  have he := exact_mixed_stationary_agreement r hr law lo hi a b ha hRender F hF
  have hs : Tendsto (subseq r hr) atTop atTop :=
    (strictMono_nat_of_lt_succ (sub_lt_next r hr)).tendsto_atTop
  have hEven : Tendsto (fun j : ℕ=>2*j) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun _=>by omega)).tendsto_atTop
  have hOdd : Tendsto (fun j : ℕ=>2*j+1) atTop atTop :=
    (strictMono_nat_of_lt_succ (fun _=>by omega)).tendsto_atTop
  constructor
  · apply (hPS.comp (hs.comp hEven)).congr'
    filter_upwards [hEven he] with j hj
    simpa [Function.comp_def,Nat.mul_mod_right] using hj.symm
  · apply (hLCFS.comp (hs.comp hOdd)).congr'
    filter_upwards [hOdd he] with j hj
    have hj' : ((2*j+1)%2 == 0)=false := by simp [Nat.add_mod]
    simpa [Function.comp_def,hj'] using hj.symm
end
end ZwartFixed
