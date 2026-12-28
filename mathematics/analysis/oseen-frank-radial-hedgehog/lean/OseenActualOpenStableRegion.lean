import OseenActualSphericalGeometry
import Mathlib.Tactic.FunProp

open Set
noncomputable section
namespace OseenRecovery

def OFDifference (s q b : ℝ) (k : Fin 3 → ℝ) := k 0*s+k 1*q+k 2*b
def stabilityMargin (k : Fin 3 → ℝ) := 8*(k 1-k 0)+k 2
def stableLoweringRegion (s q b : ℝ) : Set (Fin 3 → ℝ) :=
  { k | (∀ i,0<k i) ∧ 0<stabilityMargin k ∧ OFDifference s q b k<0 }

theorem openStableLoweringRegion (s q b : ℝ) : IsOpen (stableLoweringRegion s q b) := by
  have hp : IsOpen { k : Fin 3→ℝ | ∀ i,0<k i } := by
    have he : { k : Fin 3→ℝ | ∀ i,0<k i } = ⋂ i : Fin 3, {k : Fin 3→ℝ | 0<k i} := by ext k; simp
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (continuous_apply i)
  have hsm : Continuous stabilityMargin := by unfold stabilityMargin; fun_prop
  have hE : Continuous (OFDifference s q b) := by unfold OFDifference; fun_prop
  exact hp.inter ((isOpen_lt continuous_const hsm).inter (isOpen_lt hE continuous_const))

theorem endpoint_toPositiveTriple (s q b : ℝ) (hq : 0≤q) (h : s+8*b<0) :
    ∃ k2:ℝ, 0<k2 ∧ k2≤1 ∧
      ![(1:ℝ),k2,8] ∈ stableLoweringRegion s q b := by
  let Δ := -(s+8*b)
  have hΔ : 0<Δ := by dsimp [Δ]; linarith
  have hden : 0<2*(1+q) := by linarith
  let k2 := min 1 (Δ/(2*(1+q)))/2
  have hk : 0<k2 := div_pos (lt_min (by norm_num) (div_pos hΔ hden)) (by norm_num)
  have hk1 : k2≤1 := by
    dsimp [k2]
    linarith only [min_le_left (1:ℝ) (Δ/(2*(1+q)))]
  have hk2 : k2≤Δ/(2*(1+q)) := by
    have hh := min_le_right (1:ℝ) (Δ/(2*(1+q)))
    have hh0 : 0≤Δ/(2*(1+q)) := (div_pos hΔ hden).le
    dsimp [k2]; linarith only [hh,hh0]
  have hsmall := (le_div_iff₀ hden).mp hk2
  refine ⟨k2,hk,hk1,?_⟩
  change (∀ i : Fin 3, 0 < ![(1:ℝ),k2,8] i) ∧ 0 < stabilityMargin ![(1:ℝ),k2,8] ∧
    OFDifference s q b ![(1:ℝ),k2,8]<0
  refine ⟨?_,?_,?_⟩
  · intro i; fin_cases i <;> simp [hk]
  · simp [stabilityMargin]; linarith only [hk]
  · simp [OFDifference]
    dsimp [Δ] at hsmall
    nlinarith only [hsmall,h,hk]

theorem actual_nonempty_open_stableLowering (s q b : ℝ)
    (hq : 0≤q) (h : s+8*b<0) :
    IsOpen (stableLoweringRegion s q b) ∧ (stableLoweringRegion s q b).Nonempty := by
  obtain ⟨k2,_,_,hk⟩ := endpoint_toPositiveTriple s q b hq h
  exact ⟨openStableLoweringRegion s q b,⟨![1,k2,8],hk⟩⟩

#print axioms actual_nonempty_open_stableLowering
end OseenRecovery
