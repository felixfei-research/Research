import MakCanonicalCutFiber
import MakProjectionRemoval
import MakChooseActualDeletion
open MeasureTheory Filter Finset Set
open scoped ENNReal
namespace MakWindow
variable {Ω V I : Type*} [MeasurableSpace Ω] [DecidableEq V] [Fintype I]

noncomputable def censorOrient (A : Set Ω) (s : Ω→I→ℝ) (K : Ω→I→I→ℝ) : Ω→I→I→ℝ := by
  classical
  exact fun ω i j => if ω∈A then s ω i * K ω i j * s ω j else 0

theorem WindowVisibility.censorOrient {μ : Measure Ω} {Q Q' : Ω→I→I→ℝ}
    {B B₂ : Ω→V→Finset V} {root : Ω→V} {endpoint : Ω→I→V}
    {err : Ω→V→ℝ≥0∞} (h : WindowVisibility μ Q Q' B B₂ root endpoint err)
    (A : Set Ω) (s : Ω→I→ℝ) (hs : ∀ ω i,(s ω i)^2=1) :
    WindowVisibility μ (censorOrient A s Q) (censorOrient A s Q') B B₂ root endpoint err := by
  classical
  have hD (ω i) : s ω i*Q ω i i*s ω i-s ω i*Q' ω i i*s ω i=Q ω i i-Q' ω i i := by
    calc
      _ = (s ω i)^2*(Q ω i i-Q' ω i i) := by ring
      _ = _ := by rw [hs,one_mul]
  refine ⟨h.symm,h.via,h.inside,?_,?_,?_,h.measurableErr,h.measurableWindow,h.massTransport⟩
  · intro ω i j
    by_cases hA : ω∈A
    · simp only [MakWindow.censorOrient,hA,if_true,hD]
      have he : (s ω i*Q ω i j*s ω j-s ω i*Q' ω i j*s ω j)^2 =
          (s ω i)^2*(s ω j)^2*(Q ω i j-Q' ω i j)^2 := by ring
      rw [he,hs,hs,one_mul,one_mul]
      exact h.cs ω i j
    · simp [MakWindow.censorOrient,hA]
  · intro ω i
    by_cases hA : ω∈A
    · simpa only [MakWindow.censorOrient,hA,if_true,hD] using h.diag ω i
    · simp [MakWindow.censorOrient,hA]
  · intro ω i
    by_cases hA : ω∈A
    · simpa only [MakWindow.censorOrient,hA,if_true,hD] using h.incident ω i
    · simp [MakWindow.censorOrient,hA]
end MakWindow
