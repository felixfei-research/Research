import LiebActualGraphHeadMarginal

/-! Actual Cartesian derivative of the Hilbert L² tail fibre on every
retained coordinate. The compact-support restriction to one coordinate
line uses a compact projection of the original support, so the existing
differentiation-under-the-integral theorem applies literally. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {N d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "Y" => (Fin N→E)
local notation "Z" => Fin d→ℝ

theorem actual_retained_line_compact (f : E×Y→H) (hK : HasCompactSupport f)
    (j : Fin (d+1)) (z : Z) :
    HasCompactSupport (fun p : ℝ×Y=>f (j.insertNth p.1 z,p.2)) := by
  let Q := (fun p : E×Y=>(p.1 j,p.2)) '' tsupport f
  have hQ : IsCompact Q := hK.isCompact.image (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)
  apply HasCompactSupport.intro hQ
  intro p hp
  by_contra hn
  exact hp ⟨(j.insertNth p.1 z,p.2),subset_closure hn,by simp⟩

theorem actual_head_fibre_cartesian_derivative
    (F : ActualFullSobolevField (volume : Measure Y) d H) (n : ℕ)
    (j : Fin (d+1)) (z : Z) (t : ℝ) :
    HasDerivAt (fun s=>actualHilbertFibreL2 volume (F.approx n) (j.insertNth s z))
      (actualHilbertFibreL2 volume (F.approxJet j n) (j.insertNth t z)) t := by
  let a (p : ℝ×Y) := F.approx n (j.insertNth p.1 z,p.2)
  let b (p : ℝ×Y) := F.approxJet j n (j.insertNth p.1 z,p.2)
  have hdLine : Differentiable ℝ (fun s : ℝ=>(j.insertNth s z : E)) := fun a=>(actual_retained_coordinate_line_derivative j z a).differentiableAt
  have hLine := hdLine.continuous
  have hc : Continuous (fun p : ℝ×Y=>((j.insertNth p.1 z : E),p.2)) := (hLine.comp continuous_fst).prodMk continuous_snd
  exact actual_compact_Hilbert_wavefield_fibre_derivative volume a b
      ((F.approxContinuous n).comp hc) ((F.approxJetContinuous j n).comp hc)
      (actual_retained_line_compact _ (F.approxCompact n) j z)
      (actual_retained_line_compact _ (F.approxJetCompact j n) j z)
      (F.approxDerivative j n z) t

theorem actual_head_fibre_value_continuous
    (F : ActualFullSobolevField (volume : Measure Y) d H) (n : ℕ) :
    Continuous (actualHilbertFibreL2 volume (F.approx n)) :=
  actual_compact_Hilbert_product_wavefield_fibre_continuous volume _ (F.approxContinuous n) (F.approxCompact n)

theorem actual_head_fibre_jet_continuous
    (F : ActualFullSobolevField (volume : Measure Y) d H) (n : ℕ) (j : Fin (d+1)) :
    Continuous (actualHilbertFibreL2 volume (F.approxJet j n)) :=
  actual_compact_Hilbert_product_wavefield_fibre_continuous volume _ (F.approxJetContinuous j n) (F.approxJetCompact j n)

theorem actual_head_fibre_domain_support {Ω : Set E}
    (F : ActualFullSobolevField (volume : Measure Y) d H)
    (hSupp : ∀ n,∃ S : Set E,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,∀ y : Y,
      F.approx n (x,y)=0 ∧ ∀ j,F.approxJet j n (x,y)=0) :
    ∀ n,∃ S : Set E,IsCompact S ∧ S⊆Ω ∧ ∀ x∉S,
      actualHilbertFibreL2 volume (F.approx n) x=0 ∧
        ∀ j,actualHilbertFibreL2 volume (F.approxJet j n) x=0 := by
  intro n
  obtain ⟨S,hS,hSub,hz⟩ := hSupp n
  refine ⟨S,hS,hSub,fun x hx=>?_⟩
  have h0 : (fun y : Y=>F.approx n (x,y))=0 := funext (fun y=>(hz x hx y).1)
  have hj j : (fun y : Y=>F.approxJet j n (x,y))=0 := funext (fun y=>(hz x hx y).2 j)
  have hZero (f : E×Y→H) (h : (fun y=>f (x,y))=0) : actualHilbertFibreL2 volume f x=0 := by
    unfold actualHilbertFibreL2
    rw [h]
    simp
  exact ⟨hZero _ h0,fun j=>hZero _ (hj j)⟩

#print axioms actual_retained_line_compact
#print axioms actual_head_fibre_cartesian_derivative
#print axioms actual_head_fibre_value_continuous
#print axioms actual_head_fibre_jet_continuous
#print axioms actual_head_fibre_domain_support
end LiebFiniteSpinSewing
