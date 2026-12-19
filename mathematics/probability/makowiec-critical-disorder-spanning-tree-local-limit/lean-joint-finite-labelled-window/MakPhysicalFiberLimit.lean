import MakFiberViewData
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] [Fintype I] [DecidableEq I]
variable {V E : ℕ→Type*} {V₀ E₀ : Type*}
variable [∀ n,DecidableEq (V n)] [∀ n,DecidableEq (E n)] [DecidableEq V₀] [DecidableEq E₀]
variable [∀ n,Countable (V n)] [∀ n,Countable (E n)] [Countable V₀] [Countable E₀]

structure FiberMassIdentities {V E : Type*} [DecidableEq V] [DecidableEq E]
    (μ : Measure Ω) (X : CutEnv (Ω:=Ω) (V:=V) (E:=E)) (W : PhysicalFiber μ X I) : Prop where
  projection : ∀ k (t : ℝ) (M : ℕ),
    (∫⁻ ω,∑' j,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal t≤W.regLoss (εSeq k) ω v) M ω (X.o ω) j ∂μ) =
     ∫⁻ ω,∑' i,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal t≤W.regLoss (εSeq k) ω v) M ω i (X.o ω) ∂μ
  deletion : ∀ k R D (t : ℝ) (M : ℕ),
    (∫⁻ ω,∑' j,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal t≤W.tailLoss (εSeq k) R D ω v) M ω (X.o ω) j ∂μ) =
     ∫⁻ ω,∑' i,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal t≤W.tailLoss (εSeq k) R D ω v) M ω i (X.o ω) ∂μ
  high : ∀ R D (M : ℕ),
    (∫⁻ ω,∑' j,windowBadMass W.B W.B₂ (fun ω v => 1≤W.removed R D ω v) M ω (X.o ω) j ∂μ) =
     ∫⁻ ω,∑' i,windowBadMass W.B W.B₂ (fun ω v => 1≤W.removed R D ω v) M ω i (X.o ω) ∂μ

theorem joint_physical_fiber_limit
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ∀ n,CutEnv (Ω:=Ω) (V:=V n) (E:=E n)) (Y : CutEnv (Ω:=Ω) (V:=V₀) (E:=E₀))
    (W : ∀ n,PhysicalFiber μ (X n) I) (W₀ : PhysicalFiber μ Y I)
    (hM : ∀ n,FiberMassIdentities μ (X n) (W n)) (hM₀ : FiberMassIdentities μ Y W₀)
    (minR : ℕ) (hR : ∀ n,(W n).lowAt≤minR) (hR₀ : W₀.lowAt≤minR)
    (hCut : ∀ k R D,minR≤R → TendstoInMeasure μ
       (fun n => (W n).cut (εSeq k) R D) atTop (W₀.cut (εSeq k) R D))
    (hSize : ∀ δ>(0:ℝ≥0∞),∃ M,μ {ω | M<(W₀.B₂ ω (Y.o ω)).card}≤δ ∧
      ∀ᶠ n in atTop,μ {ω | M<((W n).B₂ ω ((X n).o ω)).card}≤δ)
    (hReg : ∀ δ>(0:ℝ≥0∞),∀ᶠ k in atTop,∀ᶠ n in atTop,
      (∫⁻ ω,(W n).regLoss (εSeq k) ω ((X n).o ω) ∂μ)≤δ)
    (hSmall : ∀ k δ,0<δ → ∃ R≥minR,∃ D,
      (∫⁻ ω,W₀.removed R D ω (Y.o ω) ∂μ)≤δ ∧
      (∫⁻ ω,W₀.tailLoss (εSeq k) R D ω (Y.o ω) ∂μ)≤δ ∧
      ∀ᶠ n in atTop,
        (∫⁻ ω,(W n).removed R D ω ((X n).o ω) ∂μ)≤δ ∧
        (∫⁻ ω,(W n).tailLoss (εSeq k) R D ω ((X n).o ω) ∂μ)≤δ)
    (mark : ∀ n,Ω→E n→Bool) (mark₀ : Ω→E₀→Bool)
    (env : ℕ→{m : MeasurableSpace Ω // m≤mΩ}) (env₀ : {m : MeasurableSpace Ω // m≤mΩ})
    (hChoice : ∀ n f,@MeasurableSet Ω (env n).val {ω | (W n).choices ω=f})
    (hChoice₀ : ∀ f,@MeasurableSet Ω env₀.val {ω | W₀.choices ω=f})
    (hmark : ∀ n i,Measurable (fun ω => mark n ω i))
    (hmark₀ : ∀ i,Measurable (fun ω => mark₀ ω i))
    (hLaw : ∀ n,@HasConditionalTransfer (E n) _ Ω mΩ μ (mark n) (fun ω => wiredKernel ((X n).N ω)) (env n).val)
    (hLaw₀ : @HasConditionalTransfer E₀ _ Ω mΩ μ mark₀ (fun ω => wiredKernel (Y.N ω)) env₀.val)
    (hKb : ∀ n ω A,|minor A (wiredKernel ((X n).N ω))|≤1)
    (hKb₀ : ∀ ω A,|minor A (wiredKernel (Y.N ω))|≤1)
    (f : ℕ→Ω→ℝ) (f₀ : Ω→ℝ) (C : ℝ) (hC : 0≤C)
    (hF : ∀ n,@Measurable Ω ℝ (env n).val inferInstance (f n))
    (hF₀ : @Measurable Ω ℝ env₀.val inferInstance f₀)
    (hB : ∀ n ω,|f n ω|≤C) (hB₀ : ∀ ω,|f₀ ω|≤C)
    (hTf : ∀ᵐ ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (f₀ ω)))
    (A D : Finset I) :
    let g n := optionalMark (W n).choices (mark n)
    let g₀ := optionalMark W₀.choices mark₀
    Tendsto (fun n => ∫ ω,f n ω * oneIf (includes (g n) A ω ∧ absent (g n) D ω) ∂μ)
      atTop (𝓝 (∫ ω,f₀ ω * oneIf (includes g₀ A ω ∧ absent g₀ D ω) ∂μ)) := by
  classical
  let rr (m : ℕ) := minR+(Nat.unpair m).1
  let dd (m : ℕ) := (Nat.unpair m).2
  let K n := (W n).full
  let Kε k n := (W n).reg (εSeq k)
  let K₀ := W₀.full
  let K₀ε k := W₀.reg (εSeq k)
  let Q k m n := (W n).cut (εSeq k) (rr m) (dd m)
  let Q₀ k m := W₀.cut (εSeq k) (rr m) (dd m)
  have hr (m : ℕ) : minR≤rr m := Nat.le_add_right _ _
  have hChoiceM n u : MeasurableSet {ω | (W n).choices ω=u} := (env n).property _ (hChoice n u)
  have hChoiceM₀ u : MeasurableSet {ω | W₀.choices ω=u} := env₀.property _ (hChoice₀ u)
  refine fiber_from_visible_errors K Kε K₀ K₀ε Q Q₀
    (fun k m => hCut k _ _ (hr m)) (fun n => (W n).B) (fun n => (W n).B₂) (fun n => (X n).o)
    (fun n => (W n).ep) (fun k n => (W n).regLoss (εSeq k))
    (fun k n => (W n).projection_view (εSeq_pos k) ((hM n).projection k))
    hReg (W₀.wired_fiber_in_measure hChoiceM₀)
    (fun M n => μ {ω | M<((W n).B₂ ω ((X n).o ω)).card})
    (fun M => μ {ω | M<(W₀.B₂ ω (Y.o ω)).card}) hSize (fun _ _ => rfl)
    (fun m n => ∫⁻ ω,(W n).removed (rr m) (dd m) ω ((X n).o ω) ∂μ)
    (fun m => ∫⁻ ω,W₀.removed (rr m) (dd m) ω (Y.o ω) ∂μ)
    (fun k m n => ∫⁻ ω,(W n).tailLoss (εSeq k) (rr m) (dd m) ω ((X n).o ω) ∂μ)
    (fun k m => ∫⁻ ω,W₀.tailLoss (εSeq k) (rr m) (dd m) ω (Y.o ω) ∂μ)
    ?_ (fun k m n M t ht => (W n).deletion_view _ _ ((hR n).trans (hr m)) (εSeq_pos k)
      t ht M ((hM n).deletion k _ _) ((hM n).high _ _ M))
    (fun k m M t ht => by
      simpa only [dist_comm] using (W₀.deletion_view _ _ (hR₀.trans (hr m)) (εSeq_pos k)
        t ht M (hM₀.deletion k _ _) (hM₀.high _ _ M)))
    (fun n => optionalMark (W n).choices (mark n)) (optionalMark W₀.choices mark₀)
    (fun n => (env n).val) env₀.val (fun n => (env n).property) env₀.property
    (fun n i => optional_projection_entry_meas (W n).choices (mark n) (hChoiceM n) (hmark n) i)
    (fun i => optional_projection_entry_meas W₀.choices mark₀ hChoiceM₀ hmark₀ i)
    (fun n => (W n).genuine_fiber_transfer (mark n) (env n) (hChoice n) (hmark n) (hLaw n) (hKb n))
    (W₀.genuine_fiber_transfer mark₀ env₀ hChoice₀ hmark₀ hLaw₀ hKb₀)
    (fun n => (W n).strong_full_meas (hChoiceM n))
    (fun n A => (W n).fiber_minor_integrable (hChoiceM n) (hKb n) A)
    (fun A => W₀.fiber_minor_integrable hChoiceM₀ hKb₀ A)
    (fun n A => Eventually.of_forall fun ω => (W n).fiber_minor_bound (hKb n) ω A)
    (fun A => Eventually.of_forall fun ω => W₀.fiber_minor_bound hKb₀ ω A)
    f f₀ C hC hF hF₀ hB hB₀ hTf A D
  intro k δ hδ
  obtain ⟨R,hR,D,hg,he,hn⟩ := hSmall k δ hδ
  refine ⟨Nat.pair (R-minR) D,?_⟩
  simpa [rr,dd,Nat.unpair_pair,Nat.add_sub_of_le hR] using And.intro hg (And.intro he hn)
end MakWindow
