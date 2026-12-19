import MakSignedTransferAdapter
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology InnerProductSpace
namespace MakWindow
open WiredTransfer
variable {Ω V E I : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Fintype I] [DecidableEq I] [Countable V] [Countable E]

structure PhysicalFiber (μ : Measure Ω) (X : CutEnv (Ω:=Ω) (V:=V) (E:=E))
    (I : Type*) [Fintype I] [DecidableEq I] where
  slot : Ω→I→E
  active : Set Ω
  choices : Ω→Option (I↪E)
  choose_in : ∀ ω∈active,∃ f, choices ω=some f ∧ ∀ i, f i=slot ω i
  choose_out : ∀ ω∉active,choices ω=none
  sign : Ω→I→ℝ
  signSq : ∀ ω i,(sign ω i)^2=1
  signMeas : ∀ i,Measurable (fun ω => sign ω i)
  B : Ω→V→Finset V
  B₂ : Ω→V→Finset V
  Bmeas : ∀ i j,MeasurableSet {ω | j∈B ω i}
  B₂meas : ∀ i j,MeasurableSet {ω | j∈B₂ ω i}
  symm : ∀ ω x y,y∈B ω x→x∈B ω y
  via : ∀ ω x y,y∈B ω x→B ω y⊆B₂ ω x
  ep : Ω→I→V
  ep_in : ∀ ω i,ep ω i∈B ω (X.o ω)
  ep_edge : ∀ ω i,(X.N ω).head (slot ω i)=ep ω i ∨ (X.N ω).tail (slot ω i)=ep ω i
  faces : ∀ ω∈active,∀ i,(X.N ω).head (slot ω i)∈B ω (X.o ω) ∧ (X.N ω).tail (slot ω i)∈B ω (X.o ω)
  lowAt : ℕ
  below : ∀ R≥lowAt,∀ ω∈active,∀ i,X.lo R ω (slot ω i)

namespace PhysicalFiber
variable {μ : Measure Ω} {X : CutEnv (Ω:=Ω) (V:=V) (E:=E)}
variable (W : PhysicalFiber μ X I)

noncomputable def full : Ω→I→I→ℝ :=
  censorOrient W.active W.sign (fun ω i j => wiredKernel (X.N ω) (W.slot ω i) (W.slot ω j))
noncomputable def reg (ε : ℝ) : Ω→I→I→ℝ :=
  censorOrient W.active W.sign (fun ω i j => regularizedKernel (X.N ω) ε (W.slot ω i) (W.slot ω j))
noncomputable def cut (ε : ℝ) (R D : ℕ) : Ω→I→I→ℝ :=
  censorOrient W.active W.sign (fun ω => retainedCutMatrix (X.N ω) (X.keep R D ω) ε (W.slot ω))
noncomputable def regLoss (_ : PhysicalFiber μ X I) (ε : ℝ) (ω : Ω) (v : V) := incidentProjectionLoss (X.N ω) ε v
noncomputable def tailLoss (_ : PhysicalFiber μ X I) (ε : ℝ) (R D : ℕ) (ω : Ω) (v : V) :=
  2*actualIncidentRetainedLoss (X.N ω) (X.keep R D ω) ε v
noncomputable def removed (_ : PhysicalFiber μ X I) (R D : ℕ) (ω : Ω) (v : V) :=
  degreeBad (fun ω i => (X.inc R ω i).card) D ω v

theorem full_eq_optional : W.full = signedOptionalKernel W.choices W.sign (fun ω => wiredKernel (X.N ω)) := by
  funext ω i j
  by_cases h : ω∈W.active
  · obtain ⟨f,hf,hs⟩ := W.choose_in ω h
    simp [full,censorOrient,signedOptionalKernel,optionalKernel,h,hf,hs]
  · simp [full,censorOrient,signedOptionalKernel,optionalKernel,h,W.choose_out ω h]

theorem reg_eq_optional (ε : ℝ) : W.reg ε =
    signedOptionalKernel W.choices W.sign (fun ω => regularizedKernel (X.N ω) ε) := by
  funext ω i j
  by_cases h : ω∈W.active
  · obtain ⟨f,hf,hs⟩ := W.choose_in ω h
    simp [reg,censorOrient,signedOptionalKernel,optionalKernel,h,hf,hs]
  · simp [reg,censorOrient,signedOptionalKernel,optionalKernel,h,W.choose_out ω h]

theorem measurable_signed (K : Ω→E→E→ℝ)
    (hs : ∀ f,MeasurableSet {ω | W.choices ω=f})
    (hK : ∀ e f,Measurable (fun ω => K ω e f)) :
    Measurable (signedOptionalKernel W.choices W.sign K) := by
  have h := optional_kernel_meas W.choices K hs hK
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  exact ((W.signMeas i).mul (measurable_pi_iff.mp (measurable_pi_iff.mp h i) j)).mul (W.signMeas j)

theorem strong_reg_meas (hs : ∀ f,MeasurableSet {ω | W.choices ω=f}) (ε : ℝ) (hε : 0<ε) :
    AEStronglyMeasurable (W.reg ε) μ := by
  rw [W.reg_eq_optional]
  exact (W.measurable_signed _ hs (measurable_regularized_entry X.N X.mH X.mT X.mC hε)).aestronglyMeasurable

theorem strong_full_meas (hs : ∀ f,MeasurableSet {ω | W.choices ω=f}) :
    AEStronglyMeasurable W.full μ := by
  rw [W.full_eq_optional]
  exact (W.measurable_signed _ hs (measurable_wired_entry X.N X.mH X.mT X.mC)).aestronglyMeasurable

theorem wired_fiber_in_measure [IsFiniteMeasure μ] (hs : ∀ f,MeasurableSet {ω | W.choices ω=f}) :
    TendstoInMeasure μ (fun k => W.reg (εSeq k)) atTop W.full := by
  apply tendstoInMeasure_of_tendsto_ae (fun k => W.strong_reg_meas hs _ (εSeq_pos k))
  apply Filter.Eventually.of_forall
  intro ω
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : ω∈W.active
  · simpa [full,reg,censorOrient,h] using
      (tendsto_const_nhds.mul (((((vertexEval E (W.slot ω i)).continuous.continuousAt).tendsto.comp
        (wired_transfer_strong_limit (X.N ω) (vertexDelta (W.slot ω j)))).comp εSeq_tendsto))).mul_const
        (W.sign ω j)
  · simp [full,reg,censorOrient,h]

theorem projection_view {ε : ℝ} (hε : 0<ε)
    (hMass : ∀ (t : ℝ) (M : ℕ),
      (∫⁻ ω,∑' j,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal t≤W.regLoss ε ω v) M ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal t≤W.regLoss ε ω v) M ω i (X.o ω) ∂μ) :
    WindowVisibility μ W.full (W.reg ε) W.B W.B₂ X.o W.ep (W.regLoss ε) := by
  have hM (o : Ω→V) (ho : ∀ i,MeasurableSet {ω | o ω=i}) :=
    projection_incident_meas X.N o ho X.mH X.mT X.mC hε
  exact (actual_projection_visibility μ X.N W.B W.B₂ X.o W.slot W.ep hε
    W.symm W.via W.ep_in W.ep_edge (hM X.o X.mO)
    (fun t M => measured_window_event W.B W.B₂ X.o (W.regLoss ε) W.Bmeas W.B₂meas X.mO
      (fun i => hM (fun _ => i) (fun _ => MeasurableSet.const _)) _ M) hMass).censorOrient W.active W.sign W.signSq

end PhysicalFiber
end MakWindow

namespace MakWindow
open WiredTransfer
variable {Ω V E I : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Fintype I] [DecidableEq I] [Countable V] [Countable E]
variable {μ : Measure Ω} {X : CutEnv (Ω:=Ω) (V:=V) (E:=E)}
namespace PhysicalFiber
variable (W : PhysicalFiber μ X I)

theorem deletion_view (R D : ℕ) (hR : W.lowAt≤R) {ε : ℝ} (hε : 0<ε)
    (t : ℝ) (ht : 0<t) (M : ℕ)
    (hMass : ∀ (τ : ℝ) (M : ℕ),
      (∫⁻ ω,∑' j,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal τ≤W.tailLoss ε R D ω v) M ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,windowBadMass W.B W.B₂ (fun ω v => ENNReal.ofReal τ≤W.tailLoss ε R D ω v) M ω i (X.o ω) ∂μ)
    (hDegMass : (∫⁻ ω,∑' j,windowBadMass W.B W.B₂ (fun ω v => 1≤W.removed R D ω v) M ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,windowBadMass W.B W.B₂ (fun ω v => 1≤W.removed R D ω v) M ω i (X.o ω) ∂μ) :
    let z := μ {ω | M<(W.B₂ ω (X.o ω)).card}
    let err := ∫⁻ ω,W.tailLoss ε R D ω (X.o ω) ∂μ
    let gone := ∫⁻ ω,W.removed R D ω (X.o ω) ∂μ
    μ {ω | t≤dist (W.reg ε ω) (W.cut ε R D ω)} ≤
      (z+z)+(M:ℝ≥0∞)*(gone+err/ENNReal.ofReal t) :=
  physical_censored_deletion_window μ X R D W.slot W.ep W.B W.B₂ W.Bmeas W.B₂meas
    W.symm W.via W.ep_in W.ep_edge W.active W.sign W.signSq (W.below R hR) W.faces hε t ht M hMass hDegMass

theorem genuine_fiber_transfer [IsFiniteMeasure μ] (mark : Ω→E→Bool)
    (env : {m : MeasurableSpace Ω // m≤mΩ})
    (hChoice : ∀ f,@MeasurableSet Ω env.val {ω | W.choices ω=f})
    (hMark : ∀ e,@Measurable Ω Bool mΩ inferInstance (fun ω => mark ω e))
    (hLaw : @HasConditionalTransfer E _ Ω mΩ μ mark (fun ω => wiredKernel (X.N ω)) env.val)
    (hKb : ∀ ω A,|minor A (wiredKernel (X.N ω))|≤1) :
    @HasConditionalTransfer I _ Ω mΩ μ (optionalMark W.choices mark) W.full env.val := by
  letI : MeasurableSpace Ω := mΩ
  rw [W.full_eq_optional]
  exact HasConditionalTransfer.signed_optional μ mark _ env.val env.property hLaw hMark
    (measurable_wired_entry X.N X.mH X.mT X.mC) hKb W.choices W.sign W.signSq hChoice

theorem fiber_minor_bound (hKb : ∀ ω A,|minor A (wiredKernel (X.N ω))|≤1)
    (ω : Ω) (A : Finset I) : |minor A (W.full ω)|≤1 := by
  rw [W.full_eq_optional,signed_optional_minor _ _ _ W.signSq]
  exact optional_minor_bound _ _ hKb ω A

theorem fiber_minor_integrable [IsFiniteMeasure μ]
    (hChoice : ∀ f,MeasurableSet {ω | W.choices ω=f})
    (hKb : ∀ ω A,|minor A (wiredKernel (X.N ω))|≤1)
    (A : Finset I) : Integrable (fun ω => minor A (W.full ω)) μ := by
  apply (integrable_const (1:ℝ)).mono'
    ((minor_continuous A).comp_aestronglyMeasurable (W.strong_full_meas hChoice))
  exact Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact W.fiber_minor_bound hKb ω A

end PhysicalFiber
end MakWindow

namespace MakWindow
open WiredTransfer
variable {Ω V E I : Type*} [mΩ : MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Fintype I] [DecidableEq I] [Countable V] [Countable E]
variable {μ : Measure Ω} {X : CutEnv (Ω:=Ω) (V:=V) (E:=E)}
theorem PhysicalFiber.strong_cut_meas (W : PhysicalFiber μ X I)
    (hs : ∀ f,MeasurableSet {ω | W.choices ω=f}) (R D : ℕ) {ε : ℝ} (hε : 0<ε) :
    AEStronglyMeasurable (W.cut ε R D) μ := by
  classical
  let P := X.keep R D
  let K (ω : Ω) (e f : E) := if P ω e ∧ P ω f then
    ⟪incidence (X.N ω) e,vertexResolvent (subNetwork (X.N ω) (P ω)) ε (incidence (X.N ω) f)⟫_ℝ
    else 0
  have hK (e f) : Measurable (fun ω => K ω e f) := Measurable.ite
    ((X.measurable_keep R D e).inter (X.measurable_keep R D f))
    (masked_incidence_pair_measurable X.N P (X.measurable_keep R D) X.mH X.mT X.mC hε e f)
    measurable_const
  have he : W.cut ε R D = signedOptionalKernel W.choices W.sign K := by
    funext ω i j
    by_cases h : ω∈W.active
    · obtain ⟨f,hf,hs⟩ := W.choose_in ω h
      simp only [PhysicalFiber.cut,censorOrient,if_pos h,signedOptionalKernel,optionalKernel,hf,hs]
      congr 2
      unfold retainedCutMatrix K
      split_ifs with hh
      · exact regularized_kernel_is_transfer_current _ hε _ _
      · rfl
    · simp [PhysicalFiber.cut,censorOrient,signedOptionalKernel,optionalKernel,h,W.choose_out ω h]
  rw [he]
  exact (W.measurable_signed K hs hK).aestronglyMeasurable

end MakWindow
