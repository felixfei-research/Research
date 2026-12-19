import MakFiberLimit
open MeasureTheory Set Filter Finset
open scoped ENNReal
namespace MakWindow
open WiredTransfer
variable {Ω V E I : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]
    [Fintype I] [Countable V] [Countable E]

noncomputable def degreeBad (d : Ω→V→ℕ) (D : ℕ) (ω : Ω) (i : V) : ℝ≥0∞ :=
  if D<d ω i then 1 else 0

theorem physical_censored_deletion_window
    (μ : Measure Ω) (X : CutEnv (Ω:=Ω) (V:=V) (E:=E))
    (R D : ℕ) (slot : Ω→I→E) (ep : Ω→I→V)
    (B B₂ : Ω→V→Finset V) (hBmem : ∀ i j,MeasurableSet {ω | j∈B ω i})
    (hB₂mem : ∀ i j,MeasurableSet {ω | j∈B₂ ω i})
    (hSym : ∀ ω x y,y∈B ω x→x∈B ω y)
    (hVia : ∀ ω x y,y∈B ω x→B ω y⊆B₂ ω x)
    (hB : ∀ ω i,ep ω i∈B ω (X.o ω))
    (hEp : ∀ ω i,(X.N ω).head (slot ω i)=ep ω i ∨ (X.N ω).tail (slot ω i)=ep ω i)
    (active : Set Ω) (s : Ω→I→ℝ) (hs : ∀ ω i,(s ω i)^2=1)
    (hLow : ∀ ω∈active,∀ i,X.lo R ω (slot ω i))
    (hSlot : ∀ ω∈active,∀ i,(X.N ω).head (slot ω i)∈B ω (X.o ω) ∧
      (X.N ω).tail (slot ω i)∈B ω (X.o ω))
    {ε : ℝ} (hε : 0<ε) (t : ℝ) (ht : 0<t) (M : ℕ)
    (hMass : let err ω v := 2*actualIncidentRetainedLoss (X.N ω) (X.keep R D ω) ε v
      ∀ (τ : ℝ) (M : ℕ),
      (∫⁻ ω,∑' j,windowBadMass B B₂ (fun ω v => ENNReal.ofReal τ≤err ω v) M ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,windowBadMass B B₂ (fun ω v => ENNReal.ofReal τ≤err ω v) M ω i (X.o ω) ∂μ)
    (hDegMass : let bad ω v := (1:ℝ≥0∞)≤degreeBad (fun ω i => (X.inc R ω i).card) D ω v
      (∫⁻ ω,∑' j,windowBadMass B B₂ bad M ω (X.o ω) j ∂μ) =
      ∫⁻ ω,∑' i,windowBadMass B B₂ bad M ω i (X.o ω) ∂μ) :
    let K ω i j := regularizedKernel (X.N ω) ε (slot ω i) (slot ω j)
    let Q ω := retainedCutMatrix (X.N ω) (X.keep R D ω) ε (slot ω)
    let z := μ {ω | M<(B₂ ω (X.o ω)).card}
    let err := ∫⁻ ω,2*actualIncidentRetainedLoss (X.N ω) (X.keep R D ω) ε (X.o ω) ∂μ
    let gone := ∫⁻ ω,degreeBad (fun ω i => (X.inc R ω i).card) D ω (X.o ω) ∂μ
    μ {ω | t≤dist (censorOrient active s K ω) (censorOrient active s Q ω)} ≤
      (z+z)+(M:ℝ≥0∞)*(gone+err/ENNReal.ofReal t) := by
  classical
  let K ω i j := regularizedKernel (X.N ω) ε (slot ω i) (slot ω j)
  let Q ω := retainedCutMatrix (X.N ω) (X.keep R D ω) ε (slot ω)
  let err ω v := 2*actualIncidentRetainedLoss (X.N ω) (X.keep R D ω) ε v
  let db := degreeBad (fun ω i => (X.inc R ω i).card) D
  let good ω := ω∈active → ∀ i,X.keep R D ω (slot ω i)
  have errM (o : Ω→V) (ho : ∀ i,MeasurableSet {ω | o ω=i}) : Measurable (fun ω => err ω (o ω)) :=
    measurable_const.mul (retained_incident_loss_meas X.N (X.keep R D) o ho
      (X.measurable_keep R D) X.mH X.mT X.mC hε)
  have degM (o : Ω→V) (ho : ∀ i,MeasurableSet {ω | o ω=i}) : Measurable (fun ω => db ω (o ω)) :=
    Measurable.ite (measurableSet_lt measurable_const
      (actual_star_degree_measurable X.N (X.lo R) (X.inc R) o (X.inc_exact R) (X.mLo R) X.mH X.mT ho))
      measurable_const measurable_const
  have hRV := retained_visibility μ X.N (X.keep R D) slot B B₂ X.o ep hε hSym hVia hB hEp
    (errM X.o X.mO)
    (fun τ M => measured_window_event B B₂ X.o err hBmem hB₂mem X.mO
      (fun i => errM (fun _ => i) (fun _ => MeasurableSet.const _)) _ M) hMass
  have hV := hRV.censorOrient active s hs
  let goodK := fun ω => @ite (I→I→ℝ) (good ω) (Classical.propDecidable _)
    (censorOrient active s Q ω) (censorOrient active s K ω)
  have heq : goodK =
        censorOrient active s (fun ω => if ∀ i,X.keep R D ω (slot ω i) then Q ω else K ω) := by
    funext ω i j
    by_cases ha : ω∈active <;> by_cases hP : ∀ i,X.keep R D ω (slot ω i) <;>
      simp [goodK,censorOrient,good,ha,hP]
  have hv : WindowVisibility μ goodK (censorOrient active s K) B B₂ X.o ep err := by
    rw [heq]
    exact hV
  have hSub : {ω | ¬good ω} ⊆ {ω | ∃ j∈B ω (X.o ω),(1:ℝ≥0∞)≤db ω j} := by
    intro ω hω
    have ha : ω∈active := by by_contra ha; exact hω fun ha' => (ha ha').elim
    have hn : ¬∀ i,X.keep R D ω (slot ω i) := fun h => hω fun _ => h
    obtain ⟨j,hj,hD⟩ := missing_observed_edge_high_degree (X.N ω) (X.lo R ω)
      (fun i => (X.inc R ω i).card) D (B ω (X.o ω)) (slot ω) (hLow ω ha) (hSlot ω ha) hn
    exact ⟨j,hj,by simp [db,degreeBad,hD]⟩
  have hLost := rooted_window_bad_probability μ X.o B B₂ hSym hVia db 1
    (by norm_num) (by norm_num) (degM X.o X.mO) M
    (measured_window_event B B₂ X.o db hBmem hB₂mem X.mO
       (fun i => degM (fun _ => i) (fun _ => MeasurableSet.const _)) 1 M) hDegMass
  have hD := good_window_kernel_compare_rev (censorOrient active s K)
    (censorOrient active s Q) good B B₂ X.o ep err hv M ht
  dsimp only
  refine hD.trans ?_
  have hh := (measure_mono hSub).trans hLost
  rw [div_one] at hh
  exact (add_le_add_right hh _).trans_eq (by rw [mul_add,add_assoc,add_assoc]; congr 1; exact add_left_comm _ _ _)
end MakWindow
