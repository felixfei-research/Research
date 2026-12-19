import MakActualSampledModels
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω V E : Type*} [MeasurableSpace Ω] [DecidableEq V] [DecidableEq E]

theorem Near.mono_rel_off_diagonal {G H : V→V→Prop} {o x : V} {r : ℕ} (p : Near G o r x)
    (h : ∀ a b,a≠b→G a b→H a b) : Near H o r x := by
  induction p with
  | zero => exact .zero
  | stay _ hi => exact .stay hi
  | @step j x y p hp hi =>
    by_cases he : x=y
    · exact he ▸ Near.stay hi
    · exact .step hi (h x y he hp)

theorem complete_cost_near_walkBall [Fintype V] (c : Sym2 V→ℝ) (b S : ℝ)
    (o a : V) (j : ℕ) :
    Near (costAdj (completeConductanceNetwork c b) c S) o j a ↔ a∈walkBall (completeCutGraph c S) j o := by
  rw [mem_walkBall,←near_graph_walk_iff]
  constructor
  · intro h
    apply h.mono_rel_off_diagonal
    rintro x y hxy ⟨f,hf,hL⟩
    exact ⟨hxy,(complete_joins c b x y f).mp ((endpoints_iff_joins _ _ _ _).mp hf) ▸ hL⟩
  · intro h
    apply h.mono_rel
    rintro x y hxy
    obtain ⟨f,hf,h⟩ := (complete_cut_joins c b S x y).mp hxy
    exact ⟨f,(endpoints_iff_joins _ _ _ _).mpr h,hf.2⟩

theorem pwit_cost_near_windowBall (g : PWVertex→ℕ→ℝ) (b S : ℝ)
    (hs : ∀ v,Summable (fun k => Real.exp (-b*pwCost g (v,k))))
    (arr : ∀ v,Tendsto (fun k => pwCost g (v,k)) atTop atTop) (o a : PWVertex) (j : ℕ) :
    Near (costAdj (pwNetwork g b hs) (pwCost g) S) o j a ↔
      a∈actualWindowBall (pwCostGraph g S) (pwCostGraph_localfinite g S arr) j o := by
  rw [actual_windowBall_iff,←near_graph_walk_iff]
  constructor
  · intro h
    apply h.mono_rel
    rintro x y ⟨f,hf,hL⟩
    exact ⟨f,hL,(endpoints_iff_joins _ _ _ _).mp hf⟩
  · intro h
    apply h.mono_rel
    rintro x y ⟨f,hL,hf⟩
    exact ⟨f,(endpoints_iff_joins _ _ _ _).mpr hf,hL⟩

def SampledNetworkView.rootBad (X : SampledNetworkView Ω V E) (S : ℕ) (ω : Ω) (v : V) : Prop :=
  ∃ f,((X.N ω).head f=v ∨ (X.N ω).tail f=v) ∧ X.marks ω f=true ∧ S<X.label ω f

theorem finite_root_bad_count (μ : Measure Ω) (X : SampledNetworkView Ω V E)
    (S : ℕ) (hP : MeasurableSet {ω | X.rootBad S ω (X.o ω)}) :
    μ {ω | X.rootBad S ω (X.o ω)} ≤ ∫⁻ ω,sampledLongCount X.N
      (fun ω f => S<X.label ω f) X.marks X.o ω ∂μ := by
  classical
  rw [←lintegral_indicator_one hP]
  apply lintegral_mono
  intro ω
  by_cases hw : X.rootBad S ω (X.o ω)
  · obtain ⟨f,hf,hm,hL⟩ := hw
    rw [indicator_of_mem (show ω∈{ω | X.rootBad S ω (X.o ω)} from ⟨f,hf,hm,hL⟩)]
    have ht : (if ((S:ℝ)<X.label ω f ∧ ((X.N ω).head f=X.o ω ∨ (X.N ω).tail f=X.o ω)) ∧
      X.marks ω f=true then (1:ℝ≥0∞) else 0)=1 := if_pos ⟨⟨hL,hf⟩,hm⟩
    change (1:ℝ≥0∞)≤_
    rw [←ht]
    exact ENNReal.le_tsum f
  · rw [indicator_of_notMem (show ω∉{ω | X.rootBad S ω (X.o ω)} from hw)]
    exact zero_le _

end MakWindow
