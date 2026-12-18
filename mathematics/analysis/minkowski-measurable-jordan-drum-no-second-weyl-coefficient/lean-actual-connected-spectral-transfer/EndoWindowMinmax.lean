import EndoShrinkingTrace
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped ENNReal InnerProductSpace BigOperators
open Set MeasureTheory Filter Topology Finset
noncomputable section
namespace EndoConnected

variable {H E K B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [MeasurableSpace B] {μ : Measure B} [IsFiniteMeasure μ]

def RellichTrace (J : H→L[ℝ] E) (T : H→L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ (u : ℕ→H), (∃ b : ℝ, ∀ n, ‖u n‖≤b) →
    ∃ (φ : ℕ→ℕ) (v : H), StrictMono φ ∧
      Tendsto (fun n => J (u (φ n))) atTop (𝓝 (J v)) ∧
      Tendsto (fun n => T (u (φ n))) atTop (𝓝 (T v)) ∧
      WeakSeq (fun n => u (φ n)) v

theorem finite_rellich_trace (J : H→L[ℝ] E) (T : H→L[ℝ] Lp ℝ 2 μ)
    (hc : RellichTrace J T) (d : ℕ) (u : ℕ→Fin d→H)
    (hu : ∀ i, ∃ b : ℝ, ∀ n, ‖u n i‖≤b) :
    ∃ (φ : ℕ→ℕ) (v : Fin d→H), StrictMono φ ∧ ∀ i,
      Tendsto (fun n => J (u (φ n) i)) atTop (𝓝 (J (v i))) ∧
      Tendsto (fun n => T (u (φ n) i)) atTop (𝓝 (T (v i))) ∧
      WeakSeq (fun n=>u (φ n) i) (v i) := by
  induction d with
  | zero =>
    exact ⟨id,Fin.elim0,strictMono_id,fun i=>Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨φ,v,hφ,hv⟩ := ih (fun n i=>u n i.succ) (fun i=>hu i.succ)
    obtain ⟨b,hb⟩ := hu 0
    obtain ⟨ψ,w,hψ,hJ,hT,hW⟩ := hc (fun n=>u (φ n) 0) ⟨b,fun n=>hb (φ n)⟩
    refine ⟨φ∘ψ,Fin.cons w v,hφ.comp hψ,?_⟩
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ⟨hJ,hT,hW⟩
    · obtain ⟨hJ',hT',hW'⟩ := hv j
      exact ⟨hJ'.comp hψ.tendsto_atTop,hT'.comp hψ.tendsto_atTop,fun L=>(hW' L).comp hψ.tendsto_atTop⟩

def TraceIn (T : H→L[ℝ] Lp ℝ 2 μ) (W : Set B) (u : H) : Prop :=
  ∀ᵐ x ∂μ, x∉W → T u x=0

def Admissible (J : H→L[ℝ] E) (G : H→L[ℝ] K) (T : H→L[ℝ] Lp ℝ 2 μ)
    (W : Set B) (t : ℝ) (d : ℕ) : Prop :=
  ∃ u : Fin d→H, Orthonormal ℝ (J ∘ u) ∧ (∀ i, TraceIn T W (u i)) ∧
    (∀ a : Fin d→ℝ, ‖G (∑ i, a i • u i)‖^2≤t*(∑ i,(a i)^2))

theorem admissible_mono (J : H→L[ℝ] E) (G : H→L[ℝ] K) (T : H→L[ℝ] Lp ℝ 2 μ)
    {A B : Set B} (hAB : A⊆B) (t : ℝ) (d : ℕ) : Admissible J G T A t d → Admissible J G T B t d := by
  rintro ⟨u,hJ,hT,hG⟩
  refine ⟨u,hJ,fun i=>?_,hG⟩
  filter_upwards [hT i] with x hx
  exact fun hb=>hx (fun ha=>hb (hAB ha))

theorem shrinking_window_admissible_limit (J : H→L[ℝ] E) (G : H→L[ℝ] K)
    (T : H→L[ℝ] Lp ℝ 2 μ) (hc : RellichTrace J T)
    (L : ℝ) (hL : 0≤L) (hGraph : ∀ u, ‖u‖≤L*(‖J u‖+‖G u‖))
    (W : ℕ→Set B) (hW : Tendsto (fun n => μ (W n)) atTop (𝓝 0))
    (t : ℝ) (ht : 0≤t) (d : ℕ)
    (h : ∀ n, Admissible J G T (W n) t d) : Admissible J G T ∅ t d := by
  choose u huOrth huTrace huEnergy using h
  have hOne (n : ℕ) (i : Fin d) : ‖J (u n i)‖=1 := (huOrth n).1 i
  have hG (n : ℕ) (i : Fin d) : ‖G (u n i)‖≤Real.sqrt t := by
    have hh := huEnergy n (fun j => if j=i then 1 else 0)
    classical
    simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      apply_ite,one_pow,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,mul_one] at hh
    have hh' : (∑ j : Fin d, (if j=i then (1:ℝ) else 0)^2)=1 := by
      rw [Finset.sum_eq_single i (fun j _ h=>by simp [h]) (by simp)]
      simp
    rw [hh',mul_one] at hh
    exact (Real.le_sqrt (norm_nonneg _) ht).2 hh
  obtain ⟨φ,v,hφ,hv⟩ := finite_rellich_trace J T hc d u
    (fun i=>⟨L*(1+Real.sqrt t),fun n=>(hGraph _).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((hOne n i).le) (hG n i)) hL)⟩)
  refine ⟨v,?_,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    have hi := (hv i).1
    have hj := (hv j).1
    have hIJ := Filter.Tendsto.inner (𝕜:=ℝ) hi hj
    have heq : (fun n => ⟪J (u (φ n) i),J (u (φ n) j)⟫_ℝ) = (fun _ => if i=j then 1 else 0) := by
      funext n
      exact (orthonormal_iff_ite.mp (huOrth (φ n))) i j
    rw [heq] at hIJ
    exact (tendsto_nhds_unique tendsto_const_nhds hIJ).symm
  · intro i
    have hZero : T (v i)=0 := shrinking_trace_is_zero μ (W∘φ) (hW.comp hφ.tendsto_atTop)
      _ _ (hv i).2.1 (fun n=>huTrace (φ n) i)
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    intro _
    rw [hZero]
    exact hx
  · intro a
    let b := Real.sqrt (t*(∑ i,(a i)^2))
    have hb0 : 0≤t*(∑ i,(a i)^2) := mul_nonneg ht (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    have hh := weak_norm_le_bound (fun n=>∑ i,a i • u (φ n) i) (∑ i,a i • v i)
      (weak_linear_combo _ _ (fun i=>(hv i).2.2) a) G b (Real.sqrt_nonneg _)
      (fun n=>(Real.le_sqrt (norm_nonneg _) hb0).2 (huEnergy (φ n) a))
    exact (Real.le_sqrt (norm_nonneg _) hb0).1 hh

#print axioms shrinking_window_admissible_limit
end EndoConnected
