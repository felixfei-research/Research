import LiebActualSlackValueData

/-! The actual manuscript U_alpha physical wavefunction has the
supported Dirichlet graph with its literal weighted product rule at
every fixed positive slack. Smooth all-slot graphs converge in all
jets, using real density-node locality and weighted denominator
removal, so the previous R29 candidate is now an actual graph. -/
set_option maxHeartbeats 2200000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s

theorem actual_unregularized_all_slot_graph (Ω : Set X)
    (F : ActualPhysicalConfigApprox N d V) (hF : ActualConfigDirichletSupported Ω F)
    (r t : ActualPhysicalRootApprox d) (hr : ∀ x,0≤r.f x) (ht : ∀ x,0≤t.f x)
    (hR : ∀ᵐ x ∂volume,(r.f x)^2=actualSpinPhysicalDensity F.value x)
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ σ,∀ᵐ x ∂volume,∀ b:A,F.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F.value x b)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (α : J→Fin 2) :
    ActualConfigDirichletGraph Ω (actualPhysicalWeightedProduct (actualSlackPhysicalFactors δ r t α) F)
      (actualPhysicalWeightedProductJet r.f (actualSlackPhysicalFactors δ r t α) (actualSlackPhysicalNumerators δ r t α) F) := by
  let ε (n:ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε n : 0<ε n := by unfold ε; positivity
  have hεL : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a n j := actualSmoothSlackValue δ (ε n) (ε n) r t (α j)
  let a0 j := actualUnregularizedSlackValue δ r t (α j)
  let D n (i:I) := actualSmoothWeightedJet δ (ε n) (ε n) r t (α i.1) i.2
  let D0 (i:I) := actualUnregularizedWeightedJet δ r t (α i.1) i.2
  have hSym (σ : Equiv.Perm J) : ∀ᵐ x ∂volume,‖F.value (actualPhysicalPermute σ x)‖=‖F.value x‖ := by
    filter_upwards [hLaw σ] with x hx
    exact actual_spin_norm_unit_relabel σ (F.value x) (F.value (actualPhysicalPermute σ x)) (sgn σ) (hs σ) hx
  have ha n j := actual_smooth_slack_value_data δ (ε n) (ε n) hδ hδ1 (hε n) (hε n) r t (α j)
  have ha0 j := actual_unregularized_slack_value_data δ hδ hδ1 r t hr ht (α j)
  have hd n (i:I) := actual_smooth_slack_weighted_jet_data δ (ε n) (ε n) hδ hδ1 (hε n) (hε n) le_rfl r t hr (α i.1) i.2
  have hd0 (i:I) := actual_unregularized_slack_jet_data δ hδ hδ1 r t hr ht (α i.1) i.2
  have hLim j := actual_smooth_slack_weighted_removal δ hδ hδ1 ε ε hε hε (fun _=>le_rfl) hεL hεL r t hr ht (α j) 0
  have hJLim (i:I) := actual_smooth_slack_weighted_removal δ hδ hδ1 ε ε hε hε (fun _=>le_rfl) hεL hεL r t hr ht (α i.1) i.2
  have hPt j : ∀ᵐ x ∂volume,r.f x≠0→Tendsto (fun n=>a n j x) atTop (𝓝 (a0 j x)) :=
    (hLim j).1.mono fun _ hx _=>hx
  have hStrong := actual_weighted_product_value_jet_strong (fun _ : ℕ=>F) F (fun _=>r.f) r.f a a0 D D0
    (fun _=>r.fMeasure) r.fMeasure (fun n j=>(ha n j).1) (fun j=>(ha0 j).1)
    (fun n j=>(ha n j).2) (fun j=>(ha0 j).2) hPt
    (fun n i=>(hd n i).1) (fun i=>(hd0 i).1) (fun n i=>(hd n i).2.1) (fun i=>(hd0 i).2.1)
    (fun _=>hr) hr (fun _=>hR) hR (fun n i=>Eventually.of_forall (hd n i).2.2) (fun i=>(hd0 i).2.2)
    (by simp) (fun _=>by simp) (fun i=>(hJLim i).2) sgn hs (fun _=>hLaw) hLaw
  let Vn n := actualPhysicalWeightedProduct (a n) F
  let V0 := actualPhysicalWeightedProduct a0 F
  let Wn n := actualSmoothSlackProductJet δ (ε n) (ε n) r t α Finset.univ F
  let W0 := actualPhysicalWeightedProductJet r.f a0 D0 F
  have hG n : ActualConfigDirichletGraph Ω (Vn n) (Wn n) := actual_smooth_slack_product_graph Ω F hF r t hr hR hSym
    δ (ε n) (ε n) hδ hδ1 (hε n) (hε n) le_rfl α Finset.univ
  have hWL (i:I) : Tendsto (fun n=>∫ x,‖Wn n i x-W0 i x‖^2) atTop (𝓝 0) := by
    apply (hStrong.2 i).congr'
    filter_upwards [] with n
    apply integral_congr_ae
    filter_upwards [actual_smooth_slack_product_jet_weighted_ae F r t hR hSym δ (ε n) (ε n) α i] with x hx
    change ‖actualPhysicalWeightedProductJet r.f (a n) (D n) F i x-W0 i x‖^2=‖Wn n i x-W0 i x‖^2
    rw [←hx]
  have hA0 (S:Finset J) := actual_physical_finite_factor_mem S a0 (fun j=>(ha0 j).1) (fun j=>(ha0 j).2)
  have hVM : MemLp V0 2 := actual_Hilbert_multiplier_memLp _ _ (hA0 Finset.univ).1.aestronglyMeasurable F.valueMem 1
    (fun x=>by rw [Real.norm_of_nonneg ((hA0 Finset.univ).2 x).1]; exact ((hA0 Finset.univ).2 x).2)
  have hWM (i:I) : MemLp (W0 i) 2 := by
    have h1 := actual_Hilbert_multiplier_memLp (actualPhysicalFiniteFactor Finset.univ a0) (F.jet i)
      (hA0 Finset.univ).1.aestronglyMeasurable (F.jetMem i) 1
      (fun x=>by rw [Real.norm_of_nonneg ((hA0 Finset.univ).2 x).1]; exact ((hA0 Finset.univ).2 x).2)
    have hWeighted := (actual_density_weighted_slot_L2 r.f (D0 i) F.value r.fMeasure (hd0 i).1 (hd0 i).2.1
      F.valueMem hR (hd0 i).2.2 hSym i.1).1
    have h2 := actual_Hilbert_multiplier_memLp (actualPhysicalFiniteFactor (Finset.univ.erase i.1) a0)
      (actualDensityWeightedSlot r.f (D0 i) F.value i.1)
      (hA0 (Finset.univ.erase i.1)).1.aestronglyMeasurable hWeighted 1
      (fun x=>by rw [Real.norm_of_nonneg ((hA0 (Finset.univ.erase i.1)).2 x).1]; exact ((hA0 (Finset.univ.erase i.1)).2 x).2)
    exact h1.add h2
  have hFinal := actual_config_Dirichlet_graph_strong_closed Ω Vn Wn V0 W0 hG hVM hWM hStrong.1 hWL
  exact hFinal
#print axioms actual_unregularized_all_slot_graph
end LiebFiniteSpinSewing
