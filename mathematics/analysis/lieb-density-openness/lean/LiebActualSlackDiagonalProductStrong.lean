import LiebActualSlackDiagonalNumerators

/-! With vanishing actual manuscript E, every literal product value
and its full weighted product-rule Cartesian derivative converge to
the original graph for the all-theta word and to zero otherwise. -/
set_option maxHeartbeats 2400000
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

def actualDiagonalWord (α : J→Fin 2) : ℝ := if α=(fun _=>0) then 1 else 0

theorem actual_diagonal_constant_factors (α : J→Fin 2) (x:X) :
    actualPhysicalFiniteFactor Finset.univ (fun j _=>if α j=0 then 1 else 0) x=actualDiagonalWord α := by
  classical
  unfold actualPhysicalFiniteFactor actualDiagonalWord
  by_cases h : α=(fun _=>0)
  · simp [h]
  · have hj : ∃ j,α j≠0 := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨j,hj⟩ := hj
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem actual_slack_diagonal_products_strong_ae
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (r t : ℕ→ActualPhysicalRootApprox d) (r0 : ActualPhysicalRootApprox d)
    (hE : ∀ n,0<actualRootSlackE (r n) (t n))
    (hElim : Tendsto (fun n=>actualRootSlackE (r n) (t n)) atTop (𝓝 0))
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x) (hr0 : ∀ x,0≤r0.f x)
    (hPoint : ∀ᵐ x ∂volume,Tendsto (fun n=>(r n).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(t n).f x) atTop (𝓝 (r0.f x)))
    (hR : ∀ n,∀ᵐ x ∂volume,((r n).f x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0.f x)^2=actualSpinPhysicalDensity F0.value x)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : A,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b)
    (α : J→Fin 2) :
    let a n := actualSlackPhysicalFactors (actualRootSlackDelta (r n) (t n)) (r n) (t n) α
    let D n := actualSlackPhysicalNumerators (actualRootSlackDelta (r n) (t n)) (r n) (t n) α
    Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProduct (a n) (F n) x-actualDiagonalWord α • F0.value x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProductJet (r n).f (a n) (D n) (F n) i x-
      actualDiagonalWord α • F0.jet i x‖^2) atTop (𝓝 0) := by
  let En n := actualRootSlackE (r n) (t n)
  let δ n := actualRootSlackDelta (r n) (t n)
  let a n := actualSlackPhysicalFactors (δ n) (r n) (t n) α
  let D n := actualSlackPhysicalNumerators (δ n) (r n) (t n) α
  let a0 : J→E→ℝ := fun j _=>if α j=0 then 1 else 0
  let D0 : I→E→ℝ := fun _ _=>0
  have hδ n : 0<δ n ∧ δ n≤1 :=
    ⟨((actual_slack_scale_rates En hE hElim).1 n).1,((actual_slack_scale_rates En hE hElim).1 n).2.1.trans (by norm_num)⟩
  have hAM n (j:J) : Measurable (a n j) := by
    unfold a actualSlackPhysicalFactors
    split
    · exact actual_slack_theta_measurable _ _ _ (r n).fMeasure (t n).fMeasure
    · exact actual_slack_h_measurable _ _ _ (r n).fMeasure (t n).fMeasure
  have hA n j x : 0≤a n j x ∧ a n j x≤1 := by
    have h := actual_slack_partition_bounds (δ n) ((r n).f x) ((t n).f x) (hδ n).1.le (hδ n).2 (hr n x) (ht n x)
    unfold a actualSlackPhysicalFactors
    split
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2.1⟩
  have hA0 j x : 0≤a0 j x ∧ a0 j x≤1 := by unfold a0; split <;> norm_num
  have hPt j : ∀ᵐ x ∂volume,r0.f x≠0→Tendsto (fun n=>a n j x) atTop (𝓝 (a0 j x)) := by
    filter_upwards [hPoint] with x hx hz
    have h := actual_theta_h_diagonal_limits En (fun n=>(r n).f x) (fun n=>(t n).f x) (r0.f x)
      (lt_of_le_of_ne (hr0 x) (Ne.symm hz)) hE hElim hx.1 hx.2
    by_cases ha : α j=0
    · simpa only [a,a0,actualSlackPhysicalFactors,if_pos ha,δ,actualRootSlackDelta,En] using h.1
    · simpa only [a,a0,actualSlackPhysicalFactors,if_neg ha,δ,actualRootSlackDelta,En] using h.2
  have hd n (i:I) := actual_weighted_slack_jet_data (δ n) (r n) (t n) (hδ n).1 (hδ n).2 (hr n) (ht n) i.2
  have hData n (i:I) : Measurable (D n i) ∧ MemLp (D n i) 2 ∧ (∀ᵐ x ∂volume,(r n).f x=0→D n i x=0) := by
    by_cases ha : α i.1=0
    · have he : D n i = actualWeightedThetaJet (δ n) (r n) (t n) i.2 := by funext x; simp [D,actualSlackPhysicalNumerators,ha]
      rw [he]
      exact ⟨(hd n i).1,(hd n i).2.1,((hd n i).2.2.2.2).mono (fun _ hx hz=>(hx hz).1)⟩
    · have he : D n i = actualWeightedHJet (δ n) (r n) (t n) i.2 := by funext x; simp [D,actualSlackPhysicalNumerators,ha]
      rw [he]
      exact ⟨(hd n i).2.2.1,(hd n i).2.2.2.1,((hd n i).2.2.2.2).mono (fun _ hx hz=>(hx hz).2)⟩
  have hDs (i:I) : Tendsto (fun n=>∫ x,(D n i x-D0 i x)^2) atTop (𝓝 0) := by
    have h := actual_root_slack_diagonal_numerator_vanish r t hr ht hE hElim i.2
    by_cases ha : α i.1=0
    · simpa only [D,D0,actualSlackPhysicalNumerators,if_pos ha,δ,sub_zero] using h.1
    · simpa only [D,D0,actualSlackPhysicalNumerators,if_neg ha,δ,sub_zero] using h.2
  have h := actual_weighted_product_value_jet_strong F F0 (fun n=>(r n).f) r0.f a a0 D D0
    (fun n=>(r n).fMeasure) r0.fMeasure hAM (fun _=>measurable_const) hA hA0 hPt
    (fun n i=>(hData n i).1) (fun _=>measurable_const) (fun n i=>(hData n i).2.1)
    (fun _=>MemLp.zero) hr hr0 hR hR0 (fun n i=>(hData n i).2.2) (fun _=>Eventually.of_forall fun _ _=>rfl)
    hF hFj hDs sgn hs hLaw hLaw0
  have hv0 (x:X) : actualPhysicalWeightedProduct a0 F0 x=actualDiagonalWord α • F0.value x := by
    unfold actualPhysicalWeightedProduct a0
    rw [actual_diagonal_constant_factors]
  have hj0 (i:I) (x:X) : actualPhysicalWeightedProductJet r0.f a0 D0 F0 i x=actualDiagonalWord α • F0.jet i x := by
    unfold actualPhysicalWeightedProductJet a0 actualDensityWeightedSlot D0
    rw [actual_diagonal_constant_factors]
    simp
  exact ⟨by simpa only [hv0,a,δ] using h.1,fun i=>by simpa only [hj0,a,D,δ] using h.2 i⟩

#print axioms actual_diagonal_constant_factors
#print axioms actual_slack_diagonal_products_strong_ae
end LiebFiniteSpinSewing
