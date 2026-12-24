import LiebActualSlackWeightedNumeratorStrong

/-! Joint positive-slack continuity of every literal U_alpha value
and its physical product-rule jet candidate, derived from actual
input roots, density law, signed spin exchange and strong wavefunction
jets. Realization of this candidate as a supported Dirichlet graph
is a separate next step. -/
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "J" => Fin (N+1)
local notation "I" => (J×Fin (d+1))
local notation "V" => ActualSpinFibre N s K
local notation "A" => ActualSpinString N s

def actualSlackPhysicalFactors (δ : ℝ) (r t : ActualPhysicalRootApprox d) (α : J→Fin 2) (j:J) (x:E) :=
  if α j=0 then slackTheta δ (r.f x) (t.f x) else slackH δ (r.f x) (t.f x)
def actualSlackPhysicalNumerators (δ : ℝ) (r t : ActualPhysicalRootApprox d) (α : J→Fin 2) (i:I) (x:E) :=
  if α i.1=0 then actualWeightedThetaJet δ r t i.2 x else actualWeightedHJet δ r t i.2 x

theorem actual_slack_physical_product_strong_ae
    (F : ℕ→ActualPhysicalConfigApprox N d V) (F0 : ActualPhysicalConfigApprox N d V)
    (r t : ℕ→ActualPhysicalRootApprox d) (r0 t0 : ActualPhysicalRootApprox d)
    (δ : ℕ→ℝ) (δ0 ε : ℝ) (hε : 0<ε) (hδ : Tendsto δ atTop (𝓝 δ0))
    (hδbd : ∀ n,ε≤δ n ∧ δ n≤1) (hδ0bd : ε≤δ0 ∧ δ0≤1)
    (hr : ∀ n x,0≤(r n).f x) (ht : ∀ n x,0≤(t n).f x)
    (hr0 : ∀ x,0≤r0.f x) (ht0 : ∀ x,0≤t0.f x)
    (hPoint : ∀ᵐ x ∂volume,Tendsto (fun n=>(r n).f x) atTop (𝓝 (r0.f x)) ∧
      Tendsto (fun n=>(t n).f x) atTop (𝓝 (t0.f x)))
    (hR : ∀ n,∀ᵐ x ∂volume,((r n).f x)^2=actualSpinPhysicalDensity (F n).value x)
    (hR0 : ∀ᵐ x ∂volume,(r0.f x)^2=actualSpinPhysicalDensity F0.value x)
    (hF : Tendsto (fun n=>∫ x,‖(F n).value x-F0.value x‖^2) atTop (𝓝 0))
    (hFj : ∀ i,Tendsto (fun n=>∫ x,‖(F n).jet i x-F0.jet i x‖^2) atTop (𝓝 0))
    (hRj : ∀ j,Tendsto (fun n=>∫ x,((r n).df j x-r0.df j x)^2) atTop (𝓝 0))
    (hTj : ∀ j,Tendsto (fun n=>∫ x,((t n).df j x-t0.df j x)^2) atTop (𝓝 0))
    (sgn : Equiv.Perm J→ℝ) (hs : ∀ σ,|sgn σ|=1)
    (hLaw : ∀ n σ,∀ᵐ x ∂volume,∀ b : A,(F n).value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • (F n).value x b)
    (hLaw0 : ∀ σ,∀ᵐ x ∂volume,∀ b : A,F0.value (actualPhysicalPermute σ x) (fun j=>b (σ j))=sgn σ • F0.value x b)
    (α : J→Fin 2) :
    let a n := actualSlackPhysicalFactors (δ n) (r n) (t n) α
    let a0 := actualSlackPhysicalFactors δ0 r0 t0 α
    let D n := actualSlackPhysicalNumerators (δ n) (r n) (t n) α
    let D0 := actualSlackPhysicalNumerators δ0 r0 t0 α
    Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProduct (a n) (F n) x-
      actualPhysicalWeightedProduct a0 F0 x‖^2) atTop (𝓝 0) ∧
    ∀ i,Tendsto (fun n=>∫ x,‖actualPhysicalWeightedProductJet (r n).f (a n) (D n) (F n) i x-
      actualPhysicalWeightedProductJet r0.f a0 D0 F0 i x‖^2) atTop (𝓝 0) := by
  let a n := actualSlackPhysicalFactors (δ n) (r n) (t n) α
  let a0 := actualSlackPhysicalFactors δ0 r0 t0 α
  let D n := actualSlackPhysicalNumerators (δ n) (r n) (t n) α
  let D0 := actualSlackPhysicalNumerators δ0 r0 t0 α
  have hAM (n) (j:J) : Measurable (a n j) := by
    unfold a actualSlackPhysicalFactors
    split
    · exact actual_slack_theta_measurable _ _ _ (r n).fMeasure (t n).fMeasure
    · exact actual_slack_h_measurable _ _ _ (r n).fMeasure (t n).fMeasure
  have hA0M (j:J) : Measurable (a0 j) := by
    unfold a0 actualSlackPhysicalFactors
    split
    · exact actual_slack_theta_measurable _ _ _ r0.fMeasure t0.fMeasure
    · exact actual_slack_h_measurable _ _ _ r0.fMeasure t0.fMeasure
  have hA n j x : 0≤a n j x ∧ a n j x≤1 := by
    have h := actual_slack_partition_bounds (δ n) ((r n).f x) ((t n).f x) (hε.le.trans (hδbd n).1) (hδbd n).2 (hr n x) (ht n x)
    unfold a actualSlackPhysicalFactors
    split
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2.1⟩
  have hA0 j x : 0≤a0 j x ∧ a0 j x≤1 := by
    have h := actual_slack_partition_bounds δ0 (r0.f x) (t0.f x) (hε.le.trans hδ0bd.1) hδ0bd.2 (hr0 x) (ht0 x)
    unfold a0 actualSlackPhysicalFactors
    split
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2.1⟩
  have hPt j : ∀ᵐ x ∂volume,r0.f x≠0→Tendsto (fun n=>a n j x) atTop (𝓝 (a0 j x)) := by
    filter_upwards [hPoint] with x hx hz
    have h := actual_slack_positive_theta_limit δ (fun n=>(r n).f x) (fun n=>(t n).f x) δ0 (r0.f x) (t0.f x)
      (lt_of_le_of_ne (hr0 x) (Ne.symm hz)) hδ hx.1 hx.2
    by_cases ha : α j=0
    · simpa only [a,a0,actualSlackPhysicalFactors,if_pos ha] using h.1
    · simpa only [a,a0,actualSlackPhysicalFactors,if_neg ha] using h.2
  have hd n (i:I) := actual_weighted_slack_jet_data (δ n) (r n) (t n) (hε.trans_le (hδbd n).1) (hδbd n).2 (hr n) (ht n) i.2
  have hd0 (i:I) := actual_weighted_slack_jet_data δ0 r0 t0 (hε.trans_le hδ0bd.1) hδ0bd.2 hr0 ht0 i.2
  have hData n (i:I) : Measurable (D n i) ∧ MemLp (D n i) 2 ∧ (∀ᵐ x ∂volume,(r n).f x=0→D n i x=0) := by
    by_cases ha : α i.1=0
    · have he : D n i = actualWeightedThetaJet (δ n) (r n) (t n) i.2 := by
        funext x
        simp [D,actualSlackPhysicalNumerators,ha]
      rw [he]
      exact ⟨(hd n i).1,(hd n i).2.1,((hd n i).2.2.2.2).mono (fun _ hx hz=>(hx hz).1)⟩
    · have he : D n i = actualWeightedHJet (δ n) (r n) (t n) i.2 := by
        funext x
        simp [D,actualSlackPhysicalNumerators,ha]
      rw [he]
      exact ⟨(hd n i).2.2.1,(hd n i).2.2.2.1,((hd n i).2.2.2.2).mono (fun _ hx hz=>(hx hz).2)⟩
  have hData0 (i:I) : Measurable (D0 i) ∧ MemLp (D0 i) 2 ∧ (∀ᵐ x ∂volume,r0.f x=0→D0 i x=0) := by
    by_cases ha : α i.1=0
    · have he : D0 i = actualWeightedThetaJet δ0 r0 t0 i.2 := by
        funext x
        simp [D0,actualSlackPhysicalNumerators,ha]
      rw [he]
      exact ⟨(hd0 i).1,(hd0 i).2.1,((hd0 i).2.2.2.2).mono (fun _ hx hz=>(hx hz).1)⟩
    · have he : D0 i = actualWeightedHJet δ0 r0 t0 i.2 := by
        funext x
        simp [D0,actualSlackPhysicalNumerators,ha]
      rw [he]
      exact ⟨(hd0 i).2.2.1,(hd0 i).2.2.2.1,((hd0 i).2.2.2.2).mono (fun _ hx hz=>(hx hz).2)⟩
  have hDs (i:I) : Tendsto (fun n=>∫ x,(D n i x-D0 i x)^2) atTop (𝓝 0) := by
    have h := actual_slack_weighted_numerators_strong_ae r t r0 t0 δ δ0 ε hε hδ hδbd hδ0bd
      hr ht hr0 ht0 hPoint i.2 (hRj i.2) (hTj i.2)
    by_cases ha : α i.1=0
    · simpa only [D,D0,actualSlackPhysicalNumerators,if_pos ha] using h.1
    · simpa only [D,D0,actualSlackPhysicalNumerators,if_neg ha] using h.2
  exact actual_weighted_product_value_jet_strong F F0 (fun n=>(r n).f) r0.f a a0 D D0
    (fun n=>(r n).fMeasure) r0.fMeasure hAM hA0M hA hA0 hPt
    (fun n i=>(hData n i).1) (fun i=>(hData0 i).1)
    (fun n i=>(hData n i).2.1) (fun i=>(hData0 i).2.1) hr hr0 hR hR0
    (fun n i=>(hData n i).2.2) (fun i=>(hData0 i).2.2) hF hFj hDs sgn hs hLaw hLaw0

#print axioms actual_slack_physical_product_strong_ae
end LiebFiniteSpinSewing
