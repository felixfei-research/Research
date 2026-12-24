import LiebActualCanonicalFillerPositiveRadius

/-! Concrete Dirichlet Sobolev approximation on a configuration
domain: a weak graph is represented by compact-C1 approximations
whose values and every Cartesian jet vanish outside one compact
subset of the domain. Strong graph limits preserve this property
by an actual diagonal selection, without replacing H¹₀ by mere
almost-everywhere vanishing outside an open set. -/
set_option maxHeartbeats 3500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

def ActualConfigDirichletSupported (Ω : Set X) (F : ActualPhysicalConfigApprox N d H) : Prop :=
  ∀ n,∃ K : Set X,IsCompact K ∧ K⊆Ω ∧
    ∀ x∉K,F.approx n x=0 ∧ ∀ i,F.approxJet n i x=0

def ActualConfigDirichletGraph (Ω : Set X) (v : X→H) (w : I→X→H) : Prop :=
  ∃ F : ActualPhysicalConfigApprox N d H,F.value=v ∧ F.jet=w ∧ ActualConfigDirichletSupported Ω F

theorem actual_config_Dirichlet_graph_memLp (Ω : Set X) (v : X→H) (w : I→X→H)
    (h : ActualConfigDirichletGraph Ω v w) :
    MemLp v 2 ∧ ∀ i,MemLp (w i) 2 := by
  obtain ⟨F,hv,hw,_⟩ := h
  rw [←hv,←hw]
  exact ⟨F.valueMem,F.jetMem⟩

theorem actual_config_Dirichlet_graph_strong_closed (Ω : Set X)
    (V : ℕ→X→H) (W : ℕ→I→X→H) (v : X→H) (w : I→X→H)
    (hDom : ∀ n,ActualConfigDirichletGraph Ω (V n) (W n))
    (hv : MemLp v 2) (hw : ∀ i,MemLp (w i) 2)
    (hS : Tendsto (fun n=>∫ x,‖V n x-v x‖^2) atTop (𝓝 0))
    (hSd : ∀ i,Tendsto (fun n=>∫ x,‖W n i x-w i x‖^2) atTop (𝓝 0)) :
    ActualConfigDirichletGraph Ω v w := by
  choose F hF hDF hSupp using hDom
  let δ (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hδ n : 0<δ n := by unfold δ; positivity
  have hδT : Tendsto δ atTop (𝓝 0) := by
    unfold δ
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hChoose (n : ℕ) : ∃ k,
      (∫ x,‖(F n).approx k x-(F n).value x‖^2)<δ n ∧
        ∀ i,(∫ x,‖(F n).approxJet k i x-(F n).jet i x‖^2)<δ n := by
    have ht : Tendsto (fun k=>(∫ x,‖(F n).approx k x-(F n).value x‖^2)+
        ∑ i,∫ x,‖(F n).approxJet k i x-(F n).jet i x‖^2) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero,add_zero] using (F n).approxStrong.add
        (tendsto_finset_sum Finset.univ (fun i _=>(F n).approxJetStrong i))
    obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp (ht.eventually (Iio_mem_nhds (hδ n)))
    have h := hk k le_rfl
    refine ⟨k,?_,fun i=>?_⟩
    · have hn : 0≤∑ i,∫ x,‖(F n).approxJet k i x-(F n).jet i x‖^2 :=
        Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
      linarith only [h,hn]
    · have hn : 0≤∫ x,‖(F n).approx k x-(F n).value x‖^2 := integral_nonneg fun _=>sq_nonneg _
      have he := Finset.single_le_sum (s:=Finset.univ) (f:=fun i : I=>∫ x,‖(F n).approxJet k i x-(F n).jet i x‖^2)
        (fun _ _=>integral_nonneg fun _=>sq_nonneg _) (Finset.mem_univ i)
      linarith only [h,hn,he]
  choose k hA hB using hChoose
  let A n := (F n).approx (k n)
  let B n := (F n).approxJet (k n)
  have hAM n : MemLp (A n) 2 := ((F n).approxContinuous (k n)).memLp_of_hasCompactSupport ((F n).approxCompact (k n))
  have hBM n i : MemLp (B n i) 2 := ((F n).approxJetContinuous (k n) i).memLp_of_hasCompactSupport ((F n).approxJetCompact (k n) i)
  have hV n : MemLp (V n) 2 := hF n ▸ (F n).valueMem
  have hW n i : MemLp (W n i) 2 := hDF n ▸ (F n).jetMem i
  have hDiag (P Q : ℕ→X→H) (q : X→H) (hP : ∀ n,MemLp (P n) 2)
      (hQ : ∀ n,MemLp (Q n) 2) (hq : MemLp q 2)
      (hDist : ∀ n,(∫ x,‖P n x-Q n x‖^2)≤δ n)
      (hConv : Tendsto (fun n=>∫ x,‖Q n x-q x‖^2) atTop (𝓝 0)) :
      Tendsto (fun n=>∫ x,‖P n x-q x‖^2) atTop (𝓝 0) := by
    have hI n := (memLp_two_iff_integrable_sq_norm ((hP n).sub hq).aestronglyMeasurable).mp ((hP n).sub hq)
    have hJ n := (memLp_two_iff_integrable_sq_norm ((hP n).sub (hQ n)).aestronglyMeasurable).mp ((hP n).sub (hQ n))
    have hK n := (memLp_two_iff_integrable_sq_norm ((hQ n).sub hq).aestronglyMeasurable).mp ((hQ n).sub hq)
    have hBd (n) : (∫ x,‖P n x-q x‖^2)≤2*δ n+2*(∫ x,‖Q n x-q x‖^2) := by
      have h := integral_mono (hI n) (((hJ n).const_mul 2).add ((hK n).const_mul 2))
        (fun x=>by
          change ‖P n x-q x‖^2≤2*‖P n x-Q n x‖^2+2*‖Q n x-q x‖^2
          have he := actual_squared_energy_triangle (P n x-Q n x) (q x-Q n x)
          simpa only [sub_sub_sub_cancel_right,norm_sub_rev (q x) (Q n x)] using he)
      change _≤∫ x,2*‖P n x-Q n x‖^2+2*‖Q n x-q x‖^2 at h
      have hj : Integrable (fun x=>‖P n x-Q n x‖^2) := hJ n
      have hk : Integrable (fun x=>‖Q n x-q x‖^2) := hK n
      rw [integral_add (hj.const_mul 2) (hk.const_mul 2),integral_const_mul,integral_const_mul] at h
      change (∫ x,‖P n x-q x‖^2)≤2*(∫ x,‖P n x-Q n x‖^2)+2*(∫ x,‖Q n x-q x‖^2) at h
      linarith only [h,hDist n]
    have hT : Tendsto (fun n=>2*δ n+2*(∫ x,‖Q n x-q x‖^2)) atTop (𝓝 0) := by
      simpa using (hδT.const_mul 2).add (hConv.const_mul 2)
    exact squeeze_zero (fun _=>integral_nonneg fun _=>sq_nonneg _) hBd hT
  have hAS : Tendsto (fun n=>∫ x,‖A n x-v x‖^2) atTop (𝓝 0) := by
    apply hDiag A V v hAM hV hv _ hS
    intro n
    rw [←hF n]
    exact (hA n).le
  have hBS i : Tendsto (fun n=>∫ x,‖B n i x-w i x‖^2) atTop (𝓝 0) := by
    apply hDiag (fun n=>B n i) (fun n=>W n i) (w i) (fun n=>hBM n i) (fun n=>hW n i) (hw i) _ (hSd i)
    intro n
    change (∫ x,‖B n i x-W n i x‖^2)≤δ n
    rw [←hDF n]
    exact (hB n i).le
  let G : ActualPhysicalConfigApprox N d H := {
    value := v
    jet := w
    approx := A
    approxJet := B
    valueMem := hv
    jetMem := hw
    approxContinuous := fun n=>(F n).approxContinuous (k n)
    approxJetContinuous := fun n i=>(F n).approxJetContinuous (k n) i
    approxCompact := fun n=>(F n).approxCompact (k n)
    approxJetCompact := fun n i=>(F n).approxJetCompact (k n) i
    approxDerivative := fun n i Y z t=>(F n).approxDerivative (k n) i Y z t
    approxStrong := hAS
    approxJetStrong := hBS }
  exact ⟨G,rfl,rfl,fun n=>hSupp n (k n)⟩

#print axioms actual_config_Dirichlet_graph_memLp
#print axioms actual_config_Dirichlet_graph_strong_closed
end LiebFiniteSpinSewing
