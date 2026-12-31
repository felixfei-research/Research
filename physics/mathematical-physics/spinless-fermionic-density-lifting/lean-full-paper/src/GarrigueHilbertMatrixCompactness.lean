import GarrigueCanonicalFactorMatrix
import Mathlib.Topology.Sequences

noncomputable section
open scoped Topology ENNReal BigOperators
open Set Filter
namespace GarrigueFull
variable {J:Type*} [DecidableEq J]
local notation "V" => lp (fun _ : J=>ℂ) 2

def matrixFiniteTruncation (s:Finset J) (z:V) : V := by
  classical exact ∑ i∈s,lp.single 2 i (z i)

theorem matrixFiniteTruncation_apply (s:Finset J) (z:V) (j:J) :
    matrixFiniteTruncation s z j = if j∈s then z j else 0 := by
  classical
  unfold matrixFiniteTruncation
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
  by_cases h:j∈s
  · rw [if_pos h,Finset.sum_eq_single j]
    · simp
    · intro b hb hbj; simp [Pi.single_apply,hbj.symm]
    · exact fun hn=>(hn h).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun b hb=>by simp [Pi.single_apply,show j≠b by rintro rfl; exact h hb]

theorem matrixFiniteTruncation_tail (s:Finset J) (z:V) :
    ‖z-matrixFiniteTruncation s z‖^2 =
      ∑' j, if j∈s then 0 else ‖z j‖^2 := by
  classical
  have h := lp.norm_rpow_eq_tsum (p:=(2:ℝ≥0∞)) (by norm_num) (z-matrixFiniteTruncation s z)
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,lp.coeFn_sub,Pi.sub_apply] at h
  rw [h]
  congr 1; funext j
  rw [matrixFiniteTruncation_apply]
  split <;> simp_all

theorem matrixLp_tight_subsequence (z:ℕ→V) (M:ℝ) (hM:∀ n,‖z n‖≤M)
    (htail:∀ ε:ℝ,0<ε→∃ s:Finset J,∀ n,(∑' j,if j∈s then 0 else ‖z n j‖^2)≤ε^2) :
    ∃ v:V,∃ φ:ℕ→ℕ,StrictMono φ∧Tendsto (z ∘ φ) atTop (𝓝 v) := by
  classical
  have hTot : TotallyBounded (range z) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := htail (ε/3) (by positivity)
    let P : (s→ℂ)→V := fun c=>∑ i:s,lp.single 2 i.1 (c i)
    have hP : Continuous P := by
      apply continuous_finset_sum
      intro i _
      exact (lp.singleContinuousLinearMap ℂ (fun _ : J=>ℂ) 2 i.1).continuous.comp (continuous_apply i)
    let C : Set (s→ℂ) := univ.pi (fun _=>Metric.closedBall 0 M)
    have hCC : IsCompact C := isCompact_univ_pi fun _=>isCompact_closedBall _ _
    let a (n:ℕ) : s→ℂ := fun i=>z n i.1
    have ha n : a n∈C := by
      intro i _
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (lp.norm_apply_le_norm (by norm_num) (z n) i.1).trans (hM n)
    have hPa n : P (a n)=matrixFiniteTruncation s (z n) := by
      unfold P a matrixFiniteTruncation
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach s (fun i:J=>(lp.single (E:=fun _ : J=>ℂ) 2 i (z n i):V))
    have hDist n : dist (z n) (P (a n))≤ε/3 := by
      rw [hPa,dist_eq_norm]
      apply le_of_sq_le_sq _ (by positivity:0≤ε/3)
      rw [matrixFiniteTruncation_tail]
      exact hs n
    obtain ⟨S,hSF,hSC⟩ := Metric.totallyBounded_iff.mp (hCC.image hP).totallyBounded (ε/3) (by positivity)
    refine ⟨S,hSF,?_⟩
    intro u hu
    obtain ⟨n,rfl⟩ := hu
    obtain ⟨x,hx,hNear⟩ := mem_iUnion₂.mp (hSC ⟨a n,ha n,rfl⟩)
    refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
    rw [Metric.mem_ball] at hNear ⊢
    linarith [dist_triangle (z n) (P (a n)) x,hDist n]
  have hCompact : IsCompact (closure (range z)) := hTot.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨v,_,φ,hφ,h⟩ := hCompact.tendsto_subseq (x:=z)
    (fun n=>subset_closure (mem_range_self n))
  exact ⟨v,φ,hφ,h⟩

#print axioms matrixFiniteTruncation_apply
#print axioms matrixFiniteTruncation_tail
#print axioms matrixLp_tight_subsequence
end GarrigueFull
