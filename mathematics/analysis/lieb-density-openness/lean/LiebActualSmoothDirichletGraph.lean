import LiebActualMollifierCartesianJet

/-! A compact-C1 physical field and its actual Cartesian jets are approximated
by one sequence of compactly supported C∞ fields and C∞ jets within the same
open domain. In particular smooth approximants preserve a positive distance
from the exterior, not just vanishing there almost everywhere. -/
noncomputable section
open MeasureTheory Filter Set Topology Metric ContinuousLinearMap Function
open scoped ENNReal ContDiff Convolution Pointwise BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "I" => (Fin (N+1)×Fin (d+1))

def ActualConfigSmoothDirichletGraph (Ω : Set X) (v : X→H) (w : I→X→H) : Prop :=
  ∃ F : ActualPhysicalConfigApprox N d H, F.value=v ∧ F.jet=w ∧ ActualConfigDirichletSupported Ω F ∧
    (∀ n, ContDiff ℝ ∞ (F.approx n)) ∧ ∀ n i,ContDiff ℝ ∞ (F.approxJet n i)

theorem actual_compact_domain_radius {K Ω : Set X} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hs : K⊆Ω) :
    ∃ R : ℝ,0<R ∧ K+closedBall (0:X) R ⊆ Ω := by
  obtain ⟨R,hR,hQ⟩ := hK.exists_cthickening_subset_open hΩ hs
  refine ⟨R,hR,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := hx
  apply hQ
  apply mem_cthickening_of_dist_le (y+z) y R K
  · exact hy
  · simpa only [dist_eq_norm,add_sub_cancel_left,mem_closedBall,dist_zero_right,sub_zero] using hz

theorem actual_compact_C1_smooth_Dirichlet_graph (Ω K : Set X) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (g : X→H) (D : I→X→H) (hg : Continuous g) (hD : ∀ i,Continuous (D i))
    (hs : ∀ x∉K,g x=0 ∧ ∀ i,D i x=0)
    (hd : ∀ i Y z t,HasDerivAt (fun s=>g (i.1.insertNth (i.2.insertNth s z) Y))
      (D i (i.1.insertNth (i.2.insertNth t z) Y)) t) :
    ActualConfigSmoothDirichletGraph Ω g D := by
  obtain ⟨R,hR,hQ⟩ := actual_compact_domain_radius hK hΩ hKΩ
  let Q := K+closedBall (0:X) R
  have hQc : IsCompact Q := hK.add (isCompact_closedBall _ _)
  let r (n : ℕ) := R/((n:ℝ)+1)
  have hr (n : ℕ) : 0<r n := by unfold r; positivity
  have hrB n : r n≤R := by
    unfold r
    exact div_le_self hR.le (by exact le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hT : Tendsto r atTop (𝓝 0) := by
    unfold r
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul R
  let A n := actualMollify (r n) (hr n) g
  let B n i := actualMollify (r n) (hr n) (D i)
  have hS n : ContDiff ℝ ∞ (A n) := actual_mollify_smooth g hg _ _
  have hSD n i : ContDiff ℝ ∞ (B n i) := actual_mollify_smooth (D i) (hD i) _ _
  have hSupp n x (hx : x∉Q) : A n x=0 ∧ ∀ i,B n i x=0 := by
    have hx' : x∉ K+closedBall (0:X) (r n) := fun h=>hx (add_subset_add_left (closedBall_subset_closedBall (hrB n)) h)
    exact ⟨actual_mollify_support g K (fun y hy=>(hs y hy).1) _ _ x hx',
      fun i=>actual_mollify_support (D i) K (fun y hy=>(hs y hy).2 i) _ _ x hx'⟩
  have hGc : HasCompactSupport g := HasCompactSupport.intro hK (fun x hx=>(hs x hx).1)
  have hDc i : HasCompactSupport (D i) := HasCompactSupport.intro hK (fun x hx=>(hs x hx).2 i)
  let F : ActualPhysicalConfigApprox N d H := {
    value := g
    jet := D
    approx := A
    approxJet := B
    valueMem := hg.memLp_of_hasCompactSupport hGc
    jetMem := fun i=>(hD i).memLp_of_hasCompactSupport (hDc i)
    approxContinuous := fun n=>(hS n).continuous
    approxJetContinuous := fun n i=>(hSD n i).continuous
    approxCompact := fun n=>HasCompactSupport.intro hQc (fun x hx=>(hSupp n x hx).1)
    approxJetCompact := fun n i=>HasCompactSupport.intro hQc (fun x hx=>(hSupp n x hx).2 i)
    approxDerivative := fun n i Y z t=>actual_mollify_cartesian_jet g D hg hD hDc hd _ _ i Y z t
    approxStrong := actual_mollify_L2 g hg K hK (fun x hx=>(hs x hx).1) r hr hT R hR hrB
    approxJetStrong := fun i=>actual_mollify_L2 (D i) (hD i) K hK (fun x hx=>(hs x hx).2 i) r hr hT R hR hrB }
  exact ⟨F,rfl,rfl,fun n=>⟨Q,hQc,hQ,hSupp n⟩,hS,hSD⟩

#print axioms actual_compact_domain_radius
#print axioms actual_compact_C1_smooth_Dirichlet_graph
end LiebFiniteSpinSewing
