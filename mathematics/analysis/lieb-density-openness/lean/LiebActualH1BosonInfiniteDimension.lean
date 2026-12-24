import LiebActualH1BallBoson
import LiebActualHilbertShiftContraction

/-! Countably many truly disjoint supported normalized physical
boson states prove that the actual Sobolev Hilbert subspace is
infinite dimensional. Every Hilbert basis of that closed subspace
therefore contains a countable chain. -/
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2048
noncomputable section
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {m d s:ℕ} {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (m+2)→E)
local notation "V" => ActualSpinFibre (m+1) s K
local notation "L" => Lp V 2 (volume:Measure X)
local notation "Z" => ActualH1Ambient (m+1) d V
local notation "M" => actualBosonHilbertSubspace (m:=m) (s:=s) (K:=K)
local notation "S" => ActualBosonState m d s K

theorem actual_boson_disjoint_support_orthonormal {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1) :
    ∃ P:ℕ→S Ω,Orthonormal ℝ (fun n=>(P n).1.1) := by
  obtain ⟨c,r,hB,hDis⟩:=actual_open_physical_disjoint_balls Ω hΩ hne
  choose P hP using fun n=>actual_ball_boson_state (m:=m) (s:=s) Ω hΩ (c n) (r n) (hB n).1 (hB n).2 u hu
  refine ⟨P,orthonormal_iff_ite.mpr ?_⟩
  intro n k
  by_cases h:n=k
  · subst k
    rw [if_pos rfl,real_inner_self_eq_norm_sq,actual_boson_state_L2_norm,one_pow]
  · rw [if_neg h,L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hP n,hP k] with x hn hk
    by_cases hx:x∈actualPhysicalProductDomain (m+1) (ball (c n) (r n))
    · have hNo:x∉actualPhysicalProductDomain (m+1) (ball (c k) (r k)) := by
        intro hy
        exact (Set.disjoint_left.mp (hDis n k h)) (hx 0 (by simp)) (hy 0 (by simp))
      rw [hk hNo,inner_zero_right]; rfl
    · rw [hn hx,inner_zero_left]; rfl

def actualBosonHilbertValueLinearMap (Ω:Set E) : M Ω→ₗ[ℝ] L :=
  (LinearMap.fst ℝ L (((Fin (m+2))×Fin (d+1))→L)).comp
    (actualH1HilbertEquiv (m:=m) (d:=d) (s:=s) (K:=K)).toLinearEquiv.toLinearMap |>.comp (M Ω).subtype

theorem actual_boson_Hilbert_value_linear_map_unnormalized {Ω:Set E} (p:S Ω) :
    actualBosonHilbertValueLinearMap Ω (actualBosonUnnormalizedHilbert p)=p.1.1 :=
  congrArg Prod.fst (actualH1HilbertEquiv.apply_symm_apply p.1)

theorem actual_boson_Hilbert_infinite_dimension {Ω:Set E} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (u:K) (hu:‖u‖=1) :
    ¬FiniteDimensional ℝ (M Ω) := by
  intro hFinite
  letI:=hFinite
  obtain ⟨P,hP⟩:=actual_boson_disjoint_support_orthonormal (m:=m) (s:=s) hΩ hne u hu
  let v n:=actualBosonUnnormalizedHilbert (P n)
  have he:(actualBosonHilbertValueLinearMap Ω) ∘ v=(fun n=>(P n).1.1) := by
    funext n
    exact actual_boson_Hilbert_value_linear_map_unnormalized (P n)
  have hL:LinearIndependent ℝ v := LinearIndependent.of_comp (actualBosonHilbertValueLinearMap Ω) (he.symm ▸ hP.linearIndependent)
  letI := hL.finite
  exact not_finite ℕ

#print axioms actual_boson_disjoint_support_orthonormal
#print axioms actual_boson_Hilbert_value_linear_map_unnormalized
#print axioms actual_boson_Hilbert_infinite_dimension
end LiebFiniteSpinSewing
