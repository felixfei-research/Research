import RobinDivergentActualPair
import RobinLocalizedCommonBall
import RobinLocalizedBallTail
import RobinGlobalMassInner
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1900000
theorem divergent_pair_compact (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (hLarge:∀ n,8≤(alignedLocalizationRadius (K n) (β n))^2*alignedThreshold (K n) (β n))
    (hR:∀ n,alignedThickness (K n)≤alignedLocalizationRadius (K n) (β n)) :
    ∃ (u:(n:ℕ)→Fin 2→H1 (alignedRobinRegion (K n))) (φ:ℕ→ℕ)
      (V:Fin 2→Lp ℝ 2 (volume:Measure (Point 2))),
      StrictMono φ ∧ Orthonormal ℝ V ∧
      (∀ n,Orthonormal ℝ (H1Mass (alignedRobinRegion (K n))∘u n)) ∧
      (∀ n (i:Fin 2),WeakRobinEigen (alignedRobinCentered (K n)) (β n) (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val) (u n i)) ∧
      (∀ n (i:Fin 2), (alignedLocalizationRadius (K n) (β n))^2*
        (robinEigenvalue (alignedRobinCentered (K n)) (β n) i.val-alignedThreshold (K n) (β n))≤divergentC) ∧
      (∀ n (i:Fin 2),‖localizedLift (K n) (β n) (hβ n) (u n i)‖≤Real.sqrt (1+Real.pi^2+2*divergentC)) ∧
      (∀ n (i:Fin 2),‖alignedRemainderLp (K n) (β n) (H1Mass (alignedRobinRegion (K n)) (u n i))‖^2≤
        (divergentC/Real.pi^2)*(alignedThickness (K n)/alignedLocalizationRadius (K n) (β n))^2) ∧
      (∀ i,Tendsto (fun n=>globalH1Mass (localizedRegion (K (φ n)) (β (φ n)) (hβ (φ n)))
        (localizedLift (K (φ n)) (β (φ n)) (hβ (φ n)) (u (φ n) i))) atTop (𝓝 (V i))) := by
  obtain ⟨u,hO,he,hE,hB,hRem⟩:=divergent_actual_pair K β hβ hLarge hR
  obtain ⟨c,hc,ψ,hψ,hball⟩:=localized_common_ball_subseq K β hβ hLarge
  let D (n:ℕ):=localizedRegion (K (ψ n)) (β (ψ n)) (hβ (ψ n))
  let a (n:ℕ) (i:Fin 2):=localizedLift (K (ψ n)) (β (ψ n)) (hβ (ψ n)) (u (ψ n) i)
  let r:ℝ:=1/256
  have hr:0<r:=by norm_num [r]
  have hT (ε:ℝ) (hε:0<ε):∃ k:ℕ,∀ n i,
      dist (globalH1Mass (D n) (a n i)) (truncatedH1Mass (D n) c (hball n (mem_ball_self hr)) (show 0<r+k by positivity) (a n i))≤ε := by
    obtain ⟨k,hk⟩:=exists_nat_gt (5+16*divergentC/ε^2)
    have hC:=divergent_C_nonneg
    have hk5:5≤(k:ℝ):=by
      have hh:0≤16*divergentC/ε^2:=by positivity
      linarith
    let R:ℝ:=r+k-2
    have hR3:3≤R:=by dsimp [R,r];linarith
    have hR0:0<R:=by linarith
    have hBound:16*divergentC/R≤ε^2 := by
      apply (div_le_iff₀ hR0).mpr
      have h1:16*divergentC/ε^2≤R:=by dsimp [R,r];linarith
      have h2:16*divergentC≤R*ε^2:=(div_le_iff₀ (sq_pos_of_pos hε)).mp h1
      linarith only [h2]
    refine ⟨k,fun n i=>?_⟩
    apply le_of_sq_le_sq _ hε.le
    rw [truncated_mass_distance_sq]
    have H:=localized_ball_tail (K (ψ n)) (hβ (ψ n)) (u (ψ n) i) (he (ψ n) i)
      ((hO (ψ n)).norm_eq_one i) (hE (ψ n) i) c hc hR3
    have hEq:r+(k:ℝ)=R+2:=by dsimp [R];ring
    rw [hEq]
    exact H.trans hBound
  obtain ⟨χ,hχ,hV⟩:=tight_graph_compact D c hr hball a _ (fun n i=>hB (ψ n) i) hT
  choose V hV using hV
  have hOr (n:ℕ):Orthonormal ℝ (H1Mass (D n)∘a n) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪H1Mass (D n) (a n i),H1Mass (D n) (a n j)⟫_ℝ=_
    rw [show ⟪H1Mass (D n) (a n i),H1Mass (D n) (a n j)⟫_ℝ=_ from
      localized_lift_inner (K (ψ n)) (hβ (ψ n)) (u (ψ n) i) (u (ψ n) j)]
    exact orthonormal_iff_ite.mp (hO (ψ n)) i j
  have hO' := orthonormal_of_strong_limit (fun n i=>globalH1Mass (D (χ n)) (a (χ n) i)) V
    (fun n=>global_mass_orthonormal (D (χ n)) (a (χ n)) (hOr (χ n))) hV
  exact ⟨u,ψ∘χ,V,hψ.comp hχ,hO',hO,he,hE,hB,hRem,hV⟩
#print axioms divergent_pair_compact
end RobinFull
