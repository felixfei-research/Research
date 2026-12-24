import LiebActualDensityDominatedSlotGraph

/-! Actual smooth-denominator θ and h on the actual physical input
roots act as weak Sobolev multipliers in any one particle slot.
This is the first concrete application of the R30 graph theorem
to the manuscript's regularized slack factors. -/
set_option maxHeartbeats 1300000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {N d s : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "J" => Fin (N+1)
local notation "V" => ActualSpinFibre N s K

def actualSmoothSlackFactor (δ ε κ r t : ℝ) (b : Fin 2) :=
  if b=0 then actualSmoothTheta δ ε κ r t else actualSmoothH δ ε κ r t
def actualSmoothSlackFactorR (δ ε κ r t : ℝ) (b : Fin 2) :=
  if b=0 then actualSmoothThetaR δ ε κ r t else actualSmoothHR δ ε κ r t
def actualSmoothSlackFactorS (δ ε κ r t : ℝ) (b : Fin 2) :=
  if b=0 then actualSmoothThetaS δ ε κ r t else actualSmoothHS δ ε κ r t
def actualSmoothSlackValue (δ ε κ : ℝ) (r t : ActualPhysicalRootApprox d) (b : Fin 2) (x:E) :=
  actualSmoothSlackFactor δ ε κ (r.f x) (t.f x) b
def actualSmoothSlackDerivative (δ ε κ : ℝ) (r t : ActualPhysicalRootApprox d) (b : Fin 2) (l:Fin (d+1)) (x:E) :=
  actualSmoothSlackFactorR δ ε κ (r.f x) (t.f x) b*r.df l x+
    actualSmoothSlackFactorS δ ε κ (r.f x) (t.f x) b*t.df l x

theorem actual_smooth_slack_slot_graph (Ω : Set X) (F G : ActualPhysicalConfigApprox N d V)
    (hG : ActualConfigDirichletSupported Ω G) (r t : ActualPhysicalRootApprox d)
    (hr : ∀ x,0≤r.f x) (hR : ∀ᵐ x ∂volume,(r.f x)^2=actualSpinPhysicalDensity F.value x)
    (hSym : ∀ σ : Equiv.Perm J,∀ᵐ x ∂volume,‖F.value (actualPhysicalPermute σ x)‖=‖F.value x‖)
    (hDom : ∀ᵐ x ∂volume,‖G.value x‖≤‖F.value x‖)
    (δ ε κ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (hε : 0<ε) (hκ : 0<κ) (hk : κ≤ε)
    (b : Fin 2) (j:J) :
    ActualConfigDirichletGraph Ω (fun x=>actualSmoothSlackValue δ ε κ r t b (x j) • G.value x)
      (fun i x=>actualSmoothSlackValue δ ε κ r t b (x j) • G.jet i x+
        actualSlotMultiplierJet (actualSmoothSlackDerivative δ ε κ r t b) j i x • G.value x) := by
  let A u v := actualSmoothSlackFactor δ ε κ u v b
  let AR u v := actualSmoothSlackFactorR δ ε κ u v b
  let AS u v := actualSmoothSlackFactorS δ ε κ u v b
  obtain ⟨C,hC,hB⟩ := actual_smooth_theta_h_ordinary_and_weighted_bounds
  have hAC : Continuous (fun p:ℝ×ℝ=>A p.1 p.2) := by
    by_cases hb : b=0
    · simpa only [A,actualSmoothSlackFactor,if_pos hb] using (actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ).1
    · simpa only [A,actualSmoothSlackFactor,if_neg hb] using (actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ).2.1
  have hARC : Continuous (fun p:ℝ×ℝ=>AR p.1 p.2) := by
    by_cases hb : b=0
    · simpa only [AR,actualSmoothSlackFactorR,if_pos hb] using (actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ).2.2.1
    · simpa only [AR,actualSmoothSlackFactorR,if_neg hb] using (actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ).2.2.2.2.1
  have hASC : Continuous (fun p:ℝ×ℝ=>AS p.1 p.2) := by
    by_cases hb : b=0
    · simpa only [AS,actualSmoothSlackFactorS,if_pos hb] using (actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ).2.2.2.1
    · simpa only [AS,actualSmoothSlackFactorS,if_neg hb] using (actual_smooth_theta_h_continuous δ ε κ hδ hδ1 hε hκ).2.2.2.2.2
  have hA u v : 0≤A u v ∧ A u v≤1 := by
    have h := actual_smooth_theta_h_bounds δ ε κ u v hδ hδ1 hε hκ
    unfold A actualSmoothSlackFactor
    split
    · exact ⟨h.1,h.2.2.1⟩
    · exact ⟨hδ.le.trans h.2.2.2.1,h.2.2.2.2⟩
  have hAB u v : |AR u v|≤C/(δ*ε) ∧ |AS u v|≤C/(δ*ε) := by
    have h := (hB δ ε κ u v hδ hδ1 hε hκ).1
    by_cases hb : b=0
    · simpa only [AR,AS,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_pos hb] using And.intro h.1 h.2.1
    · simpa only [AR,AS,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_neg hb] using h.2.2
  have hAW u v (hu : 0≤u) : |u*AR u v|≤C/δ ∧ |u*AS u v|≤C/δ := by
    have h := (hB δ ε κ u v hδ hδ1 hε hκ).2 hu hk
    by_cases hb : b=0
    · simpa only [AR,AS,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_pos hb] using And.intro h.1 h.2.1
    · simpa only [AR,AS,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_neg hb] using h.2.2
  have hD (u v:ℝ→ℝ) (x du dv:ℝ) (hu:HasDerivAt u du x) (hv:HasDerivAt v dv x) :
      HasDerivAt (fun z=>A (u z) (v z)) (AR (u x) (v x)*du+AS (u x) (v x)*dv) x := by
    have h := actual_smooth_theta_h_derivative δ ε κ hδ hδ1 hε hκ u v x du dv hu hv
    by_cases hb : b=0
    · simpa only [A,AR,AS,actualSmoothSlackFactor,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_pos hb] using h.1
    · simpa only [A,AR,AS,actualSmoothSlackFactor,actualSmoothSlackFactorR,actualSmoothSlackFactorS,if_neg hb] using h.2
  exact actual_smooth_pair_density_dominated_slot_graph Ω F G hG r t hr hR hSym hDom A AR AS _ _
    (div_nonneg hC (mul_nonneg hδ.le hε.le)) (div_nonneg hC hδ.le) hA hAC hARC hASC hAB hAW hD j
#print axioms actual_smooth_slack_slot_graph
end LiebFiniteSpinSewing
