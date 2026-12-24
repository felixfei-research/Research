import LiebActualBRootLimitGraph

/-! Literal two-branch derivative identities for the now-realized
physical b graph, with the node s=0 handled by actual Sobolev locality. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {d : ℕ}
local notation "X" => (Fin (d+1)→ℝ)
local notation "J" => Fin (d+1)

theorem actual_B_graph_jet_branch (r s : ActualPhysicalRootApprox d)
    (hr : ∀ x,0≤r.f x) (hs : ∀ x,0≤s.f x)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (j : J) :
    ∀ᵐ x ∂volume,
      let b := slackB δ (r.f x) (s.f x)
      (s.f x≤r.f x→actualBGraphJet δ r s j x=δ*s.df j x) ∧
      (r.f x<s.f x→actualBGraphJet δ r s j x=
        (s.f x/b)*(s.df j x-r.df j x)+((s.f x-(slackC δ)^2*r.f x)/b)*r.df j x) := by
  filter_upwards [actual_physical_root_jet_locality s j] with x hx
  dsimp only
  constructor
  · intro hle
    by_cases h : 0<s.f x
    · simp [actualBGraphJet,actualBRCoeff,actualBSCoeff,not_lt.mpr hle,h]
    · have hz : s.f x=0 := le_antisymm (le_of_not_gt h) (hs x)
      simp [actualBGraphJet,actualBRCoeff,actualBSCoeff,not_lt.mpr hle,h,hx hz]
  · intro hlt
    unfold actualBGraphJet actualBRCoeff actualBSCoeff
    rw [if_pos hlt,if_pos hlt]
    have hb : 0<slackB δ (r.f x) (s.f x) := (mul_pos hδ ((hr x).trans_lt hlt)).trans_le
      (actual_slack_partition_bounds δ (r.f x) (s.f x) hδ.le hδ1 (hr x) (hs x)).2.2.2.2.2.2.1
    field_simp [hb.ne']
    ring
#print axioms actual_B_graph_jet_branch
end LiebFiniteSpinSewing
