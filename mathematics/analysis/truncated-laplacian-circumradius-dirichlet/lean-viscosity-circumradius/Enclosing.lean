import Contact
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening
namespace TruncatedCircumradius
open Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
def radiusFrom (K : Set V) (c : V) : ℝ := sSup ((fun x => ‖x-c‖) '' K)
def circumradius (K : Set V) : ℝ := sInf (Set.range (radiusFrom K))
theorem radiusFrom_attained {K : Set V} (hK : IsCompact K) (hn : K.Nonempty) (c : V) :
    ∃ x ∈ K, ‖x-c‖ = radiusFrom K c ∧ ∀ y ∈ K, ‖y-c‖ ≤ radiusFrom K c := by
  obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn hn
    (show Continuous (fun z : V => ‖z-c‖) by fun_prop).continuousOn
  have hs : IsGreatest ((fun z : V => ‖z-c‖) '' K) ‖x-c‖ := by
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact hm hz
  have hr := hs.csSup_eq
  exact ⟨x,hx,hr.symm,fun y hy => by change ‖y-c‖ ≤ sSup _; rw [hr]; exact hm hy⟩

theorem radiusFrom_le_add_dist {K : Set V} (hK : IsCompact K) (hn : K.Nonempty) (c d : V) :
    radiusFrom K c ≤ radiusFrom K d + dist c d := by
  obtain ⟨x,hx,hxr,_⟩ := radiusFrom_attained hK hn c
  obtain ⟨y,hy,hyR,hM⟩ := radiusFrom_attained hK hn d
  rw [← hxr,← dist_eq_norm]
  exact (dist_triangle x d c).trans (add_le_add (by simpa [dist_eq_norm] using hM x hx) (by rw [dist_comm]))

theorem exists_enclosing_center {K : Set V} (hK : IsCompact K) (hn : K.Nonempty) :
    ∃ c : V, radiusFrom K c = circumradius K ∧ ∀ d, radiusFrom K c ≤ radiusFrom K d := by
  obtain ⟨x,hx⟩ := hn
  have hn : K.Nonempty := ⟨x,hx⟩
  have hL : LipschitzWith 1 (radiusFrom K) := by
    apply LipschitzWith.of_dist_le_mul
    intro c d
    rw [NNReal.coe_one, one_mul,Real.dist_eq,abs_le]
    constructor
    · have h := radiusFrom_le_add_dist hK hn d c
      rw [dist_comm d c] at h
      linarith
    · linarith [radiusFrom_le_add_dist hK hn c d]
  let r := radiusFrom K x
  have hnon : 0 ≤ r := by
    obtain ⟨y,hy,h,_⟩ := radiusFrom_attained hK hn x
    change 0 ≤ radiusFrom K x
    rw [← h]
    exact norm_nonneg _
  obtain ⟨c,hc,hm⟩ := (isCompact_closedBall x r).exists_isMinOn
    ⟨x,Metric.mem_closedBall_self hnon⟩ hL.continuous.continuousOn
  have hm' (d : V) : radiusFrom K c ≤ radiusFrom K d := by
    by_cases hd : d ∈ Metric.closedBall x r
    · exact hm hd
    · have hxd : r < ‖x-d‖ := by
        rw [Metric.mem_closedBall, dist_comm,dist_eq_norm] at hd
        exact lt_of_not_ge hd
      obtain ⟨_,_,_,hdm⟩ := radiusFrom_attained hK hn d
      exact (hm (Metric.mem_closedBall_self hnon)).trans (hxd.le.trans (hdm x hx))
  have hs : IsLeast (Set.range (radiusFrom K)) (radiusFrom K c) := by
    refine ⟨mem_range_self _,?_⟩
    rintro y ⟨d,rfl⟩
    exact hm' d
  exact ⟨c,hs.csInf_eq.symm,hm'⟩
end
end TruncatedCircumradius
