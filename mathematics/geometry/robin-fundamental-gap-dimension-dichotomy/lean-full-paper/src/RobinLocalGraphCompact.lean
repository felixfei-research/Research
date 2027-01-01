import RobinH1Restriction
import RobinSolidBodyExtraction
import RobinJointVariableGraph
import RobinHausdorffIndicator
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1800000
variable {dim : ℕ}
def ballRegion (c:Point dim) (R:ℝ) (hR:0<R):Region dim :=
  ⟨ball c R,isOpen_ball,isBounded_ball,convex_ball _ _,⟨c,mem_ball_self hR⟩⟩
def ballRestrictRegion (D:Region dim) (c:Point dim) (R:ℝ) (hc:c∈D.carrier) (hR:0<R):Region dim :=
  ⟨D.carrier∩ball c R,D.open_carrier.inter isOpen_ball,D.bounded.subset inter_subset_left,
    D.convex.inter (convex_ball _ _),⟨c,hc,mem_ball_self hR⟩⟩
theorem ball_restrict_zero_ae (D:Region dim) (c:Point dim) (R:ℝ) (hc:c∈D.carrier) (hR:0<R) (u:H1 D) :
    let B:=ballRestrictRegion D c R hc hR
    (zeroExtendLp B (H1Mass B (restrictH1 B D inter_subset_left u)):Point dim→ℝ)=ᵐ[volume]
      (ball c R).indicator (zeroExtendLp D (H1Mass D u)) := by
  dsimp only
  let B:=ballRestrictRegion D c R hc hR
  have H:= (ae_eq_restrict_iff_indicator_ae_eq B.open_carrier.measurableSet).mp
    (restrict_H1_mass_ae B D inter_subset_left u)
  filter_upwards [zero_extend_ae B (H1Mass B (restrictH1 B D inter_subset_left u)),
    zero_extend_ae D (H1Mass D u),H] with z h1 h2 h3
  rw [h1,h3]
  change (D.carrier∩ball c R).indicator (H1Mass D u) z=_
  by_cases hz:z∈ball c R
  · rw [indicator_of_mem hz,h2]
    by_cases hD:z∈D.carrier <;> simp [hD,hz]
  · rw [indicator_of_notMem hz,indicator_of_notMem (fun hx=>hz hx.2)]
theorem local_graph_compact (D:ℕ→Region dim) (c:Point dim) {r R:ℝ}
    (hr:0<r) (hR:r≤R) (hb:∀ n,ball c r⊆(D n).carrier)
    {N:ℕ} (u:∀ n,Fin N→H1 (D n)) (M:ℝ) (hM:∀ n i,‖u n i‖≤M) :
    let E:=fun n=>ballRestrictRegion (D n) c R (hb n (mem_ball_self hr)) (hr.trans_le hR)
    ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∀ i,∃ v:Lp ℝ 2 (volume:Measure (Point dim)),
      Tendsto (fun n=>zeroExtendLp (E (φ n)) (H1Mass (E (φ n)) (restrictH1 (E (φ n)) (D (φ n)) inter_subset_left (u (φ n) i)))) atTop (𝓝 v) := by
  dsimp only
  let A:=ballRegion c R (hr.trans_le hR)
  let E:=fun n=>ballRestrictRegion (D n) c R (hb n (mem_ball_self hr)) (hr.trans_le hR)
  have hEA (n:ℕ):(E n).carrier⊆A.carrier:=inter_subset_right
  have hB (n:ℕ):ball c r⊆(E n).carrier:=fun z hz=>⟨hb n hz,ball_subset_ball hR hz⟩
  obtain ⟨K,hK,hKA,φ,hφ,hHaus⟩:=solid_body_subsequence A E hEA hr hB
  have hI:=region_hausdorff_indicator A (E∘φ) K hHaus
  obtain ⟨ψ,hψ,v,hv,hw,hm⟩:=joint_variable_graph_compact A (E∘φ) K
    (fun n=>hEA (φ n)) hr (hr.le.trans hR) (fun n=>hB (φ n))
    (fun n z hz=>by have H: z∈ball c R := hz.2; exact (mem_ball.mp H).le)
    hI (fun n i=>restrictH1 (E (φ n)) (D (φ n)) inter_subset_left (u (φ n) i)) M
    (fun n i=>(restrict_H1_norm _ _ _ _).trans (hM _ _))
  refine ⟨φ∘ψ,hφ.comp hψ,fun i=>⟨zeroExtendLp A (massMap A.carrier (v i)),?_⟩⟩
  have hC:Continuous (zeroExtendLp A) := by
    apply LipschitzWith.continuous (K:=1)
    intro a b
    rw [edist_dist,edist_dist]
    simp only [ENNReal.coe_one,one_mul]
    simp only [dist_eq_norm,←zero_extend_sub,zero_extend_norm]
    exact le_rfl
  have H:=(hC.continuousAt.tendsto).comp (hm i)
  apply H.congr
  intro n
  change zeroExtendLp A (massMap A.carrier (ambientGraph (E (φ (ψ n))) A _))=_
  rw [ambient_graph_mass,ambient_embed_global _ _ (hEA _)]
  rfl
#print axioms ball_restrict_zero_ae
#print axioms local_graph_compact
end RobinFull
