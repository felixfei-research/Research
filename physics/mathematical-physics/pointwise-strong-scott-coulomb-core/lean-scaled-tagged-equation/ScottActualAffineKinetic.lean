import ScottActualAffineUnitary

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d)
local notation "∞s" => ((⊤:ℕ∞):WithTop ℕ∞)
set_option maxHeartbeats 1600000

theorem affine_unitary_ae {a:ℝ}(ha:0<a)(b:Space d)(u:L):
    affineL2Unitary ha b u=ᵐ[volume] (fun x=>(affineAmplitude a d:ℂ) • u (affineCoordinate a b x)):=
  affine_l2_map_ae ha b u

/-- Exact free kinetic graph under the actual normalized affine coordinate
change, first on genuine compact smooth fields. -/
theorem compact_affine_free_graph (f:Space d→H)(hf:ContDiff ℝ ∞s f)(hs:HasCompactSupport f)
    {a:ℝ}(ha:0<a)(b:Space d):
    let u:=compactFreeDom f ((contDiff_infty.mp hf) 2) hs
    let U:=affineL2Unitary (H:=H) ha b
    (U (u:L),(a^2:ℂ) • U (A u))∈(A).graph:=by
  intro u U
  let g:=affineScaledField f a b
  have hg:=affine_scaled_smooth f hf a b
  have hgs:=affine_scaled_compact f hs ha b
  let v:=compactFreeDom g ((contDiff_infty.mp hg) 2) hgs
  let c:ℂ:=affineAmplitude a d
  refine (A).mem_graph_iff.mpr ⟨c • v,?_,?_⟩
  · change c • (v:L)=U (u:L)
    apply Lp.ext
    have h1:((v:L):Space d→H)=ᵐ[volume] g:=MemLp.coeFn_toLp (hg.continuous.memLp_of_hasCompactSupport hgs)
    have h2:((u:L):Space d→H)=ᵐ[volume] f:=MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hs)
    filter_upwards [Lp.coeFn_smul c (v:L),h1,(affine_coordinate_quasi ha b).ae_eq_comp h2,affine_unitary_ae ha b (u:L)] with x h0 h1 h2 h3
    rw [h0,Pi.smul_apply,h1,h3]
    change (u:L) (affineCoordinate a b x)=f (affineCoordinate a b x) at h2
    rw [h2]
    rfl
  · change (A).toFun (c • v)=(a^2:ℂ) • U (A u)
    rw [map_smul]
    have h1:(A v:Space d→H)=ᵐ[volume] negLap g:=by
      rw [compact_free_map]
      exact MemLp.coeFn_toLp _
    have h2:(A u:Space d→H)=ᵐ[volume] negLap f:=by
      rw [compact_free_map]
      exact MemLp.coeFn_toLp _
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (A v),Lp.coeFn_smul (a^2:ℂ) (U (A u)),h1,
      (affine_coordinate_quasi ha b).ae_eq_comp h2,affine_unitary_ae ha b (A u)] with x h0 h3 h1 h2 h4
    change (c • A v) x=((a^2:ℂ) • U (A u)) x

    rw [h0,h3,Pi.smul_apply,Pi.smul_apply,h1,h4]
    change A u (affineCoordinate a b x)=negLap f (affineCoordinate a b x) at h2
    rw [h2]
    change c • negLap (affineScaledField f a b) x=(a^2:ℂ) • c • negLap f (a • (x-b))
    rw [affine_scaled_laplacian f ((contDiff_infty.mp hf) 2),RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    change c • ((a^2:ℝ):ℂ) • _ = (a^2:ℂ) • c • _
    rw [Complex.ofReal_pow,smul_comm c]

/-- The exact scaled free operator identity is valid on every actual
Fourier H² vector by strong graph approximation and closedness. -/
theorem actual_affine_free_graph {a:ℝ}(ha:0<a)(b:Space d)(u:(A).domain):
    let U:=affineL2Unitary (H:=H) ha b
    (U (u:L),(a^2:ℂ) • U (A u))∈(A).graph:=by
  intro U
  let q:=smooth_compact_component_graph_sequence Finset.univ u
  let v:=fun n=>compactFreeDom (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  have hV:Tendsto (fun n=>(v n:L)) atTop (𝓝 (u:L)):=q.strongU
  have hT:=q.strongComponent
  rw [component_full_eq] at hT
  have hT':Tendsto (fun n=>A (v n)) atTop (𝓝 (A u)):=hT.congr (fun n=>(compact_free_map _ _ _).symm)
  have h1:=U.continuous.continuousAt.tendsto.comp hV
  have h2: Tendsto (fun n=>(a^2:ℂ) • U (A (v n))) atTop (𝓝 ((a^2:ℂ) • U (A u))):=
    (U.continuous.continuousAt.tendsto.comp hT').const_smul _
  have hA:IsSelfAdjoint A:=actual_free_kinetic_selfadjoint
  have hc:IsClosed ((A).graph:Set (L×L)):=hA.isClosed
  exact hc.mem_of_tendsto (h1.prodMk_nhds h2) (Eventually.of_forall (fun n=>compact_affine_free_graph _ (q.smooth n) (q.compact n) ha b))

end
end ScottKinetic
#print axioms ScottKinetic.compact_affine_free_graph
#print axioms ScottKinetic.actual_affine_free_graph
