import SemidiskConvolutionBound
import SemidiskSmoothSubsolution
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def groundFrequency (Ω:Set Point):ℝ := Real.sqrt (firstLambda Ω)
theorem groundFrequency_pos {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    0<groundFrequency Ω:=Real.sqrt_pos.2 (firstLambda_positive ho hb hn)
theorem groundFrequency_sq {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty) :
    groundFrequency Ω^2=firstLambda Ω:=Real.sq_sqrt (firstLambda_positive ho hb hn).le

def groundMeanRadius (Ω:Set Point):ℝ := (groundFrequency Ω+1)⁻¹

theorem groundMeanRadius_pos (Ω:Set Point) : 0<groundMeanRadius Ω:=by unfold groundMeanRadius groundFrequency;positivity

theorem groundMeanRadius_small (Ω:Set Point) : groundFrequency Ω*groundMeanRadius Ω≤1 := by
  have hk:0≤groundFrequency Ω:=Real.sqrt_nonneg _
  unfold groundMeanRadius
  rw [←div_eq_mul_inv]
  exact (div_le_one (by linarith)).mpr (by linarith)

def groundMollBound (Ω:Set Point):ℝ :=
  let R:=groundMeanRadius Ω
  ‖((radialKernel_smooth R).continuous.memLp_of_hasCompactSupport (radialKernel_compact (groundMeanRadius_pos Ω)) :
      MemLp (radialKernel R) 2 volume).toLp (radialKernel R)‖/radialFactor (groundFrequency Ω) R

theorem groundMollBound_nonneg (Ω:Set Point):0≤groundMollBound Ω := by
  unfold groundMollBound
  exact div_nonneg (norm_nonneg _) (radialFactor_pos (Real.sqrt_nonneg _) (groundMeanRadius_pos Ω) (groundMeanRadius_small Ω)).le

theorem ground_moll_uniform {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) (ε:ℝ) (hε:0<ε) (x:Point) :
    0≤mollify ε hε (mass Ω u) x ∧ mollify ε hε (mass Ω u) x≤groundMollBound Ω := by
  refine ⟨mollify_nonneg hu.2.1 ε hε x,?_⟩
  let k:=groundFrequency Ω
  let R:=groundMeanRadius Ω
  let m:=mass Ω u
  let f:=mollify ε hε m
  have hf:ContDiff ℝ ∞ f:=mollify_ground_smooth u ε hε
  have hLp:MemLp f 2 volume:=mollify_memLp ε hε m (Lp.memLp m)
  have hN:‖hLp.toLp f‖≤1:=by
    have H:=mollify_norm_bound ε hε m (Lp.memLp m)
    change ‖hLp.toLp f‖≤‖(Lp.memLp m).toLp m‖ at H
    rw [Lp.toLp_coeFn] at H
    rw [show ‖m‖=1 from hu.1] at H
    exact H
  have hk:0≤k:=Real.sqrt_nonneg _
  have hR:0<R:=groundMeanRadius_pos Ω
  have hs:k*R≤1:=groundMeanRadius_small Ω
  have hP(z:Point):0≤planarLaplacian f z+k^2*f z := by
    change 0≤planarLaplacian f z+groundFrequency Ω^2*f z
    rw [groundFrequency_sq ho hb hn]
    exact mollify_ground_subsolution u hu ε hε z
  let K:PlaneMass:=((radialKernel_smooth R).continuous.memLp_of_hasCompactSupport (radialKernel_compact hR)).toLp (radialKernel R)
  have H:f x≤‖hLp.toLp f‖*‖K‖/radialFactor k R:=radial_uniform_readout hf hLp hk hR hs hP x
  have H2:‖hLp.toLp f‖*‖K‖/radialFactor k R≤‖K‖/radialFactor k R:=by
    apply div_le_div_of_nonneg_right _ (radialFactor_pos hk hR hs).le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (norm_nonneg K)
  exact H.trans H2

theorem ground_mass_uniform_ae {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (u:H10 Ω) (hu:WeakGround u) :
    ∀ᵐ z ∂(volume:Measure Point),0≤mass Ω u z ∧ mass Ω u z≤groundMollBound Ω := by
  filter_upwards [mollify_ae_limit (mass Ω u) (Lp.memLp (mass Ω u))] with z hz
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hz (fun n=>(ground_moll_uniform ho hb hn u hu _ (absDelta_pos n) z).1),
    le_of_tendsto_of_tendsto' hz tendsto_const_nhds (fun n=>(ground_moll_uniform ho hb hn u hu _ (absDelta_pos n) z).2)⟩

#print axioms groundFrequency_sq
#print axioms ground_moll_uniform
#print axioms ground_mass_uniform_ae
end SemidiskPhysical
