import SemidiskSmoothGreen
import SemidiskBoundaryDistance
import SemidiskMollifierLimit
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff Convolution
namespace SemidiskPhysical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

theorem interiorRep_compact {Ω:Set Point} (hb:Bornology.IsBounded Ω) (u:H10 Ω) : HasCompactSupport (interiorRep u) := by
  obtain ⟨R,hR⟩:=hb.subset_closedBall (0:Point)
  apply (isCompact_closedBall (0:Point) R).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  apply hR
  by_contra H
  exact hz (interiorRep_zero u z H)

theorem ground_mass_integrable {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) : Integrable (mass Ω u:Point→ℝ) := 
  ((interiorRep_continuous ho hb hn hconv u hu).integrable_of_hasCompactSupport (interiorRep_compact hb u)).congr (interiorRep_ae ho hb hn u hu)

def sourceDensity {Ω:Set Point} (u:H10 Ω) (n:ℕ) (z:Point):ℝ :=
  planarLaplacian (mollify (absDelta n) (absDelta_pos n) (mass Ω u)) z+
    firstLambda Ω*mollify (absDelta n) (absDelta_pos n) (mass Ω u) z

theorem sourceDensity_nonneg {Ω:Set Point} (u:H10 Ω) (hu:WeakGround u) (n:ℕ) (z:Point):
    0≤sourceDensity u n z:=mollify_ground_subsolution u hu _ _ z

theorem sourceDensity_continuous {Ω:Set Point} (u:H10 Ω) (n:ℕ):Continuous (sourceDensity u n) :=
  (lap_continuous (mollify_ground_smooth u _ _)).add (continuous_const.mul (mollify_ground_smooth u _ _).continuous)

theorem sourceDensity_compact {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (u:H10 Ω) (n:ℕ):
    HasCompactSupport (sourceDensity u n) := by
  let f:=mollify (absDelta n) (absDelta_pos n) (mass Ω u)
  have hc:HasCompactSupport f:=moll_support_compact ho hb u _ _
  change HasCompactSupport (planarLaplacian f+fun z=>firstLambda Ω*f z)
  exact (lap_compact hc).add (hc.mul_left)

theorem mollify_integral (f:Point→ℝ) (hf:Integrable f) (ε:ℝ) (hε:0<ε) :
    (∫ z,mollify ε hε f z)=∫ z,f z := by
  have hk:Integrable (mollKernel ε hε):=(mollBump ε hε).integrable_normed
  simp_rw [mollify_flip]
  rw [integral_convolution _ hk hf,mollKernel_integral ε hε]
  simp

theorem sourceDensity_mass {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hn:Ω.Nonempty)
    (hconv:Convex ℝ Ω) (u:H10 Ω) (hu:WeakGround u) (n:ℕ):
    (∫ z,sourceDensity u n z)=firstLambda Ω*∫ z,mass Ω u z := by
  let f:=mollify (absDelta n) (absDelta_pos n) (mass Ω u)
  have hc:HasCompactSupport f:=moll_support_compact ho hb u _ _
  have hf:ContDiff ℝ ∞ f:=mollify_ground_smooth u _ _
  have hI:Integrable f:=hf.continuous.integrable_of_hasCompactSupport hc
  change (∫ z,planarLaplacian f z+firstLambda Ω*f z)=_
  rw [integral_add ((lap_continuous hf).integrable_of_hasCompactSupport (lap_compact hc)) (hI.const_mul _),
    integral_lap_zero hf hc,zero_add,integral_const_mul]
  rw [mollify_integral _ (ground_mass_integrable ho hb hn hconv u hu)]

theorem sourceDensity_test {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (u:H10 Ω)
    (n:ℕ) (φ:Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hpc:HasCompactSupport φ) :
    (∫ z,φ z*sourceDensity u n z)=
    ∫ z,mollify (absDelta n) (absDelta_pos n) (mass Ω u) z*(planarLaplacian φ z+firstLambda Ω*φ z) := by
  let f:=mollify (absDelta n) (absDelta_pos n) (mass Ω u)
  have hc:HasCompactSupport f:=moll_support_compact ho hb u _ _
  have hf:ContDiff ℝ ∞ f:=mollify_ground_smooth u _ _
  have h1:Integrable (fun z=>φ z*planarLaplacian f z):=(hφ.continuous.mul (lap_continuous hf)).integrable_of_hasCompactSupport (hpc.mul_right)
  have h2:Integrable (fun z=>φ z*(firstLambda Ω*f z)):=(hφ.continuous.mul (continuous_const.mul hf.continuous)).integrable_of_hasCompactSupport (hpc.mul_right)
  have h3:Integrable (fun z=>f z*planarLaplacian φ z):=(hf.continuous.mul (lap_continuous hφ)).integrable_of_hasCompactSupport (hc.mul_right)
  have h4:Integrable (fun z=>f z*(firstLambda Ω*φ z)):=(hf.continuous.mul (continuous_const.mul hφ.continuous)).integrable_of_hasCompactSupport (hc.mul_right)
  change (∫ z,φ z*(planarLaplacian f z+firstLambda Ω*f z))=_
  simp only [mul_add]
  rw [integral_add h1 h2,integral_add h3 h4,smooth_lap_green hf hφ hc hpc]
  congr 1
  apply integral_congr_ae
  filter_upwards with z;ring

theorem sourceDensity_test_limit {Ω:Set Point} (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (u:H10 Ω)
    (φ:Point→ℝ) (hφ:ContDiff ℝ ∞ φ) (hpc:HasCompactSupport φ) :
    Tendsto (fun n=>∫ z,φ z*sourceDensity u n z) atTop
      (𝓝 (∫ z,mass Ω u z*(planarLaplacian φ z+firstLambda Ω*φ z))) := by
  let F:Point→ℝ:=fun z=>planarLaplacian φ z+firstLambda Ω*φ z
  have hF:Continuous F:=(lap_continuous hφ).add (continuous_const.mul hφ.continuous)
  have hFc:HasCompactSupport F:=(lap_compact hpc).add (hpc.mul_left)
  let v:PlaneMass:=(hF.memLp_of_hasCompactSupport hFc).toLp F
  have hEq(n:ℕ): (∫ z,φ z*sourceDensity u n z)=
      ⟪v,(mollify_memLp (absDelta n) (absDelta_pos n) (mass Ω u) (Lp.memLp (mass Ω u))).toLp
        (mollify (absDelta n) (absDelta_pos n) (mass Ω u))⟫_ℝ := by
    rw [sourceDensity_test ho hb u n φ hφ hpc,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hF.memLp_of_hasCompactSupport hFc).coeFn_toLp,
      (mollify_memLp (absDelta n) (absDelta_pos n) (mass Ω u) (Lp.memLp (mass Ω u))).coeFn_toLp] with z hv hz
    change v z=_ at hv
    rw [hv,hz]
    rfl
  have hlim:⟪v,mass Ω u⟫_ℝ=(∫ z,mass Ω u z*F z) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hF.memLp_of_hasCompactSupport hFc).coeFn_toLp] with z hv
    change v z=_ at hv
    rw [hv];rfl
  change Tendsto _ atTop (𝓝 (∫ z,mass Ω u z*F z))
  rw [←hlim]
  simp_rw [hEq]
  exact (innerSL ℝ v).continuous.continuousAt.tendsto.comp (mollify_L2_limit (mass Ω u))

#print axioms sourceDensity_mass
#print axioms sourceDensity_test_limit
end SemidiskPhysical
