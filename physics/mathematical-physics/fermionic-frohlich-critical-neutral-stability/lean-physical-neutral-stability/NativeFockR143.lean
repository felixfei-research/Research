import NativeFockR142
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem jointFockMass_interpolate (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))(X:ι→PhysSpace)(t:ℝ):
    jointFockMass K (fockLinearCombine u v t) X=quadInterpolate
      (jointFockMass K u X) (jointFockMass K v X)
      (jointFockMass K (fockLinearCombine u v 1) X) (jointFockMass K (fockLinearCombine u v (-1)) X) t := by
  unfold jointFockMass finiteFockEnergy
  rw [←quad_interpolate_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h:=Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  exact sector_energy_interpolate _ _
    (joint_slice_memLp (μ:=ν n) _ (hsu n h).continuous (hcu n h) X)
    (joint_slice_memLp (μ:=ν n) _ (hsv n h).continuous (hcv n h) X) t

theorem coreNumber_interpolate (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))(X:ι→PhysSpace)(t:ℝ):
    unshiftedNumberActual K (fun n z=>fockLinearCombine u v t n (X,z))=quadInterpolate
      (unshiftedNumberActual K (fun n z=>u n (X,z))) (unshiftedNumberActual K (fun n z=>v n (X,z)))
      (unshiftedNumberActual K (fun n z=>fockLinearCombine u v 1 n (X,z)))
      (unshiftedNumberActual K (fun n z=>fockLinearCombine u v (-1) n (X,z))) t := by
  unfold unshiftedNumberActual
  rw [←quad_interpolate_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h:=Nat.succ_le_of_lt (Finset.mem_range.mp hn)
  rw [←quad_interpolate_mul]
  congr 1
  exact sector_energy_interpolate _ _
    (joint_slice_memLp (μ:=ν (n+1)) _ (hsu _ h).continuous (hcu _ h) X)
    (joint_slice_memLp (μ:=ν (n+1)) _ (hsv _ h).continuous (hcv _ h) X) t

theorem linear_combine_joint_partial {n:ℕ}(u v:∀ n,(ι→PhysSpace)×Sector n→E)(t:ℝ)
    (hu:ContDiff ℝ 1 (u n))(hv:ContDiff ℝ 1 (v n))(X:ι→PhysSpace)(d:ι→PhysSpace)(z:Sector n):
    jointPartial (fockLinearCombine u v t n) X d z=jointPartial (u n) X d z+t•jointPartial (v n) X d z := by
  unfold jointPartial fockLinearCombine
  change (fderiv ℝ (u n+fun p=>t•v n p) (X,z)) _ = _
  rw [fderiv_add (hu.differentiable le_rfl _) ((hv.const_smul t).differentiable le_rfl _)]
  change (fderiv ℝ (u n) (X,z)+fderiv ℝ (t•v n) (X,z)) _ = _
  rw [fderiv_const_smul_of_field,ContinuousLinearMap.add_apply]
  rfl

theorem coreKinetic_interpolate (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))(X:ι→PhysSpace)(t:ℝ):
    physicalLocalKinetic K (coreElectronicPartial (fockLinearCombine u v t) X)=quadInterpolate
      (physicalLocalKinetic K (coreElectronicPartial u X)) (physicalLocalKinetic K (coreElectronicPartial v X))
      (physicalLocalKinetic K (coreElectronicPartial (fockLinearCombine u v 1) X))
      (physicalLocalKinetic K (coreElectronicPartial (fockLinearCombine u v (-1)) X)) t := by
  unfold physicalLocalKinetic finiteFockEnergy coreElectronicPartial
  rw [←quad_interpolate_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←quad_interpolate_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [←quad_interpolate_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have h:=Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  let d:=electronicDirection i (physBasis l)
  have he(s:ℝ):jointPartial (fockLinearCombine u v s n) X d=(fun z=>jointPartial (u n) X d z+s•jointPartial (v n) X d z):=
    funext (linear_combine_joint_partial u v s (hsu n h) (hsv n h) X d)
  dsimp [d] at he
  simp_rw [he]
  exact sector_energy_interpolate _ _
    (joint_partial_memLp (μ:=ν n) _ (hsu n h) (hcu n h) X d)
    (joint_partial_memLp (μ:=ν n) _ (hsv n h) (hcv n h) X d) t

theorem any_physical_field_slice_integrable (K:ℕ)(ψ:∀ n,(ι→PhysSpace)×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n))
    (X:ι→PhysSpace)(i:ι):
    Integrable (fun y=>physicalCoulombField (X i) y*finiteDensityJoint K ψ (X,y)) volume := by
  let φ:=finiteDensityJoint K ψ
  have hφ:=actual_finite_joint_density_C1 K ψ hs hc
  have hφX:ContDiff ℝ 1 (fun y=>φ (X,y)):=hφ.1.comp (by fun_prop)
  have hS:= (actual_scaled_fixed_radial_weak_pairing 1 (by norm_num) (X i) (fun y=>φ (X,y)) hφX).1
  simp_rw [mul_comm (φ (X,_)) _,←show fixedRadiusS 1 i X=scaledShortProfile 1 (((1:ℝ)⁻¹)^2) fixedRadialShort (X i) from rfl] at hS
  let f:=fixedRadiusL 1 i X
  let u:∀ n,Sector n→E:=fun n z=>ψ n (X,z)
  have hu(n:ℕ)(hn:n≤K):MemLp (u n) 2 (ν n):=joint_slice_memLp (μ:=ν n) (ψ n) (hs n hn).continuous (hc n hn) X
  have hf:=fixed_radius_L_memLp 1 (by norm_num) i X
  have hL:Integrable (fun y=>f y*φ (X,y)) volume:=actual_field_smeared_integrable K u f hf hu
  simp_rw [fixed_radius_coulomb_split 1 (by norm_num) i X,add_mul]
  exact hL.add hS

end NeutralFrohlichFock
