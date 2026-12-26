import NativeFockR140
noncomputable section
set_option maxHeartbeats 600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

def fockLinearCombine (u v:∀ n,(ι→PhysSpace)×Sector n→E)(t:ℝ)(n:ℕ)(p:(ι→PhysSpace)×Sector n):E:=u n p+t•v n p

def quadInterpolate (a b c d t:ℝ):ℝ:=a+(t/2)*(c-d)+t^2*b

theorem sector_energy_interpolate {n:ℕ}(u v:Sector n→E)(hu:MemLp u 2 (ν n))(hv:MemLp v 2 (ν n))(t:ℝ):
    sectorEnergy (fun z=>u z+t•v z)=quadInterpolate (sectorEnergy u) (sectorEnergy v)
      (sectorEnergy (fun z=>u z+(1:ℝ)•v z)) (sectorEnergy (fun z=>u z+(-1:ℝ)•v z)) t := by
  rw [energy_add_scaled u v t hu hv,energy_add_scaled u v 1 hu hv,energy_add_scaled u v (-1) hu hv]
  unfold quadInterpolate;ring

theorem quad_interpolate_sum {I:Type*}(s:Finset I)(a b c d:I→ℝ)(t:ℝ):
    ∑ i∈s,quadInterpolate (a i) (b i) (c i) (d i) t=
      quadInterpolate (∑ i∈s,a i) (∑ i∈s,b i) (∑ i∈s,c i) (∑ i∈s,d i) t:=by
  unfold quadInterpolate
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.mul_sum]

theorem quad_interpolate_mul (a b c d t k:ℝ): k*quadInterpolate a b c d t=quadInterpolate (k*a) (k*b) (k*c) (k*d) t:=by
  unfold quadInterpolate;ring

theorem quad_interpolate_integral {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {a b c d:X→ℝ}(ha:Integrable a μ)(hb:Integrable b μ)(hc:Integrable c μ)(hd:Integrable d μ)(t:ℝ):
    (∫ x,quadInterpolate (a x) (b x) (c x) (d x) t ∂μ)=
      quadInterpolate (∫ x,a x ∂μ) (∫ x,b x ∂μ) (∫ x,c x ∂μ) (∫ x,d x ∂μ) t:=by
  unfold quadInterpolate
  have h1:=integral_add (ha.add ((hc.sub hd).const_mul (t/2))) (hb.const_mul (t^2))
  have h2:=integral_add ha ((hc.sub hd).const_mul (t/2))
  simp only [Pi.add_apply,Pi.sub_apply] at h1 h2
  rw [h1,h2]
  rw [integral_const_mul,integral_const_mul,integral_sub hc hd]

theorem any_sect_field_pair_integrable {n:ℕ}
    (u:(ι→PhysSpace)×Sector n→E)(v:(ι→PhysSpace)×Sector (n+1)→E)
    (hu:Continuous u)(hv:Continuous v)(hc:HasCompactSupport u)(X:ι→PhysSpace)(y:PhysSpace):
    Integrable (fun z=>inner ℝ (u (X,z)) (v (X,Fin.cons y z))) (ν n) := by
  have hcont1:Continuous (fun z:Sector n=>u (X,z)):=hu.comp (continuous_const.prodMk continuous_id)
  have hcont2:Continuous (fun z:Sector n=>v (X,Fin.cons y z)):=hv.comp (continuous_const.prodMk (by
    apply continuous_pi
    intro j;refine Fin.cases ?_ (fun i=>?_) j
    · simpa using continuous_const (y:=y)
    · simpa using continuous_apply i))
  apply (hcont1.inner (𝕜:=ℝ) hcont2).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (joint_slice_compact u hc X)
  intro z hz
  by_contra HH
  have h0:u (X,z)=0:=by by_contra h;exact HH (subset_tsupport _ h)
  exact hz (by simp [h0])

theorem finite_density_interpolate (K:ℕ)(u v:∀ n,(ι→PhysSpace)×Sector n→E)
    (hsu:∀ n≤K,ContDiff ℝ 1 (u n))(hsv:∀ n≤K,ContDiff ℝ 1 (v n))
    (hcu:∀ n≤K,HasCompactSupport (u n))(hcv:∀ n≤K,HasCompactSupport (v n))
    (X:ι→PhysSpace)(y:PhysSpace)(t:ℝ):
    finiteDensityJoint K (fockLinearCombine u v t) (X,y)=quadInterpolate
      (finiteDensityJoint K u (X,y)) (finiteDensityJoint K v (X,y))
      (finiteDensityJoint K (fockLinearCombine u v 1) (X,y))
      (finiteDensityJoint K (fockLinearCombine u v (-1)) (X,y)) t := by
  unfold finiteDensityJoint finiteFieldDensity
  rw [←quad_interpolate_mul,←quad_interpolate_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [←quad_interpolate_mul]
  unfold sectorFieldDensity
  have cc(s:ℝ)(m:ℕ)(hm:m≤K):Continuous (fockLinearCombine u v s m):=
    (hsu m hm).continuous.add ((hsv m hm).continuous.const_smul s)
  have cp(s:ℝ)(m:ℕ)(hm:m≤K):HasCompactSupport (fockLinearCombine u v s m):=(hcu m hm).add (hcv m hm).smul_left
  have h0:=Nat.le_of_lt (Finset.mem_range.mp hn)
  have h1:=Nat.succ_le_of_lt (Finset.mem_range.mp hn)
  rw [←quad_interpolate_integral
    (any_sect_field_pair_integrable _ _ (hsu n h0).continuous (hsu (n+1) h1).continuous (hcu n h0) X y)
    (any_sect_field_pair_integrable _ _ (hsv n h0).continuous (hsv (n+1) h1).continuous (hcv n h0) X y)
    (any_sect_field_pair_integrable _ _ (cc 1 n h0) (cc 1 (n+1) h1) (cp 1 n h0) X y)
    (any_sect_field_pair_integrable _ _ (cc (-1) n h0) (cc (-1) (n+1) h1) (cp (-1) n h0) X y)]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  unfold fockLinearCombine quadInterpolate
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

end NeutralFrohlichFock
