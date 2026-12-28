import RubinsteinDukeGaussianBlockKernel
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_complex_word_expectation_append (n:ℕ)(d:ℝ)(k l:ℕ)
    (F:List (RDAttempt n)→ℂ):
    rdComplexWordExpectation n d (k+l) F=
      rdComplexWordExpectation n d k (fun pre=>
        rdComplexWordExpectation n d l (fun suf=>F (pre++suf))):=by
  induction k generalizing F with
  | zero=>simp [rdComplexWordExpectation]
  | succ k ih=>
    rw [Nat.succ_add]
    simp only [rdComplexWordExpectation]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    rfl

theorem rd_complex_word_expectation_congr_length (n:ℕ)(d:ℝ)(k:ℕ)
    (F G:List (RDAttempt n)→ℂ)(h:∀ as,as.length=k → F as=G as):
    rdComplexWordExpectation n d k F=rdComplexWordExpectation n d k G:=by
  induction k generalizing F G with
  | zero=>exact h [] rfl
  | succ k ih=>
    simp only [rdComplexWordExpectation]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply ih
    intro as has
    exact h (a::as) (by simp [has])

/-- Each entry is an arbitrary real characteristic frequency and a
nonnegative physical duration. All blocks are consecutive in the
same native word, with occupation carried across boundaries. -/
noncomputable def rdCubicJointWordCount (n:ℕ)(d:ℝ):List (ℝ×ℝ)→ℕ
 | []=>0
 | (θ,T)::bs=>rdCubicClockAttemptCount n d T+rdCubicJointWordCount n d bs

noncomputable def rdCubicJointWordCharacteristic (n:ℕ)(d:ℝ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):List (ℝ×ℝ)→ℂ
 | []=>1
 | (θ,T)::bs=>
    let k:=rdCubicClockAttemptCount n d T
    rdNativeWordCharacteristic d θ S (as.take k)*
      rdCubicJointWordCharacteristic n d (rdNativeOccupationEnd S (as.take k)) (as.drop k) bs

noncomputable def rdCubicJointConditionalCharacteristic (n:ℕ)(d:ℝ):List (ℝ×ℝ)→Finset (Fin (n+1))→ℂ
 | []=>fun _=>1
 | (θ,T)::bs=>rdComplexOccupationBlockKernel n d θ (rdCubicClockAttemptCount n d T)
      (rdCubicJointConditionalCharacteristic n d bs)

theorem rd_cubic_joint_exact_native_word (n:ℕ)(d:ℝ)(hd:0≤d)(bs:List (ℝ×ℝ))(S:Finset (Fin (n+1))):
    rdCubicJointConditionalCharacteristic n d bs S=
      rdComplexWordExpectation n d (rdCubicJointWordCount n d bs)
        (fun as=>rdCubicJointWordCharacteristic n d S as bs):=by
  induction bs generalizing S with
  | nil=>rfl
  | cons p bs ih=>
    obtain ⟨θ,T⟩:=p
    let m:=rdCubicClockAttemptCount n d T
    let l:=rdCubicJointWordCount n d bs
    simp only [rdCubicJointConditionalCharacteristic,rdCubicJointWordCount]
    rw [rd_complex_word_expectation_append]
    unfold rdComplexOccupationBlockKernel
    apply rd_complex_word_expectation_congr_length
    intro pre hpre
    have hp:pre.length=m:=hpre
    have HE:∀ suf:List (RDAttempt n),
      rdCubicJointWordCharacteristic n d S (pre++suf) ((θ,T)::bs)=
        rdNativeWordCharacteristic d θ S pre*
          rdCubicJointWordCharacteristic n d (rdNativeOccupationEnd S pre) suf bs:=by
      intro suf
      simp only [rdCubicJointWordCharacteristic]
      change rdNativeWordCharacteristic d θ S ((pre++suf).take m)*
        rdCubicJointWordCharacteristic n d (rdNativeOccupationEnd S ((pre++suf).take m))
          ((pre++suf).drop m) bs=_
      rw [←hp]
      simp
    simp_rw [HE,rd_complex_word_expectation_smul,←ih]

noncomputable def rdGaussianIncrementFactor (d θ T:ℝ):ℂ:=
    Complex.exp (-((θ^2/2*(2*occDensity d*(1-occDensity d)*T):ℝ):ℂ))

noncomputable def rdGaussianJointIncrementFactor (d:ℝ):List (ℝ×ℝ)→ℂ
 | []=>1
 | (θ,T)::bs=>rdGaussianJointIncrementFactor d bs*rdGaussianIncrementFactor d θ T

/-- Conditional joint characteristic converges in L¹ of actual
stationary occupancy, for any finite list of consecutive normalized
cubic time blocks and arbitrary real frequencies. -/
theorem rd_cubic_joint_conditional_gaussian_L1 (d:ℝ)(hd:0≤d)(bs:List (ℝ×ℝ))
    (hbs:∀ p∈bs,0≤p.2):
    Tendsto (fun n:ℕ=>rdExpectation (occDensity d) (fun S=>
      ‖rdCubicJointConditionalCharacteristic n d bs S-rdGaussianJointIncrementFactor d bs‖)) atTop (𝓝 0):=by
  induction bs with
  | nil=>
    simp only [rdCubicJointConditionalCharacteristic,rdGaussianJointIncrementFactor,sub_self,norm_zero]
    have H:∀ n:ℕ,rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=fun _=>map_zero _
    simp_rw [H]
    exact tendsto_const_nhds
  | cons p bs ih=>
    obtain ⟨θ,T⟩:=p
    have hT:0≤T:=hbs _ (List.mem_cons_self)
    have Htail:=ih (fun p hp=>hbs p (List.mem_cons_of_mem _ hp))
    have Hhead:=rd_stationary_conditional_current_gaussian_L1_limit d θ T hd hT
      (fun n=>rdCubicClockAttemptCount n d T) (rd_actual_cubic_clock_floor_limit d T hd hT)
    have Hsum:=Htail.add (Hhead.const_mul ‖rdGaussianJointIncrementFactor d bs‖)
    simp only [mul_zero,add_zero] at Hsum
    apply squeeze_zero' _ _ Hsum
    · filter_upwards with n
      have hρ:=rdOccDensity_interval d hd
      have H:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 (fun _=>0)
        (fun S:Finset (Fin (n+1))=>‖rdCubicJointConditionalCharacteristic n d ((θ,T)::bs) S-
          rdGaussianJointIncrementFactor d ((θ,T)::bs)‖) (fun _=>norm_nonneg _)
      have hz:rdExpectation (ι:=Fin (n+1)) (occDensity d) (fun _=>0)=0:=map_zero _
      rwa [hz] at H
    · filter_upwards with n
      exact rd_complex_block_L1_gaussian_error n d θ hd (rdCubicClockAttemptCount n d T)
        (rdCubicJointConditionalCharacteristic n d bs) (rdGaussianJointIncrementFactor d bs)
        (rdGaussianIncrementFactor d θ T)

noncomputable def rdCubicJointCharacteristic (n:ℕ)(d:ℝ)(bs:List (ℝ×ℝ)):ℂ:=
    rdComplexStationaryWordExpectation n d (rdCubicJointWordCount n d bs)
      (fun S as=>rdCubicJointWordCharacteristic n d S as bs)

/-- Actual joint characteristic convergence for the finite list of
consecutive native current increments. Gaussian factors multiply,
so all arbitrary frequencies have the independent Gaussian block law.
No path-space weak convergence theorem is invoked. -/
theorem rd_actual_cubic_joint_gaussian_characteristic_limit (d:ℝ)(hd:0≤d)(bs:List (ℝ×ℝ))
    (hbs:∀ p∈bs,0≤p.2):
    Tendsto (fun n:ℕ=>rdCubicJointCharacteristic n d bs) atTop (𝓝 (rdGaussianJointIncrementFactor d bs)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H:=rd_cubic_joint_conditional_gaussian_L1 d hd bs hbs
  apply squeeze_zero' _ _ H
  · filter_upwards with n
    exact norm_nonneg _
  · filter_upwards with n
    unfold rdCubicJointCharacteristic rdComplexStationaryWordExpectation
    let c:=rdGaussianJointIncrementFactor d bs
    have hρ:=rdOccDensity_interval d hd
    have hsum:∑ S:Finset (Fin (n+1)),(rdProductWeight (occDensity d) S:ℂ)=1:=by
      have H:=rdExpectation_one (ι:=Fin (n+1)) (occDensity d)
      change (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*1)=1 at H
      simp only [mul_one] at H
      exact_mod_cast H
    simp_rw [←rd_cubic_joint_exact_native_word n d hd bs]
    change ‖(∑ S:Finset (Fin (n+1)),(rdProductWeight (occDensity d) S:ℂ)*
        rdCubicJointConditionalCharacteristic n d bs S)-c‖≤_
    have E:(∑ S:Finset (Fin (n+1)),(rdProductWeight (occDensity d) S:ℂ)*c)=c:=by
      rw [←Finset.sum_mul,hsum,one_mul]
    rw [←E,←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    refine (norm_sum_le _ _).trans ?_
    change _≤∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*‖rdCubicJointConditionalCharacteristic n d bs S-c‖
    apply Finset.sum_le_sum
    intro S _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rdProductWeight_nonnegative _ hρ.1 hρ.2 _)]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_cubic_joint_exact_native_word
#print axioms RubinsteinDuke.rd_cubic_joint_conditional_gaussian_L1
#print axioms RubinsteinDuke.rd_actual_cubic_joint_gaussian_characteristic_limit
