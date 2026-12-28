import ScottTFWeakHartreeLocal

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
set_option maxHeartbeats 1600000

def tfLocalHartree (S:Set X)(f:X→ℝ):ℝ:=(∫ x in S,f x*tfScreen f x)/2

theorem tf_local_hartree_limit {u:ℕ→X→ℝ}{f:X→ℝ}
    (hu:∀ n,TFDensity (u n))(hf:TFDensity f)(hweak:TFWeakTests u f)
    (hpoint:∀ x:X,Tendsto (fun n=>tfScreen (u n) x) atTop (𝓝 (tfScreen f x)))
    {C K:ℝ}(hC:0≤C)(hK:0≤K)(hU:∀ n x,‖tfScreen (u n) x‖≤C)(hF:∀ x,‖tfScreen f x‖≤C)
    (hkin:∀ n,tfKineticNorm (u n)≤K)
    (S:Set X)(hS:MeasurableSet S)(hSfin:(volume:Measure X) S≠⊤):
    Tendsto (fun n:ℕ=>tfLocalHartree S (u n)) atTop (𝓝 (tfLocalHartree S f)):=by
  let G:=S.indicator (tfScreen f)
  let D:=fun n:ℕ=>S.indicator (fun y=>tfScreen (u n) y-tfScreen f y)
  have hG:MemLp G (ENNReal.ofReal (5/2:ℝ)) volume:=
    tf_bounded_finite_test (tf_screen_measurable f hf.meas) S hS hSfin hC hF
  have H:=hweak G hG
  have H':Tendsto (fun n:ℕ=>∫ x,u n x*D n x) atTop (𝓝 0):=
    tf_screen_local_difference_pair_limit hu hf hpoint hC hK hU hF hkin S hS hSfin
  have HA: Tendsto (fun n:ℕ=>(∫ x,u n x*D n x)+(∫ x,u n x*G x)) atTop (𝓝 (∫ x,f x*G x)):=by simpa using H'.add H
  have e0:(∫ x,f x*G x)=∫ x in S,f x*tfScreen f x:=by
    rw [←integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈S <;> simp [G,Set.indicator_of_mem,Set.indicator_of_notMem,hx]
  rw [e0] at HA
  have e1:∀ n,(∫ x,u n x*D n x)+(∫ x,u n x*G x)=∫ x in S,u n x*tfScreen (u n) x:=by
    intro n
    have A:Integrable (fun x=>u n x*G x):=by
      have E:(fun x=>u n x*G x)=S.indicator (fun x=>u n x*tfScreen f x):=by
        funext x;by_cases hx:x∈S <;> simp [G,hx]
      rw [E];exact (tf_cross_integrable (hu n) hf).indicator hS
    have E:(fun x=>u n x*D n x)=S.indicator (fun x=>u n x*tfScreen (u n) x)-S.indicator (fun x=>u n x*tfScreen f x):=by
      funext x
      by_cases hx:x∈S <;> simp [D,hx,mul_sub]
    have B:Integrable (fun x=>u n x*D n x):=by
      rw [E]
      exact ((tf_cross_integrable (hu n) (hu n)).indicator hS).sub ((tf_cross_integrable (hu n) hf).indicator hS)
    rw [←integral_add B A,←integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈S <;> simp [D,G,hx,mul_sub]
  have HB:Tendsto (fun n:ℕ=>∫ x in S,u n x*tfScreen (u n) x) atTop (𝓝 (∫ x in S,f x*tfScreen f x)):=
    HA.congr' (Filter.Eventually.of_forall e1)
  exact HB.div_const 2

theorem tf_local_hartree_le {f:X→ℝ}(hf:TFDensity f)(S:Set X)(hS:MeasurableSet S):
    tfLocalHartree S f≤tfHartreeEnergy f:=by
  unfold tfLocalHartree tfHartreeEnergy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [←integral_indicator hS]
  apply integral_mono ((tf_cross_integrable hf hf).indicator hS) (tf_cross_integrable hf hf)
  intro x;by_cases hx:x∈S
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (hf.nonneg x) (integral_nonneg (fun y=>div_nonneg (hf.nonneg y) dist_nonneg))

theorem tf_local_hartree_exhaust {f:X→ℝ}(hf:TFDensity f):
    Tendsto (fun j:ℕ=>tfLocalHartree (ball (0:X) j) f) atTop (𝓝 (tfHartreeEnergy f)):=by
  have hu: (⋃ j:ℕ,ball (0:X) j)=Set.univ:=by
    ext x
    simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
    obtain ⟨j,hj⟩:=exists_nat_gt (dist x (0:X))
    exact ⟨j,Metric.mem_ball.mpr hj⟩
  have hM:Monotone (fun j:ℕ=>ball (0:X) j):=fun a b hab=>ball_subset_ball (by exact_mod_cast hab)
  have hi:IntegrableOn (fun x=>f x*tfScreen f x) (⋃ j:ℕ,ball (0:X) j):=by
    rw [hu];exact (tf_cross_integrable hf hf).integrableOn
  have H:=tendsto_setIntegral_of_monotone (fun _=>measurableSet_ball) hM hi
  rw [hu,Measure.restrict_univ] at H
  exact H.div_const 2

/-- Nuclear TF attraction is continuous under weak L5/3 testing and
a uniform total mass bound, because each actual screening value converges. -/
theorem tf_nuclear_from_weak_tests {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ)
    {u:ℕ→X→ℝ}{f:X→ℝ}
    (hpoint:∀ x:X,Tendsto (fun n=>tfScreen (u n) x) atTop (𝓝 (tfScreen f x))):
    Tendsto (fun n:ℕ=>tfNuclearEnergy R α Z (u n)) atTop (𝓝 (tfNuclearEnergy R α Z f)):=by
  unfold tfNuclearEnergy
  exact tendsto_finset_sum Finset.univ (fun j _=>tendsto_const_nhds.mul (hpoint (R j)))

/-- Lower semicontinuity of the literal physical TF energy along
weak L5/3 test-convergent admissible sequences with uniformly finite
mass bound and kinetic norm, when energies converge to a finite limit.
No lower-semicontinuity of the Coulomb term is assumed. -/
theorem tf_physical_weak_energy_lower {M:ℕ}(R:Fin M→X)(α:Fin M→ℝ)(Z:ℝ){k N K L:ℝ}
    {u:ℕ→X→ℝ}{f:X→ℝ}
    (hu:∀ n,TFDensity (u n))(hf:TFDensity f)(hk:0≤k)
    (hm:∀ n,(∫ x,u n x)≤N)(hmf:(∫ x,f x)≤N)
    (hkin:∀ n,tfKineticNorm (u n)≤K)(hweak:TFWeakTests u f)
    (hE:Tendsto (fun n:ℕ=>tfPhysicalEnergy R α Z k (u n)) atTop (𝓝 L)):
    tfPhysicalEnergy R α Z k f≤L:=by
  have hp:=tf_screen_from_weak_tests hu hf hm hmf hweak
  have K0:0≤K:=(Real.rpow_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg ((hu 0).nonneg x) _)) _).trans (hkin 0)
  have N0:0≤N:=(integral_nonneg hf.nonneg).trans hmf
  let C:=(max K (tfKineticNorm f))*tfNearConst+N
  have hNear:0≤tfNearConst:=Real.rpow_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le) _
  have hC:0≤C:=add_nonneg (mul_nonneg (K0.trans (le_max_left _ _)) hNear) N0
  have hBound:∀ (g:X→ℝ),TFDensity g→(∫ x,g x)≤N→tfKineticNorm g≤max K (tfKineticNorm f)→∀ x,‖tfScreen g x‖≤C:=by
    intro g hg hgM hgK x
    have H:0≤tfScreen g x ∧ tfScreen g x≤tfKineticNorm g*tfNearConst+(∫ y,g y):=by
      simpa using (tf_screen_near_far g hg.nonneg hg.meas hg.int hg.lp (R:=1) (by norm_num) x).2
    rw [Real.norm_of_nonneg H.1]
    exact H.2.trans (add_le_add (mul_le_mul_of_nonneg_right hgK hNear) hgM)
  have hU:∀ n x,‖tfScreen (u n) x‖≤C:=fun n=>hBound _ (hu n) (hm n) ((hkin n).trans (le_max_left _ _))
  have hF:=hBound f hf hmf (le_max_right _ _)
  obtain ⟨a,ha,hta⟩:=tf_kinetic_weak_support hu hf hweak
  have htN:=tf_nuclear_from_weak_tests R α Z hp
  have hBall:∀ j:ℕ,k*(∫ x,f x^((5:ℝ)/3))+tfLocalHartree (ball (0:X) j) f-tfNuclearEnergy R α Z f≤L:=by
    intro j
    have hH:=tf_local_hartree_limit hu hf hweak hp hC K0 hU hF hkin (ball (0:X) j) measurableSet_ball measure_ball_lt_top.ne
    have hL:=((tendsto_const_nhds (x:=k)).mul hta).add hH |>.sub htN
    apply le_of_tendsto_of_tendsto hL hE
    filter_upwards with n
    unfold tfPhysicalEnergy
    exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left (ha n) hk) (tf_local_hartree_le (hu n) _ measurableSet_ball)) _
  have hEx:=tf_local_hartree_exhaust hf
  have ht:=((tendsto_const_nhds (x:=k*(∫ x,f x^((5:ℝ)/3)))).add hEx).sub_const (tfNuclearEnergy R α Z f)
  exact le_of_tendsto ht (Filter.Eventually.of_forall hBall)

end
end ScottKinetic
#print axioms ScottKinetic.tf_local_hartree_limit
#print axioms ScottKinetic.tf_local_hartree_le
#print axioms ScottKinetic.tf_local_hartree_exhaust
#print axioms ScottKinetic.tf_nuclear_from_weak_tests
#print axioms ScottKinetic.tf_physical_weak_energy_lower
