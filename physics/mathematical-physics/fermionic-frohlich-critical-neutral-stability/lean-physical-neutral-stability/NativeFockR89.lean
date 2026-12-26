import NativeFockR88

/-! Across actual nearest-radius seams and even particle coincidences
the affine short pairing is a single compactly supported Lipschitz
function. This is the global regularity needed for physical IBP. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def physicalRadius (c0 α:ℝ) (i:ι) (X:ι→PhysSpace):ℝ :=
  localRadius c0 α (nearestSeparation X i)

theorem physical_radius_bounded (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(i:ι)(X:ι→PhysSpace):
    0 ≤ physicalRadius c0 α i X ∧ physicalRadius c0 α i X ≤ globalRadius c0 α := by
  obtain ⟨k,hk,h⟩:=actual_nearest_exists X i
  unfold physicalRadius localRadius
  rw [h]
  exact ⟨le_min (globalRadius_pos hc0 hα).le (by positivity),min_le_left _ _⟩

theorem actual_nearest_global_lipschitz (i:ι)(X Y:ι→PhysSpace):
    |nearestSeparation X i-nearestSeparation Y i|≤2*‖X-Y‖ := by
  obtain ⟨k,hk,hA⟩:=actual_nearest_exists X i
  obtain ⟨m,hm,hB⟩:=actual_nearest_exists Y i
  have h (j:ι) : |dist (X i) (X j)-dist (Y i) (Y j)|≤2*‖X-Y‖ := by
    have hh:dist (dist (X i) (X j)) (dist (Y i) (Y j))≤2*dist X Y :=
      (dist_dist_dist_le _ _ _ _).trans (by linarith [dist_le_pi_dist X Y i,dist_le_pi_dist X Y j])
    simpa [Real.dist_eq,dist_eq_norm] using hh
  apply abs_le.mpr
  constructor
  · have hh:=actual_nearest_le_pair Y i k hk
    linarith only [hA,hh,(abs_le.mp (h k)).1]
  · have hh:=actual_nearest_le_pair X i m hm
    linarith only [hB,hh,(abs_le.mp (h m)).2]

theorem physical_radius_lipschitz (c0 α:ℝ)(i:ι)(X Y:ι→PhysSpace):
    |physicalRadius c0 α i X-physicalRadius c0 α i Y|≤‖X-Y‖/2 := by
  have h:=actual_nearest_global_lipschitz i X Y
  unfold physicalRadius localRadius
  have ht:=abs_min_sub_min_le_max (globalRadius c0 α) (nearestSeparation X i/4)
    (globalRadius c0 α) (nearestSeparation Y i/4)
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (nearestSeparation X i/4-nearestSeparation Y i/4))] at ht
  refine ht.trans ?_
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
  linarith only [h]

def actualShortMoment (φ:(ι→PhysSpace)×PhysSpace→ℝ) (c0 α:ℝ)(i:ι)(l:Fin 3)(X:ι→PhysSpace):ℝ :=
  (physicalRadius c0 α i X)^2 *
    ∫ z,fixedRadialH l z*φ (X,X i+physicalRadius c0 α i X•z)

theorem actual_short_moment_compact (φ:(ι→PhysSpace)×PhysSpace→ℝ) (hc:HasCompactSupport φ)
    (c0 α:ℝ)(i:ι)(l:Fin 3) : HasCompactSupport (actualShortMoment φ c0 α i l) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro X hX
  by_contra hh
  have hzero(z:PhysSpace) : φ (X,X i+physicalRadius c0 α i X•z)=0 := by
    by_contra hn
    exact hh ⟨_,subset_tsupport _ hn,rfl⟩
  apply hX
  simp [actualShortMoment,hzero]

theorem actual_short_moment_lipschitz (φ:(ι→PhysSpace)×PhysSpace→ℝ) (hφ:ContDiff ℝ 1 φ)
    (hc:HasCompactSupport φ)(c0 α:ℝ)(hc0:0<c0)(hα:0<α)(i:ι)(l:Fin 3) :
    ∃ L:ℝ≥0, LipschitzWith L (actualShortMoment φ c0 α i l) := by
  obtain ⟨C,hC,hφb,hDb⟩:=compact_test_bounds_generic φ hφ hc
  let R:=physicalRadius c0 α i
  let M:=globalRadius c0 α
  let J:=fun X:ι→PhysSpace=>∫ z,fixedRadialH l z*φ (X,X i+R X•z)
  let H:=∫ z,‖fixedRadialH l z‖
  have hH0:0≤H:=integral_nonneg (fun _=>norm_nonneg _)
  have hM0:0≤M:=(globalRadius_pos hc0 hα).le
  have hR(X:ι→PhysSpace):0≤R X ∧ R X≤M:=physical_radius_bounded c0 α hc0 hα i X
  have hLip(X Y:ι→PhysSpace):|R X-R Y|≤‖X-Y‖/2:=physical_radius_lipschitz c0 α i X Y
  have hφLip(x y:(ι→PhysSpace)×PhysSpace):‖φ x-φ y‖≤C*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _=>(hφ.differentiable le_rfl x))
      (fun x _=>hDb x) convex_univ (mem_univ y) (mem_univ x)
  have hF (X:ι→PhysSpace):Integrable (fun z=>fixedRadialH l z*φ (X,X i+R X•z)) volume := by
    apply ((actual_fixed_H_integrable l).norm.const_mul C).mono'
      ((actual_fixed_H_integrable l).aestronglyMeasurable.mul
        (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    rw [Pi.mul_apply,Function.comp_apply,norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg _)
  have hJ(X:ι→PhysSpace):‖J X‖≤C*H:=by
    change ‖∫ z,fixedRadialH l z*φ (X,X i+R X•z)‖≤_
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le ((actual_fixed_H_integrable l).norm.const_mul C)
    apply Eventually.of_forall;intro z
    rw [norm_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφb _) (norm_nonneg _)
  have hJdiff(X Y:ι→PhysSpace):‖J X-J Y‖≤(2*C*H)*‖X-Y‖:=by
    change ‖(∫ z,fixedRadialH l z*φ (X,X i+R X•z))-(∫ z,fixedRadialH l z*φ (Y,Y i+R Y•z))‖≤_
    rw [←integral_sub (hF X) (hF Y)]
    rw [show 2*C*H*‖X-Y‖=(2*C*‖X-Y‖)*H by ring,←integral_const_mul]
    apply norm_integral_le_of_norm_le ((actual_fixed_H_integrable l).norm.const_mul _)
    apply Eventually.of_forall; intro z
    by_cases hz:1≤‖z‖
    · rw [show fixedRadialH l z=0 from unit_radial_H_exterior_zero _ actual_unit_cutoff_properties.2.2.1 l z hz]
      simp
    have hzi:‖z‖≤1:=(lt_of_not_ge hz).le
    have hdist : ‖(X,X i+R X•z)-(Y,Y i+R Y•z)‖≤2*‖X-Y‖ := by
      rw [Prod.norm_def,max_le_iff]
      constructor
      · change ‖X-Y‖≤_
        linarith [norm_nonneg (X-Y)]
      · change ‖X i+R X•z-(Y i+R Y•z)‖≤_
        rw [show X i+R X•z-(Y i+R Y•z)=X i-Y i+(R X-R Y)•z by rw [sub_smul];abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,Real.norm_eq_abs]
        have hcoord : ‖X i-Y i‖≤‖X-Y‖ := by simpa [dist_eq_norm] using dist_le_pi_dist X Y i
        have hrad:=mul_le_mul (hLip X Y) hzi (norm_nonneg _) (by positivity : 0≤‖X-Y‖/2)
        simp only [mul_one] at hrad
        linarith [norm_nonneg (X-Y)]
    rw [←mul_sub,norm_mul,mul_comm (2*C*‖X-Y‖)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (hφLip _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_left hdist hC])
  have hRsq(X Y:ι→PhysSpace):‖(R X)^2-(R Y)^2‖≤M*‖X-Y‖:=by
    rw [show (R X)^2-(R Y)^2=(R X-R Y)*(R X+R Y) by ring,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (hR X).1 (hR Y).1)]
    calc
      |R X-R Y| * (R X+R Y) ≤ (‖X-Y‖/2)*(2*M) := mul_le_mul (hLip X Y) (by linarith [(hR X).2,(hR Y).2]) (add_nonneg (hR X).1 (hR Y).1) (by positivity)
      _ = M*‖X-Y‖ := by ring
  let K:ℝ:=M^2*(2*C*H)+M*(C*H)
  have hK:0≤K:=by positivity
  refine ⟨⟨K,hK⟩,LipschitzWith.of_dist_le_mul ?_⟩
  intro X Y
  rw [Real.dist_eq,←Real.norm_eq_abs,dist_eq_norm]
  change ‖(R X)^2*J X-(R Y)^2*J Y‖≤K*‖X-Y‖
  rw [show (R X)^2*J X-(R Y)^2*J Y=(R X)^2*(J X-J Y)+((R X)^2-(R Y)^2)*J Y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (R X))]
  have hA:=mul_le_mul (pow_le_pow_left₀ (hR X).1 (hR X).2 2) (hJdiff X Y) (norm_nonneg _) (sq_nonneg M)
  have hB:=mul_le_mul (hRsq X Y) (hJ Y) (norm_nonneg _) (by positivity : 0≤M*‖X-Y‖)
  dsimp only [K]
  nlinarith only [hA,hB]

end NeutralFrohlichFock
