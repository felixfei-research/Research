import CriticalRange.ActualFBMAnchorTransport
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace CriticalRange
namespace HLYDyadicPath
noncomputable section

/-- Every scalar increment of the actual process is centred Gaussian
with variance exactly distance^(2H), including repeated points. -/
theorem original_fbm_coordinate_increment_gaussian
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d))
    (hx : Measurable x) {H : ℝ} (hH : 0 < H)
    (law : IsLiteralIsotropicFBMFiniteLaw P x H)
    (s t : EuclideanSpace ℝ (Fin N)) (c : Fin d) :
    P.map (fun ω => x (ω,s) c - x (ω,t) c) =
      gaussianReal 0 (Real.toNNReal ((dist s t)^(2*H))) := by
  let a : Bool → EuclideanSpace ℝ (Fin N) := fun b => if b then s else t
  let y : Ω → Bool → ℝ := fun ω i => x (ω,a i) c
  let μ := literalFBMScalarFiniteLaw P x a c
  haveI : IsGaussian μ := law.gaussian a c
  let projBool (b : Bool) : (Bool → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) b
  let T : (Bool → ℝ) →L[ℝ] ℝ := projBool true - projBool false
  have hy : Measurable y := by
    exact measurable_pi_lambda _ (fun b =>
      (PiLp.continuous_apply (2:ENNReal) (fun _ : Fin d => ℝ) c).measurable.comp
        (hx.comp (measurable_id.prodMk measurable_const)))
  have hm₁ : MemLp (fun f : Bool → ℝ => f true) 2 μ :=
    IsGaussian.memLp_dual μ (projBool true) 2 (by norm_num)
  have hm₀ : MemLp (fun f : Bool → ℝ => f false) 2 μ :=
    IsGaussian.memLp_dual μ (projBool false) 2 (by norm_num)
  have hMean : (∫ v, T v ∂μ) = 0 := by
    change (∫ v : Bool → ℝ, v true-v false ∂μ) = 0
    rw [integral_sub (hm₁.integrable (by norm_num)) (hm₀.integrable (by norm_num)),
      law.centered a c true,law.centered a c false,sub_zero]
  have hV : Var[T;μ] = (dist s t)^(2*H) := by
    change Var[(fun v : Bool → ℝ => v true-v false);μ] = _
    rw [variance_fun_sub hm₁ hm₀, ← covariance_self hm₁.aemeasurable,
      ← covariance_self hm₀.aemeasurable,
      law.covariance a c true true,law.covariance a c true false,
      law.covariance a c false false]
    simp only [a,if_true,Bool.false_eq_true,if_false,dist_eq_norm,isotropicFBMCovariance,
      sub_self,norm_zero,Real.zero_rpow (show 2*H ≠ 0 by positivity)]
    ring
  have hG := IsGaussian.map_eq_gaussianReal (μ:=μ) T
  rw [hMean,hV] at hG
  have hMeasure : μ = P.map y := rfl
  rw [hMeasure,Measure.map_map T.continuous.measurable hy] at hG
  exact hG

/-- Evaluate Chernoff at ±1/s, not at the reciprocal variance.
The bound is uniform under a variance upper bound C s² and works at
exactly zero variance. With threshold s L it yields pure exp(−L)
up to the fixed factor 2 exp(C/2). -/
theorem normal_scaled_absolute_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (v : NNReal)
    (hMap : P.map Z = gaussianReal 0 v) {C s L : ℝ}
    (hs : 0 < s) (hV : (v:ℝ) ≤ C*s^2) :
    P.real {ω | s*L ≤ |Z ω|} ≤ 2*Real.exp (-L+C/2) := by
  let h := s⁻¹
  have hh : 0 < h := inv_pos.mpr hs
  have hExp (a : ℝ) : Integrable (fun ω => Real.exp (a*Z ω)) P := by
    have hG : Integrable (fun z : ℝ => Real.exp (a*z)) (P.map Z) := by
      rw [hMap]
      exact integrable_exp_mul_gaussianReal a
    exact hG.comp_measurable hZ
  have hRight : P.real {ω | s*L ≤ Z ω} ≤ Real.exp (-L+C/2) := by
    have ht := measure_ge_le_exp_cgf (X:=Z) (s*L) hh.le (hExp h)
    rw [cgf_gaussianReal hMap] at ht
    apply ht.trans
    apply Real.exp_le_exp.mpr
    have hVar := mul_le_mul_of_nonneg_right hV (show 0 ≤ h^2/2 by positivity)
    have hN : (C*s^2)*(h^2/2) = C/2 := by
      dsimp only [h]
      field_simp [hs.ne'] <;> ring
    have hL : -h*(s*L) = -L := by
      dsimp only [h]
      field_simp [hs.ne'] <;> ring
    rw [hL,zero_mul,zero_add]
    linarith only [hVar,hN]
  have hLeft : P.real {ω | Z ω ≤ -(s*L)} ≤ Real.exp (-L+C/2) := by
    have ht := measure_le_le_exp_cgf (X:=Z) (-(s*L)) (neg_nonpos.mpr hh.le) (hExp (-h))
    rw [cgf_gaussianReal hMap] at ht
    apply ht.trans
    apply Real.exp_le_exp.mpr
    have hVar := mul_le_mul_of_nonneg_right hV (show 0 ≤ h^2/2 by positivity)
    have hN : (C*s^2)*(h^2/2) = C/2 := by
      dsimp only [h]
      field_simp [hs.ne'] <;> ring
    have hL : -(-h)*(-(s*L)) = -L := by
      dsimp only [h]
      field_simp [hs.ne'] <;> ring
    rw [hL,zero_mul,zero_add,neg_sq]
    linarith only [hVar,hN]
  have hSub : {ω | s*L ≤ |Z ω|} ⊆ {ω | s*L ≤ Z ω} ∪ {ω | Z ω ≤ -(s*L)} := by
    intro ω hω
    have hh : s*L ≤ |Z ω| := hω
    rcases le_or_gt (0:ℝ) (Z ω) with hm | hm
    · exact Or.inl (by simpa only [abs_of_nonneg hm] using hh)
    · have hNeg : Z ω ≤ -(s*L) := by
        rw [abs_of_neg hm] at hh
        simpa only [neg_neg] using (neg_le_neg hh)
      exact Or.inr hNeg
  exact (measureReal_mono hSub).trans
    ((measureReal_union_le _ _).trans ((add_le_add hRight hLeft).trans_eq (two_mul _).symm))

end
end HLYDyadicPath
end CriticalRange



open Filter Set MeasureTheory
open scoped ProbabilityTheory Topology ENNReal

namespace CriticalRange
namespace HLYDyadicPath
noncomputable section

abbrev unitDyadicVertexIndex (N j : ℕ) := Fin N → Fin (2^j+1)

def unitDyadicVertex {N j : ℕ} (v : unitDyadicVertexIndex N j) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun l => ((v l).val:ℝ)/(2:ℝ)^j)

def unitDyadicGaussianScale (H : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-H*Real.log 2*(j:ℝ))

private theorem gaussianScale_power_relation (H D : ℝ) (hD : 0 < D) (j : ℕ) :
    (D*Real.exp (-Real.log 2*(j:ℝ)))^(2*H) =
      D^(2*H)*unitDyadicGaussianScale H j^2 := by
  rw [Real.mul_rpow hD.le (Real.exp_nonneg _)]
  unfold unitDyadicGaussianScale
  rw [← Real.exp_mul, ← Real.exp_nat_mul]
  congr 1
  congr 1
  push_cast <;> ring

/-- Simultaneous dyadic-grid close-pair increments of the true original
continuous-process law. The count uses all pairs, not independent pairs.
A deliberately linear j+1 factor replaces the sharper sqrt(j+1);
the finer volume reserve absorbs it in the final gauge budget. -/
theorem original_fbm_ae_dyadic_close_pair_coordinates
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    {H D : ℝ} (hH : 0 < H) (hD : 0 < D) (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      ∀ (u v : unitDyadicVertexIndex N j) (c : Fin d),
        dist (unitDyadicVertex u) (unitDyadicVertex v) ≤ D*Real.exp (-Real.log 2*(j:ℝ)) →
        |x (ω,unitDyadicVertex u) c - x (ω,unitDyadicVertex v) c| ≤
          K*unitDyadicGaussianScale H j*((j:ℝ)+1) := by
  classical
  let γ := 2*(N:ℝ)*Real.log 2
  let K := γ+2
  let C := D^(2*H)
  have hγ : 0 ≤ γ := by
    have hlog := (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    dsimp only [γ]
    positivity
  have hK : 0 < K := by dsimp only [K]; linarith only [hγ]
  have hC : 0 ≤ C := Real.rpow_nonneg hD.le _
  let A := 2*(d:ℝ)*Real.exp (C/2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let I (j : ℕ) := (unitDyadicVertexIndex N j × unitDyadicVertexIndex N j) × Fin d
  let close (j : ℕ) (i : I j) :=
    dist (unitDyadicVertex i.1.1) (unitDyadicVertex i.1.2) ≤
      D*Real.exp (-Real.log 2*(j:ℝ))
  let Z (j : ℕ) (i : I j) (ω : Ω) :=
    x (ω,unitDyadicVertex i.1.1) i.2 - x (ω,unitDyadicVertex i.1.2) i.2
  let Bad (j : ℕ) (i : I j) : Set Ω :=
    {ω | close j i ∧ unitDyadicGaussianScale H j*(K*((j:ℝ)+1)) ≤ |Z j i ω|}
  let U (j : ℕ) : Set Ω := ⋃ i : I j, Bad j i
  have hP (j : ℕ) (i : I j) : P.real (Bad j i) ≤
      2*Real.exp (C/2-K*((j:ℝ)+1)) := by
    by_cases h : close j i
    · let w := dist (unitDyadicVertex i.1.1) (unitDyadicVertex i.1.2)
      let v := Real.toNNReal (w^(2*H))
      have hZn : Measurable (Z j i) := by
        have hp := (PiLp.continuous_apply (2:ENNReal) (fun _ : Fin d => ℝ) i.2).measurable
        exact (hp.comp (hx.comp (measurable_id.prodMk measurable_const))).sub
          (hp.comp (hx.comp (measurable_id.prodMk measurable_const)))
      have hMap : P.map (Z j i) = gaussianReal 0 v :=
        original_fbm_coordinate_increment_gaussian P x hx hH law _ _ _
      have hV : (v:ℝ) ≤ C*unitDyadicGaussianScale H j^2 := by
        have hw : 0 ≤ w := dist_nonneg
        change w ≤ _ at h
        have hW := Real.rpow_le_rpow hw h (show 0 ≤ 2*H by positivity)
        dsimp only [v,C]
        rw [Real.coe_toNNReal _ (Real.rpow_nonneg hw _),← gaussianScale_power_relation H D hD j]
        exact hW
      have ht := normal_scaled_absolute_tail P (Z j i) hZn v hMap
        (Real.exp_pos _) (L:=K*((j:ℝ)+1)) hV
      have he : Bad j i =
          {ω | unitDyadicGaussianScale H j*(K*((j:ℝ)+1)) ≤ |Z j i ω|} := by
        ext ω
        simp [Bad,h]
      rw [he]
      simpa only [add_comm] using ht
    · have he : Bad j i = ∅ := by ext ω; simp [Bad,h]
      rw [he,measureReal_empty]
      positivity
  have hCard (j : ℕ) : (Fintype.card (I j):ℝ) ≤ (d:ℝ)*Real.exp (γ*((j:ℝ)+1)) := by
    have hEq : (Fintype.card (I j):ℝ) =
        (((2:ℝ)^j+1)^N)^2*d := by
      simp only [I,unitDyadicVertexIndex,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_fin,
        Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_two]
    have hBase : (2:ℝ)^j+1 ≤ (2:ℝ)^(j+1) := by
      rw [pow_succ]
      have h := one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=j)
      linarith
    have hPow : (((2:ℝ)^j+1)^N)^2 ≤ ((((2:ℝ)^(j+1))^N)^2) :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hBase _) _
    have hGamma : ((((2:ℝ)^(j+1))^N)^2) = Real.exp (γ*((j:ℝ)+1)) := by
      have h2 := Real.exp_log (by norm_num : (0:ℝ)<2)
      rw [← h2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      dsimp only [γ]
      push_cast <;> ring
    rw [hEq,← hGamma, mul_comm (d:ℝ)]
    exact mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg _)
  have hU (j : ℕ) : P.real (U j) ≤ A*Real.exp (-(2:ℝ)*((j:ℝ)+1)) := by
    let a := 2*Real.exp (C/2-K*((j:ℝ)+1))
    calc
      _ ≤ ∑ i : I j, P.real (Bad j i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : I j, a := Finset.sum_le_sum (fun i _ => hP j i)
      _ = (Fintype.card (I j):ℝ)*a := by simp
      _ ≤ ((d:ℝ)*Real.exp (γ*((j:ℝ)+1)))*a :=
        mul_le_mul_of_nonneg_right (hCard j) (by dsimp only [a]; positivity)
      _ = _ := by
        dsimp only [a,A]
        have hExpo : Real.exp (γ*((j:ℝ)+1))*Real.exp (C/2-K*((j:ℝ)+1)) =
            Real.exp (C/2)*Real.exp (-(2:ℝ)*((j:ℝ)+1)) := by
          rw [← Real.exp_add,← Real.exp_add]
          congr 1
          dsimp only [K]
          ring
        calc
          _ = (2*(d:ℝ))*(Real.exp (γ*((j:ℝ)+1))*Real.exp (C/2-K*((j:ℝ)+1))) := by ring
          _ = _ := by rw [hExpo]; ring
  let w (j : ℕ) := A*Real.exp (-(2:ℝ)*((j:ℝ)+1))
  have hW : Summable w := (Real.summable_exp_nat_mul_of_ge
    (c:=(-2:ℝ)) (f:=fun j => (j:ℝ)+1) (by norm_num) (fun j => by linarith)).mul_left A
  have hAll (j : ℕ) : P (U j) ≤ ENNReal.ofReal (w j) := by
    have hh := ENNReal.ofReal_le_ofReal (hU j)
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P _)] at hh
    exact hh
  have hTail : (∑' j, P (U j)) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hA (Real.exp_nonneg _)) hW]
    exact ENNReal.tsum_le_tsum hAll
  refine ⟨K,hK,?_⟩
  filter_upwards [ae_eventually_notMem hTail] with ω hω
  filter_upwards [hω] with j hnot
  intro u v c huv
  let i : I j := ((u,v),c)
  have hImp : ¬unitDyadicGaussianScale H j*(K*((j:ℝ)+1)) ≤ |Z j i ω| := by
    intro h
    exact hnot (Set.mem_iUnion.2 ⟨i,⟨huv,h⟩⟩)
  have hp := (lt_of_not_ge hImp).le
  change |x (ω,unitDyadicVertex u) c - x (ω,unitDyadicVertex v) c| ≤ _ at hp
  simpa only [mul_assoc,mul_left_comm] using hp

end
end HLYDyadicPath
end CriticalRange



open Set Filter Metric
open scoped Topology BigOperators ENNReal

namespace CriticalRange
namespace HLYDyadicPath
noncomputable section

def unitClosedCoordinateCube (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {t | ∀ c : Fin N, 0 ≤ t c ∧ t c ≤ 1}

def unitDyadicMesh (j : ℕ) : ℝ := 1/(2:ℝ)^j

abbrev unitDyadicCellIndex (N j : ℕ) := Fin N → Fin (2^j)

def unitDyadicClosedCell {N j : ℕ} (i : unitDyadicCellIndex N j) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {t | ∀ c : Fin N, ((i c).val:ℝ)/(2:ℝ)^j ≤ t c ∧
    t c ≤ (((i c).val:ℝ)+1)/(2:ℝ)^j}

private theorem unitDyadicMesh_pos (j : ℕ) : 0 < unitDyadicMesh j := by
  unfold unitDyadicMesh
  positivity

private theorem unitDyadicMesh_eq_exp (j : ℕ) :
    unitDyadicMesh j = Real.exp (-Real.log 2*(j:ℝ)) := by
  have h : Real.exp ((j:ℝ)*Real.log 2) = (2:ℝ)^j := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [show -Real.log 2*(j:ℝ) = -((j:ℝ)*Real.log 2) by ring,Real.exp_neg,h]
  simp only [unitDyadicMesh, one_div]

private theorem unitDyadicMesh_succ (j : ℕ) :
    unitDyadicMesh j = 2*unitDyadicMesh (j+1) := by
  unfold unitDyadicMesh
  rw [pow_succ]
  field_simp [show (2:ℝ)^j ≠ 0 by positivity] <;> ring

private theorem unitDyadicMesh_tendsto : Tendsto unitDyadicMesh atTop (𝓝 0) := by
  have h : unitDyadicMesh = (fun j => (1/2:ℝ)^j) := by
    funext j
    rw [unitDyadicMesh, div_pow, one_pow]
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem unitDyadicClosedCell_subset_cube {N j : ℕ} (i : unitDyadicCellIndex N j) :
    unitDyadicClosedCell i ⊆ unitClosedCoordinateCube N := by
  intro t ht c
  have hc : ((i c).val:ℝ)+1 ≤ (2:ℝ)^j := by
    exact_mod_cast (Nat.succ_le_of_lt (i c).isLt)
  exact ⟨(show 0 ≤ ((i c).val:ℝ)/(2:ℝ)^j by positivity).trans (ht c).1,
    (ht c).2.trans ((div_le_one (by positivity)).2 hc)⟩

/-- The Euclidean estimate deliberately uses N+1 rather than √N. -/
theorem dist_le_dimension_times_coord_bound {N : ℕ}
    (s t : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ c : Fin N, |s c-t c| ≤ r) :
    dist s t ≤ ((N:ℝ)+1)*r := by
  rw [← sq_le_sq₀ dist_nonneg (show 0 ≤ ((N:ℝ)+1)*r by positivity),
    EuclideanSpace.dist_sq_eq]
  calc
    _ ≤ ∑ _ : Fin N, r^2 := by
      apply Finset.sum_le_sum
      intro c _
      rw [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (h c) 2
    _ = (N:ℝ)*r^2 := by simp
    _ ≤ (((N:ℝ)+1)*r)^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [sq_nonneg (N:ℝ),(show (0:ℝ) ≤ N by positivity)]

def floorUnitDyadicVertexIndex {N : ℕ}
    (t : EuclideanSpace ℝ (Fin N)) (ht : t ∈ unitClosedCoordinateCube N) (j : ℕ) :
    unitDyadicVertexIndex N j := fun c =>
  ⟨⌊t c*(2:ℝ)^j⌋₊, Nat.lt_succ_of_le (by
    apply Nat.floor_le_of_le
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ht c).2
      (show 0 ≤ (2:ℝ)^j by positivity))⟩

private theorem floorVertex_bounds {N : ℕ}
    (t : EuclideanSpace ℝ (Fin N)) (ht : t ∈ unitClosedCoordinateCube N) (j : ℕ)
    (c : Fin N) :
    0 ≤ t c-unitDyadicVertex (floorUnitDyadicVertexIndex t ht j) c ∧
      t c-unitDyadicVertex (floorUnitDyadicVertexIndex t ht j) c ≤ unitDyadicMesh j := by
  have hM : 0 < (2:ℝ)^j := by positivity
  have hf := Nat.floor_le (mul_nonneg (ht c).1 hM.le)
  have hlt := (Nat.lt_floor_add_one (t c*(2:ℝ)^j)).le
  change 0 ≤ t c-(⌊t c*(2:ℝ)^j⌋₊:ℝ)/(2:ℝ)^j ∧
      t c-(⌊t c*(2:ℝ)^j⌋₊:ℝ)/(2:ℝ)^j ≤ 1/(2:ℝ)^j
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hM).2 hf)
  · apply (sub_le_iff_le_add).2
    rw [← add_div]
    exact (le_div_iff₀ hM).2 (by linarith only [hlt])

private theorem floorVertex_limit {N : ℕ}
    (t : EuclideanSpace ℝ (Fin N)) (ht : t ∈ unitClosedCoordinateCube N) :
    Tendsto (fun j => unitDyadicVertex (floorUnitDyadicVertexIndex t ht j)) atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hT : Tendsto (fun j => ((N:ℝ)+1)*unitDyadicMesh j) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=((N:ℝ)+1))).mul unitDyadicMesh_tendsto
  filter_upwards [hT.eventually (Iio_mem_nhds hε)] with j hj
  apply lt_of_le_of_lt _ hj
  apply dist_le_dimension_times_coord_bound _ _ (unitDyadicMesh_pos j).le
  intro c
  have h := floorVertex_bounds t ht j c
  rw [abs_sub_comm,abs_of_nonneg h.1]
  exact h.2

private def embedDyadicVertexIndex {N j : ℕ} (u : unitDyadicVertexIndex N j) :
    unitDyadicVertexIndex N (j+1) := fun c =>
  ⟨2*(u c).val, Nat.lt_succ_of_le (by
    rw [pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ (u c).isLt))⟩

private theorem embedDyadicVertex_same {N j : ℕ} (u : unitDyadicVertexIndex N j) :
    unitDyadicVertex (embedDyadicVertexIndex u) = unitDyadicVertex u := by
  apply PiLp.ext
  intro c
  change ((2*(u c).val:ℕ):ℝ)/(2:ℝ)^(j+1) = ((u c).val:ℝ)/(2:ℝ)^j
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  field_simp [show (2:ℝ)^j ≠ 0 by positivity] <;> ring

private theorem floorVertex_step_near {N : ℕ}
    (t : EuclideanSpace ℝ (Fin N)) (ht : t ∈ unitClosedCoordinateCube N) (j : ℕ) :
    dist (unitDyadicVertex (floorUnitDyadicVertexIndex t ht j))
      (unitDyadicVertex (floorUnitDyadicVertexIndex t ht (j+1))) ≤
        3*((N:ℝ)+1)*unitDyadicMesh (j+1) := by
  rw [show 3*((N:ℝ)+1)*unitDyadicMesh (j+1) =
     ((N:ℝ)+1)*(3*unitDyadicMesh (j+1)) by ring]
  apply dist_le_dimension_times_coord_bound _ _ (by
    have h := unitDyadicMesh_pos (j+1)
    positivity)
  intro c
  have h₀ := floorVertex_bounds t ht j c
  have h₁ := floorVertex_bounds t ht (j+1) c
  rw [unitDyadicMesh_succ] at h₀
  apply abs_le.2
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,(unitDyadicMesh_pos (j+1)).le]

private theorem floorVertex_same_cell_near {N j : ℕ}
    (i : unitDyadicCellIndex N j) {s t : EuclideanSpace ℝ (Fin N)}
    (hs : s ∈ unitDyadicClosedCell i) (ht : t ∈ unitDyadicClosedCell i) :
    dist (unitDyadicVertex (floorUnitDyadicVertexIndex s (unitDyadicClosedCell_subset_cube i hs) j))
      (unitDyadicVertex (floorUnitDyadicVertexIndex t (unitDyadicClosedCell_subset_cube i ht) j)) ≤
      3*((N:ℝ)+1)*unitDyadicMesh j := by
  rw [show 3*((N:ℝ)+1)*unitDyadicMesh j = ((N:ℝ)+1)*(3*unitDyadicMesh j) by ring]
  apply dist_le_dimension_times_coord_bound _ _ (by have h := unitDyadicMesh_pos j; positivity)
  intro c
  have h₀ := floorVertex_bounds s (unitDyadicClosedCell_subset_cube i hs) j c
  have h₁ := floorVertex_bounds t (unitDyadicClosedCell_subset_cube i ht) j c
  have hL : s c-t c ≤ unitDyadicMesh j := by
    have h₁' := (hs c).2
    have h₂' := (ht c).1
    unfold unitDyadicMesh
    rw [add_div] at h₁'
    linarith only [h₁',h₂']
  have hR : t c-s c ≤ unitDyadicMesh j := by
    have h₁' := (ht c).2
    have h₂' := (hs c).1
    unfold unitDyadicMesh
    rw [add_div] at h₁'
    linarith only [h₁',h₂']
  apply abs_le.2
  constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,hL,hR,(unitDyadicMesh_pos j).le]

/-- The exact nonnegative tail envelope for a^j(j+1). -/
def linearGeometricTail (a : ℝ) (j : ℕ) : ℝ :=
  a^j * (((j:ℝ)+1)/(1-a) + a/(1-a)^2)

private theorem linearGeometricTail_nonneg {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (j : ℕ) :
    0 ≤ linearGeometricTail a j := by
  have h : 0 < 1-a := sub_pos.2 ha₁
  unfold linearGeometricTail
  positivity

private theorem linearGeometricTail_sub {a : ℝ} (ha₁ : a < 1) (j : ℕ) :
    linearGeometricTail a j-linearGeometricTail a (j+1) = a^j*((j:ℝ)+1) := by
  unfold linearGeometricTail
  rw [pow_succ,Nat.cast_add,Nat.cast_one]
  field_simp [(sub_pos.2 ha₁).ne'] <;> ring

private theorem linearGeometricTail_le {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (j : ℕ) :
    linearGeometricTail a j ≤ (1/(1-a)+a/(1-a)^2)*a^j*((j:ℝ)+1) := by
  have h : 0 ≤ a/(1-a)^2 := by positivity
  have h₀ : 1 ≤ (j:ℝ)+1 :=
    le_add_of_nonneg_left (show 0 ≤ (j:ℝ) by positivity)
  have hw : a/(1-a)^2 ≤ (a/(1-a)^2)*((j:ℝ)+1) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h₀ h
  calc
    _ ≤ a^j*(((j:ℝ)+1)/(1-a)+(a/(1-a)^2)*((j:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hw _) (pow_nonneg ha _)
    _ = _ := by ring

/-- A convergent chain with geometric linear step control, starting at
any stage after which the controls hold. No independent increments and
no summability premise need be supplied. -/
theorem dist_limit_le_linear_geometric_tail {X : Type*} [PseudoMetricSpace X]
    {a C : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hC : 0 ≤ C)
    (Y : ℕ → X) (z : X) (hY : Tendsto Y atTop (𝓝 z)) (j : ℕ)
    (hStep : ∀ n, j ≤ n → dist (Y n) (Y (n+1)) ≤ C*a^n*((n:ℝ)+1)) :
    dist (Y j) z ≤ C*linearGeometricTail a j := by
  have hFin (m : ℕ) : dist (Y j) (Y (j+m)) ≤
      C*(linearGeometricTail a j-linearGeometricTail a (j+m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.succ_eq_add_one,← Nat.add_assoc]
      calc
        _ ≤ dist (Y j) (Y (j+m))+dist (Y (j+m)) (Y (j+m+1)) := dist_triangle _ _ _
        _ ≤ C*(linearGeometricTail a j-linearGeometricTail a (j+m))+
            C*a^(j+m)*(((j+m:ℕ):ℝ)+1) :=
          add_le_add ih (hStep _ (Nat.le_add_right _ _))
        _ = _ := by
          have hTailStep :
              C*(linearGeometricTail a (j+m)-linearGeometricTail a (j+m+1)) =
                C*a^(j+m)*(((j+m:ℕ):ℝ)+1) := by
            rw [linearGeometricTail_sub ha₁ (j+m)]
            ring
          rw [← hTailStep]
          ring
  have hBound (m : ℕ) : dist (Y j) (Y (j+m)) ≤ C*linearGeometricTail a j :=
    (hFin m).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (linearGeometricTail_nonneg ha ha₁ _)) hC)
  have hShift : Tendsto (fun m : ℕ => j+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left _ _) tendsto_id
  have hD : Tendsto (fun m => dist (Y j) (Y (j+m))) atTop (𝓝 (dist (Y j) z)) :=
    tendsto_const_nhds.dist (hY.comp hShift)
  exact le_of_tendsto hD (Eventually.of_forall hBound)

end
end HLYDyadicPath
end CriticalRange



open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace CriticalRange
namespace HLYDyadicPath
noncomputable section

/-- Critical dyadic-cell modulus for the actual continuous sample path.
The order H in the exponential factor is not weakened. The linear
factor is intentionally simpler than the optimal square-root logarithm;
it is paid for by the fine-window volume reserve. -/
theorem original_fbm_ae_uniform_closed_dyadic_cell_modulus
    {N d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    (hcx : ∀ᵐ ω ∂P, Continuous (fun t => x (ω,t)))
    {H : ℝ} (hH : 0 < H) (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      ∀ (i : unitDyadicCellIndex N j) (s t : EuclideanSpace ℝ (Fin N)),
        s ∈ unitDyadicClosedCell i → t ∈ unitDyadicClosedCell i →
        dist (x (ω,s)) (x (ω,t)) ≤ C*unitDyadicGaussianScale H j*((j:ℝ)+1) := by
  let D := 3*((N:ℝ)+1)
  have hD : 0 < D := by dsimp only [D]; positivity
  obtain ⟨K,hK,hTwo⟩ := original_fbm_ae_dyadic_close_pair_coordinates P x hx hH hD law
  let a := Real.exp (-H*Real.log 2)
  have ha : 0 < a := Real.exp_pos _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha₁ : a < 1 := by
    apply Real.exp_lt_one_iff.2
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hH) hlog2
  have hScale (j : ℕ) : unitDyadicGaussianScale H j = a^j := by
    dsimp only [unitDyadicGaussianScale,a]
    rw [← Real.exp_nat_mul,mul_comm (j:ℝ)]
  let B := ((d:ℝ)+1)*K
  have hB : 0 < B := by dsimp only [B]; positivity
  let T := 1/(1-a)+a/(1-a)^2
  have hT : 0 ≤ T := by
    have h : 0 < 1-a := sub_pos.mpr ha₁
    dsimp only [T]
    positivity
  let C := 1+B+4*B*T
  have hC : 1 ≤ C := by
    dsimp only [C]
    nlinarith only [hB.le,mul_nonneg hB.le hT]
  refine ⟨C,hC,?_⟩
  filter_upwards [hTwo,hcx] with ω hTwoω hct
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 hTwoω
  have hGrid (j : ℕ) (hj : j₀ ≤ j)
      (u v : unitDyadicVertexIndex N j)
      (hnear : dist (unitDyadicVertex u) (unitDyadicVertex v) ≤ D*unitDyadicMesh j) :
      dist (x (ω,unitDyadicVertex u)) (x (ω,unitDyadicVertex v)) ≤ B*a^j*((j:ℝ)+1) := by
    have hp : 0 ≤ K*a^j*((j:ℝ)+1) := by positivity
    have hc (c : Fin d) :
        |x (ω,unitDyadicVertex u) c-x (ω,unitDyadicVertex v) c| ≤ K*a^j*((j:ℝ)+1) := by
      have hh := hj₀ j hj u v c (by simpa only [unitDyadicMesh_eq_exp] using hnear)
      simpa only [hScale] using hh
    have h := dist_le_dimension_times_coord_bound _ _ hp hc
    calc
      _ ≤ ((d:ℝ)+1)*(K*a^j*((j:ℝ)+1)) := h
      _ = B*a^j*((j:ℝ)+1) := by dsimp only [B]; ring
  have hChain (j : ℕ) (hj : j₀ ≤ j) (t : EuclideanSpace ℝ (Fin N))
      (ht : t ∈ unitClosedCoordinateCube N) :
      dist (x (ω,unitDyadicVertex (floorUnitDyadicVertexIndex t ht j))) (x (ω,t)) ≤
        (2*B*T)*a^j*((j:ℝ)+1) := by
    let z (n : ℕ) := unitDyadicVertex (floorUnitDyadicVertexIndex t ht n)
    let Y (n : ℕ) := x (ω,z n)
    have hY : Tendsto Y atTop (𝓝 (x (ω,t))) := hct.continuousAt.tendsto.comp (floorVertex_limit t ht)
    have hStep (n : ℕ) (hn : j ≤ n) :
        dist (Y n) (Y (n+1)) ≤ (2*B)*a^n*((n:ℝ)+1) := by
      have hNear : dist (unitDyadicVertex
          (embedDyadicVertexIndex (floorUnitDyadicVertexIndex t ht n))) (z (n+1)) ≤
          D*unitDyadicMesh (n+1) := by
        rw [embedDyadicVertex_same]
        exact floorVertex_step_near t ht n
      have hNext := hGrid (n+1) (by omega)
        (embedDyadicVertexIndex (floorUnitDyadicVertexIndex t ht n))
        (floorUnitDyadicVertexIndex t ht (n+1)) hNear
      rw [embedDyadicVertex_same] at hNext
      change dist (Y n) (Y (n+1)) ≤ _ at hNext
      refine hNext.trans ?_
      have hPow : a^(n+1) ≤ a^n := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg ha.le _) ha₁.le
      have hN : ((n+1:ℕ):ℝ)+1 ≤ 2*((n:ℝ)+1) := by
        push_cast
        linarith only [show (0:ℝ) ≤ n by positivity]
      calc
        _ ≤ (B*a^n)*(2*((n:ℝ)+1)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPow hB.le) hN (by positivity) (by positivity)
        _ = _ := by ring
    have hTail := dist_limit_le_linear_geometric_tail ha.le ha₁ (show 0 ≤ 2*B by positivity)
      Y (x (ω,t)) hY j hStep
    calc
      _ ≤ (2*B)*linearGeometricTail a j := hTail
      _ ≤ (2*B)*(T*a^j*((j:ℝ)+1)) := mul_le_mul_of_nonneg_left
        (linearGeometricTail_le ha.le ha₁ j) (by positivity)
      _ = _ := by ring
  filter_upwards [eventually_ge_atTop j₀] with j hj i s t hs ht
  let gs := unitDyadicVertex (floorUnitDyadicVertexIndex s (unitDyadicClosedCell_subset_cube i hs) j)
  let gt := unitDyadicVertex (floorUnitDyadicVertexIndex t (unitDyadicClosedCell_subset_cube i ht) j)
  have hgs := hChain j hj s (unitDyadicClosedCell_subset_cube i hs)
  have hgt := hChain j hj t (unitDyadicClosedCell_subset_cube i ht)
  have hMid : dist (x (ω,gs)) (x (ω,gt)) ≤ B*a^j*((j:ℝ)+1) :=
    hGrid j hj _ _ (floorVertex_same_cell_near i hs ht)
  rw [hScale]
  calc
    _ ≤ dist (x (ω,s)) (x (ω,gs)) +
        (dist (x (ω,gs)) (x (ω,gt))+dist (x (ω,gt)) (x (ω,t))) := by
      exact (dist_triangle _ (x (ω,gs)) _).trans
        (add_le_add_left (dist_triangle _ (x (ω,gt)) _) _)
    _ ≤ (2*B*T)*a^j*((j:ℝ)+1) +
        (B*a^j*((j:ℝ)+1)+(2*B*T)*a^j*((j:ℝ)+1)) := by
      exact add_le_add (by rwa [dist_comm]) (add_le_add hMid hgt)
    _ = (B+4*B*T)*a^j*((j:ℝ)+1) := by ring
    _ ≤ _ := by
      have h : B+4*B*T ≤ C := by dsimp only [C]; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

end
end HLYDyadicPath
end CriticalRange

#print axioms CriticalRange.HLYDyadicPath.original_fbm_coordinate_increment_gaussian
#print axioms CriticalRange.HLYDyadicPath.original_fbm_ae_dyadic_close_pair_coordinates
#print axioms CriticalRange.HLYDyadicPath.original_fbm_ae_uniform_closed_dyadic_cell_modulus
