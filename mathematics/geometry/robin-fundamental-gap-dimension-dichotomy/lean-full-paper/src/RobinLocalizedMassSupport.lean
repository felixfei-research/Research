import RobinLocalizedSublevelMass
import RobinLocalizedIntervalExtraction
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1600000
theorem physical_mass_support_sublevel (K:ℕ→DiameterAlignedBody) (β E:ℕ→ℝ) (hβ:∀ n,0<β n)
    (u:∀ n,H1 (alignedRobinRegion (K n))) (hu:∀ n,WeakRobinEigen (alignedRobinCentered (K n)) (β n) (E n) (u n))
    (hm:∀ n,‖H1Mass (alignedRobinRegion (K n)) (u n)‖=1)
    {C:ℝ} (hC:0≤C) (hE:∀ n,(alignedLocalizationRadius (K n) (β n))^2*(E n-alignedThreshold (K n) (β n))≤C)
    (J:Set ℝ) (hOut:∀ x∉closure J,∀ A:ℝ,∃ δ>0,∀ᶠ n in atTop,Disjoint (ball x δ) (localizedSublevel (K n) (β n) (hβ n) A))
    (V:Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:Tendsto (fun n=>globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n))) atTop (𝓝 V)) :
    ∀ᵐ z ∂(volume:Measure (Point 2)),euclideanX z∉closure J→V z=0 := by
  let μ:Measure (Point 2):=volume
  let S:Set (Point 2):={z|euclideanX z∉closure J}
  let b:Point 2→ℝ:=S.indicator (fun _=>1)
  have hS:MeasurableSet S:=euclideanX_lipschitz.continuous.measurable isClosed_closure.measurableSet.compl
  have hb:AEStronglyMeasurable b μ:=(measurable_const.indicator hS).aestronglyMeasurable
  have hBb:∀ᵐ z ∂μ,|b z|≤1:=ae_of_all _ fun z=>by by_cases hz:z∈S <;> simp [b,hz]
  let W:=robinMulLp μ b hb 1 zero_le_one hBb V
  have hA (A:ℝ) (hA:0<A):‖W‖^2≤C/A:=by
    let T (n:ℕ):Set (Point 2):={z|euclideanX z∉localizedSublevel (K n) (β n) (hβ n) A}
    let a (n:ℕ):Point 2→ℝ:=(S∩T n).indicator (fun _=>1)
    have hT (n:ℕ):MeasurableSet (T n):=euclideanX_lipschitz.continuous.measurable (localized_sublevel_measurable (K n) (hβ n) A).compl
    have ha (n:ℕ):AEStronglyMeasurable (a n) μ:=(measurable_const.indicator (hS.inter (hT n))).aestronglyMeasurable
    have hAb (n:ℕ):∀ᵐ z ∂μ,|a n z|≤1:=ae_of_all _ fun z=>by by_cases hz:z∈S∩T n <;> simp [a,hz]
    have hL:∀ᵐ z ∂μ,Tendsto (fun n=>a n z) atTop (𝓝 (b z)):=ae_of_all _ fun z=>by
      apply tendsto_const_nhds.congr'
      by_cases hz:z∈S
      · obtain ⟨δ,hδ,h⟩:=hOut (euclideanX z) hz A
        filter_upwards [h] with n hn
        have hZ:z∈T n:=fun H=>disjoint_left.mp hn (mem_ball_self hδ) H
        simp [a,b,hz,hZ]
      · exact Eventually.of_forall fun n=>by simp [a,b,hz]
    let U (n:ℕ):=globalH1Mass (localizedRegion (K n) (β n) (hβ n)) (localizedLift (K n) (β n) (hβ n) (u n))
    let P (n:ℕ):=robinMulLp μ (a n) (ha n) 1 zero_le_one (hAb n) (U n)
    have hP:Tendsto P atTop (𝓝 W):=variable_mul_strong μ a b ha hb zero_le_one hAb hBb hL U V hV
    have hN (n:ℕ):‖P n‖^2≤C/A:=by
      have hI:=localized_sublevel_complement_mass (K n) (hβ n) hA (u n) (hu n) (hm n) (hE n)
      rw [EndoConnected.endo_Lp_norm_sq]
      change (∫ z,(P n z)^2 ∂μ)≤_
      have hEq : (∫ z,(P n z)^2 ∂μ)=∫ z,(S∩T n).indicator (fun z=>(U n z)^2) z ∂μ := by
        apply integral_congr_ae
        filter_upwards [robin_mul_ae μ (a n) (ha n) 1 zero_le_one (hAb n) (U n)] with z hz
        change P n z=a n z*U n z at hz
        rw [hz]
        by_cases hZ:z∈S∩T n <;> simp [a,hZ]
      rw [hEq]
      have hInt:Integrable (fun z=>(U n z)^2) μ:=(Lp.memLp (U n)).integrable_sq
      have H:=integral_mono_ae (hInt.indicator (hS.inter (hT n))) (hInt.indicator (hT n))
        (ae_of_all _ fun z=>indicator_le_indicator_of_subset inter_subset_right (fun _=>sq_nonneg _) _)
      rw [integral_indicator (hT n)] at H
      exact H.trans hI
    exact le_of_tendsto (hP.norm.pow 2) (Eventually.of_forall hN)
  have hW:W=0:=by
    apply norm_eq_zero.mp
    by_contra hn
    have hP:0<‖W‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    let A:= (C+1)/‖W‖^2
    have hPos:0<A:=div_pos (by linarith) (by positivity)
    have H:=(le_div_iff₀ hPos).mp (hA A hPos)
    have hEq:‖W‖^2*A=C+1:=by dsimp [A];field_simp [hP.ne']
    rw [hEq] at H
    linarith
  filter_upwards [robin_mul_ae μ b hb 1 zero_le_one hBb V,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ)] with z hz h0 hZ
  change W z=b z*V z at hz
  rw [hW,h0,Pi.zero_apply,show b z=1 by exact indicator_of_mem (show z∈S from hZ) _,one_mul] at hz
  exact hz.symm
#print axioms physical_mass_support_sublevel
end RobinFull
