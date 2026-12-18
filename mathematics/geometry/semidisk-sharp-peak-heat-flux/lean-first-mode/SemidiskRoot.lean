import SemidiskBessel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology ContDiff

def radialMomentum (r : ℝ) := r*j1p r

theorem radialMomentum_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt radialMomentum ((1/r-r)*j1 r) r := by
  convert (hasDerivAt_id r).mul (j1p_hasDeriv r) using 1
  simp only [id_eq]
  have O := j1_ode r
  field_simp [hr.ne']
  linear_combination -O

theorem j1_small_positive : ∃ ε > 0, ∀ r ∈ Ioc 0 ε, 0 < j1 r := by
  have hc : Continuous j1p := continuous_iff_continuousAt.mpr fun t => (j1p_hasDeriv t).continuousAt
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), 1/4 < j1p t :=
    (isOpen_Ioi.preimage hc).mem_nhds (show j1p 0 ∈ Ioi (1/4:ℝ) from by rw [j1p_zero]; norm_num)
  obtain ⟨δ,hδ,hE⟩ := Metric.eventually_nhds_iff_ball.mp hh
  refine ⟨δ/2,by positivity,?_⟩
  have M : MonotoneOn (fun t => j1 t - (1/4:ℝ)*t) (Icc 0 (δ/2)) := by
    have CD (t : ℝ) : HasDerivAt (fun r => j1 r - (1/4:ℝ)*r) (j1p t-1/4) t := by
      simpa only [id_eq,mul_one] using (j1_hasDeriv t).sub ((hasDerivAt_id t).const_mul (1/4:ℝ))
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((j1_smooth.continuous.sub (continuous_const.mul continuous_id)).continuousOn)
      (fun t _ => (CD t).differentiableAt.differentiableWithinAt)
    intro t ht
    change 0 ≤ deriv (fun r => j1 r - (1/4:ℝ)*r) t
    rw [(CD t).deriv]
    have H : t ∈ Icc 0 (δ/2) := interior_subset ht
    have B : t ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg H.1]
      linarith [H.2]
    linarith [hE t B]
  intro r hr
  have H := M (show (0:ℝ) ∈ Icc 0 (δ/2) from ⟨le_rfl,by positivity⟩)
    ⟨hr.1.le,hr.2⟩ hr.1.le
  change j1 0 - (1/4:ℝ)*0 ≤ j1 r - (1/4:ℝ)*r at H
  rw [j1_zero,mul_zero,sub_zero] at H
  linarith [hr.1]

theorem not_all_j1_positive : ¬ ∀ r > 0, 0 < j1 r := by
  intro H
  have vCont : Continuous radialMomentum := continuous_id.mul (continuous_iff_continuousAt.mpr fun t => (j1p_hasDeriv t).continuousAt)
  have vAnti : AntitoneOn radialMomentum (Ici (2:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) vCont.continuousOn
    · intro x hx
      have hx' : 2 ≤ x := interior_subset hx
      exact (radialMomentum_deriv (by linarith)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 2 ≤ x := interior_subset hx
      have x0 : 0 < x := by linarith
      rw [(radialMomentum_deriv x0).deriv]
      have L : 1/x ≤ x := by
        rw [div_le_iff₀ x0]
        nlinarith only [hx',sq_nonneg (x-2)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr L) (H x x0).le
  have vnonneg (a : ℝ) (ha : 2 ≤ a) : 0 ≤ radialMomentum a := by
    by_contra HH
    have hneg : radialMomentum a < 0 := lt_of_not_ge HH
    let c := radialMomentum a
    have hc : c < 0 := hneg
    let f (t : ℝ) := j1 t - c*Real.log t
    have fD (t : ℝ) (ht : 0<t) : HasDerivAt f (j1p t-c*t⁻¹) t :=
      (j1_hasDeriv t).sub ((Real.hasDerivAt_log ht.ne').const_mul c)
    have fAnti : AntitoneOn f (Ici a) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact j1_smooth.continuous.continuousOn.sub (continuousOn_const.mul
          (Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; have K : a ≤ t := ht; linarith)))
      · intro t ht
        have z : a ≤ t := interior_subset ht
        exact (fD t (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have z : a ≤ t := interior_subset ht
        have t0 : 0 < t := by linarith
        rw [(fD t t0).deriv]
        have V := vAnti (show a ∈ Ici (2:ℝ) from ha) (show t ∈ Ici (2:ℝ) from ha.trans z) z
        change t*j1p t ≤ c at V
        rw [sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ t0]
        linarith
    let b := max a (Real.exp ((f a + 1)/(-c)))
    have ab : a ≤ b := le_max_left _ _
    have b0 : 0 < b := by linarith
    have B := fAnti (show a ∈ Ici a from show a ≤ a from le_rfl) (show b ∈ Ici a from ab) ab
    have E : (f a+1)/(-c) ≤ Real.log b := by
      rw [← Real.log_exp ((f a+1)/(-c))]
      exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos _) b0 (le_max_right _ _)
    have E' := (div_le_iff₀ (neg_pos.mpr hc)).mp E
    have J : 0 < j1 b := H b b0
    change j1 b - c*Real.log b ≤ f a at B
    linarith
  have jMono : MonotoneOn j1 (Ici (2:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) j1_smooth.continuous.continuousOn
      (fun t _ => (j1_hasDeriv t).differentiableAt.differentiableWithinAt)
    intro t ht
    have t2 : 2 ≤ t := interior_subset ht
    rw [(j1_hasDeriv t).deriv]
    have V := vnonneg t t2
    change 0 ≤ t*j1p t at V
    exact nonneg_of_mul_nonneg_right V (by linarith)
  let c := j1 2
  have c0 : 0 < c := H _ (by norm_num)
  let f (t : ℝ) := radialMomentum t + c*t
  have E (t : ℝ) (t2 : 2 ≤ t) : HasDerivAt f ((1/t-t)*j1 t + c) t := by
    simpa only [f,id_eq,mul_one] using
      (radialMomentum_deriv (r:=t) (by linarith)).add ((hasDerivAt_id t).const_mul c)
  have FA : AntitoneOn f (Ici (2:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      ((vCont.add (continuous_const.mul continuous_id)).continuousOn)
    · intro t ht; exact (E t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have t2 : 2 ≤ t := interior_subset ht
      change deriv f t ≤ 0
      rw [(E t t2).deriv]
      have L : 1/t ≤ t-1 := by
        rw [div_le_iff₀ (show 0<t by linarith)]
        nlinarith only [t2,sq_nonneg (t-2)]
      have K : c ≤ j1 t := jMono (show (2:ℝ) ∈ Ici 2 from show (2:ℝ) ≤ 2 from le_rfl)
        (show t ∈ Ici 2 from t2) t2
      have B := mul_le_mul_of_nonneg_right (show 1/t-t ≤ -1 by linarith) (c0.le.trans K)
      linarith
  let b := 2 + (radialMomentum 2 + 1)/c
  have b2 : 2 ≤ b := le_add_of_nonneg_right (div_nonneg (by linarith [vnonneg 2 le_rfl]) c0.le)
  have P := FA (show (2:ℝ) ∈ Ici 2 from show (2:ℝ) ≤ 2 from le_rfl) (show b ∈ Ici 2 from b2) b2
  have V := vnonneg b b2
  change radialMomentum b + c*b ≤ radialMomentum 2 + c*2 at P
  have J : c*b = c*2 + (radialMomentum 2 + 1) := by dsimp [b]; field_simp
  linarith

#print axioms not_all_j1_positive

theorem exists_first_positive_j1_zero :
    ∃ j > 0, j1 j = 0 ∧ ∀ r ∈ Ioo 0 j, 0 < j1 r := by
  obtain ⟨δ,hδ,hSmall⟩ := j1_small_positive
  have jδ : 0 < j1 δ := hSmall δ ⟨hδ,le_rfl⟩
  obtain ⟨b,hb,hfb⟩ : ∃ b > 0, j1 b ≤ 0 := by
    exact Classical.byContradiction (fun h => not_all_j1_positive (by
      intro x hx
      exact lt_of_not_ge (fun hn => h ⟨x,hx,hn⟩)))
  have δb : δ ≤ b := by
    by_contra H
    exact (not_le_of_gt (hSmall b ⟨hb,le_of_lt (lt_of_not_ge H)⟩)) hfb
  let S := Ici δ ∩ j1 ⁻¹' {0}
  have Sn : S.Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' δb j1_smooth.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (j1 b) (j1 δ) from ⟨hfb,jδ.le⟩)
    exact ⟨x,hx.1,he⟩
  have Sl : BddBelow S := ⟨δ,fun _ hx => hx.1⟩
  have Sc : IsClosed S := isClosed_Ici.inter (isClosed_singleton.preimage j1_smooth.continuous)
  let j := sInf S
  have hj : j ∈ S := Sc.csInf_mem Sn Sl
  exact ⟨j,hδ.trans_le hj.1,hj.2,fun r hr => by
    by_cases Q : r ≤ δ
    · exact hSmall _ ⟨hr.1,Q⟩
    · by_contra H
      have dr : δ ≤ r := le_of_lt (lt_of_not_ge Q)
      obtain ⟨x,hx,he⟩ := intermediate_value_Icc' dr j1_smooth.continuous.continuousOn
        (show (0:ℝ) ∈ Icc (j1 r) (j1 δ) from ⟨le_of_not_gt H,jδ.le⟩)
      exact (not_le_of_gt hr.2) ((csInf_le Sl (show x ∈ S from ⟨hx.1,he⟩)).trans hx.2)⟩

def normPrimitive (r : ℝ) := (r^2*(j1p r)^2+(r^2-1)*(j1 r)^2)/2

theorem normPrimitive_deriv (r : ℝ) : HasDerivAt normPrimitive (r*(j1 r)^2) r := by
  convert ((((hasDerivAt_id r).pow 2).mul ((j1p_hasDeriv r).pow 2)).add
    ((((hasDerivAt_id r).pow 2).sub_const 1).mul ((j1_hasDeriv r).pow 2))).div_const 2 using 1
  simp only [id_eq, Nat.cast_ofNat, Pi.pow_apply]
  linear_combination -(j1p r) * j1_ode r

theorem j1_norm_at_zero {j : ℝ} (hj : j1 j = 0) :
    (∫ r in (0:ℝ)..j, r*(j1 r)^2) = j^2*(j0 j)^2/2 := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => normPrimitive_deriv r)
    ((continuous_id.mul (j1_smooth.continuous.pow 2)).intervalIntegrable (μ := volume) 0 j)
  rw [H]
  by_cases h : j = 0
  · subst j
    simp
  have R := j1j0_relation j
  rw [hj,add_zero] at R
  have E : j1p j = j0 j := mul_left_cancel₀ h R
  simp [normPrimitive,j1_zero,hj,E]

#print axioms exists_first_positive_j1_zero
#print axioms j1_norm_at_zero
