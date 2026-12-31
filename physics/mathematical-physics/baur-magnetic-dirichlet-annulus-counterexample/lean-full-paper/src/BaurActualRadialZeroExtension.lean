import BaurActualTrialSubspace
import Mathlib.Analysis.Calculus.MeanValue

/-! Literal vanishing at both positive Dirichlet radii, controlled
radial Lipschitz regularity including the logarithmic seam, and globally
Lipschitz radial zero extension. This supplies the boundary and
regularity ingredients for the actual planar Dirichlet form domain. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ENNReal NNReal
namespace BaurAnnulus

theorem actual_branch_radial_lipschitz (B:ℝ) (m:ℕ) (hB:0<B) (v dv:ℝ→ℝ)
    (l u:ℝ) (hl:0<l) (hlu:l≤u)
    (hv:∀ x∈Icc l u,HasDerivAt v (dv x) x)
    (hvc:ContinuousOn v (Icc l u)) (hdc:ContinuousOn dv (Icc l u)):
    ∃ K:ℝ≥0,LipschitzOnWith K (actualRadialTrial B m v) (Icc (actualRadius B l) (actualRadius B u)):=by
  have hru:=actual_radius_monotone B hB hlu
  have hi:=actual_X_radial_image B l u hB hl hlu
  rw [uIcc_of_le hru] at hi
  have hmap:MapsTo (actualX B) (Icc (actualRadius B l) (actualRadius B u)) (Icc l u):=
    fun r hr=>hi ⟨r,hr,rfl⟩
  have hX:Continuous (actualX B):=by unfold actualX; fun_prop
  have hG:Continuous (actualG B m):=by unfold actualG; fun_prop
  have hS:ContinuousOn (actualSlope B m) (Icc (actualRadius B l) (actualRadius B u)):=by
    unfold actualSlope
    exact (continuousOn_const.div continuousOn_id (fun r hr=>
      ((actual_radius_positive B l hB hl).trans_le hr.1).ne')).sub
      (continuousOn_const.mul continuousOn_id |>.div_const 2)
  have hD:ContinuousOn (actualRadialTrialDerivative B m v dv)
      (Icc (actualRadius B l) (actualRadius B u)):=by
    unfold actualRadialTrialDerivative
    exact hG.continuousOn.mul ((hS.mul (hvc.comp hX.continuousOn hmap)).add
      ((continuousOn_const.mul continuousOn_id).mul (hdc.comp hX.continuousOn hmap)))
  obtain ⟨K,hK⟩:BddAbove ((fun r=>‖actualRadialTrialDerivative B m v dv r‖)''
      (Icc (actualRadius B l) (actualRadius B u))):=isCompact_Icc.bddAbove_image hD.norm
  let KC:ℝ≥0:=⟨max K 0,le_max_right _ _⟩
  refine ⟨KC,?_⟩
  have hd(r:ℝ)(hr:r∈Icc (actualRadius B l) (actualRadius B u)):
      HasDerivAt (actualRadialTrial B m v) (actualRadialTrialDerivative B m v dv r) r:=
    actual_radial_trial_derivative B m v dv r
      ((actual_radius_positive B l hB hl).trans_le hr.1) (hv _ (hmap hr))
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun r hr=>(hd r hr).differentiableAt) _ (convex_Icc _ _)
  intro r hr
  rw [(hd r hr).deriv]
  have hbound:‖actualRadialTrialDerivative B m v dv r‖≤K:=hK ⟨r,hr,rfl⟩
  exact_mod_cast (hbound.trans (le_max_left K 0))

theorem actual_radial_glue_lipschitz (f:ℝ→ℝ) (l s u:ℝ) (hl:l≤s) (hu:s≤u)
    (K₁ K₂:ℝ≥0) (h₁:LipschitzOnWith K₁ f (Icc l s)) (h₂:LipschitzOnWith K₂ f (Icc s u)):
    LipschitzOnWith (max K₁ K₂) f (Icc l u):=by
  let K:=max K₁ K₂
  have h₁':LipschitzOnWith K f (Icc l s):=LipschitzOnWith.of_dist_le_mul fun x hx y hy=>
    (h₁.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left K₁ K₂) dist_nonneg)
  have h₂':LipschitzOnWith K f (Icc s u):=LipschitzOnWith.of_dist_le_mul fun x hx y hy=>
    (h₂.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right K₁ K₂) dist_nonneg)
  have hp:∀ x∈Icc l u,∀ y∈Icc l u,x≤y→dist (f x) (f y) ≤ (K:ℝ)*dist x y:=by
    intro x hx y hy hxy
    by_cases hh:y≤s
    · exact h₁'.dist_le_mul x ⟨hx.1,hxy.trans hh⟩ y ⟨hy.1,hh⟩
    · by_cases hxs:s≤x
      · exact h₂'.dist_le_mul x ⟨hxs,hx.2⟩ y ⟨hxs.trans hxy,hy.2⟩
      · have hxl:x≤s:=(lt_of_not_ge hxs).le
        have hsy:s≤y:=(lt_of_not_ge hh).le
        calc
          _≤dist (f x) (f s)+dist (f s) (f y):=dist_triangle _ _ _
          _≤(K:ℝ)*dist x s+(K:ℝ)*dist s y:=
            add_le_add (h₁'.dist_le_mul x ⟨hx.1,hxl⟩ s ⟨hl,le_rfl⟩)
              (h₂'.dist_le_mul s ⟨le_rfl,hu⟩ y ⟨hsy,hy.2⟩)
          _=_:=by
            rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,
                abs_of_nonpos (sub_nonpos.mpr hxl),abs_of_nonpos (sub_nonpos.mpr hsy),
                abs_of_nonpos (sub_nonpos.mpr hxy)]
            ring
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with h|h
  · exact hp x hx y hy h
  · rw [dist_comm (f x) (f y),dist_comm x y]
    exact hp y hy x hx h

theorem actual_explicit_radial_closed_lipschitz (B:ℝ) (hB:0<B) (m:ℕ):
    ∃ K:ℝ≥0,LipschitzOnWith K (actualExplicitU B m)
      (Icc (actualRadius B a) (actualRadius B b)):=by
  let ra:=actualRadius B a
  let rs:=actualRadius B 1
  let rb:=actualRadius B b
  have h1b:1≤b:=by linarith [b_bounds.1]
  have hal:ra≤rs:=actual_radius_monotone B hB a_lt_one.le
  have hbr:rs≤rb:=actual_radius_monotone B hB h1b
  by_cases hm:m=0
  · subst m
    have hec:ContinuousOn logEta (Icc a 1):=((continuous_id.continuousOn.div_const a).log
      (fun x hx=>(div_pos (a_pos.trans_le hx.1) a_pos).ne')).div_const L
    have hdc:ContinuousOn logD (Icc a 1):=continuousOn_const.div
      (continuousOn_id.mul continuousOn_const) (fun x hx=>(mul_pos (a_pos.trans_le hx.1) L_pos).ne')
    obtain ⟨K₁,h₁⟩:=actual_branch_radial_lipschitz B 0 hB (actualProfile logEta)
      (actualProfileD logEta logD) a 1 a_pos a_lt_one.le
      (fun x hx=>physical_trial_product_derivative _ _ _ (physical_log_cutoff_derivative x (a_pos.trans_le hx.1)))
      (h_continuous.continuousOn.mul hec)
      ((continuousOn_const.mul hec).add (h_continuous.continuousOn.mul hdc))
    obtain ⟨K₂,h₂⟩:=actual_branch_radial_lipschitz B 0 hB (actualProfile (fun _=>1))
      (actualProfileD (fun _=>1) (fun _=>0)) 1 b one_pos h1b
      (fun x _=>physical_trial_product_derivative (fun _=>1) (fun _=>0) x (hasDerivAt_const x (1:ℝ)))
      (h_continuous.continuousOn.mul continuousOn_const)
      ((continuousOn_const.mul continuousOn_const).add (h_continuous.continuousOn.mul continuousOn_const))
    have hi₁:=actual_X_radial_image B a 1 hB a_pos a_lt_one.le
    have hi₂:=actual_X_radial_image B 1 b hB one_pos h1b
    rw [uIcc_of_le hal] at hi₁
    rw [uIcc_of_le hbr] at hi₂
    have hL:EqOn (actualExplicitU B 0) (actualRadialTrial B 0 (actualProfile logEta)) (Icc ra rs):=by
      intro r hr
      have hx:actualX B r∈Icc a 1:=hi₁ ⟨r,hr,rfl⟩
      simp [actualExplicitU,actualExplicitEta,actualRadialTrial,actualProfile,physical_log_eta_eq_left _ hx]
    have hR:EqOn (actualExplicitU B 0) (actualRadialTrial B 0 (actualProfile (fun _=>1))) (Icc rs rb):=by
      intro r hr
      have hx:actualX B r∈Icc 1 b:=hi₂ ⟨r,hr,rfl⟩
      simp [actualExplicitU,actualExplicitEta,actualRadialTrial,actualProfile,physical_log_eta_eq_right _ hx]
    refine ⟨max K₁ K₂,actual_radial_glue_lipschitz _ ra rs rb hal hbr K₁ K₂ ?_ ?_⟩
    · intro x hx y hy
      rw [hL hx,hL hy]
      exact h₁ hx hy
    · intro x hx y hy
      rw [hR hx,hR hy]
      exact h₂ hx hy
  · have hab:a≤b:=a_lt_one.le.trans h1b
    have hdc:ContinuousOn tailD (Icc a b):=continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx=>(pow_pos (a_pos.trans_le hx.1) 2).ne')
    obtain ⟨K,hK⟩:=actual_branch_radial_lipschitz B m hB (actualProfile etaTail)
      (actualProfileD etaTail tailD) a b a_pos hab
      (fun x hx=>physical_trial_product_derivative _ _ _ (physical_tail_derivative x (a_pos.trans_le hx.1)))
      (h_continuous.continuousOn.mul (etaTail_continuousOn a_pos))
      ((continuousOn_const.mul (etaTail_continuousOn a_pos)).add (h_continuous.continuousOn.mul hdc))
    exact ⟨K,by simpa only [actualExplicitU,actualExplicitEta,if_neg hm] using hK⟩

theorem actual_explicit_radial_endpoint_a (B:ℝ) (hB:0<B) (m:ℕ):
    actualExplicitU B m (actualRadius B a)=0:=by
  unfold actualExplicitU actualRadialTrial actualProfile
  rw [actual_X_radius B a hB a_pos.le]
  by_cases hm:m=0
  · rw [actualExplicitEta,if_pos hm,physical_log_eta_eq_left a ⟨le_rfl,a_lt_one.le⟩,physical_log_endpoint_a]
    ring
  · rw [actualExplicitEta,if_neg hm,physical_tail_endpoint]
    ring

theorem actual_explicit_radial_endpoint_b (B:ℝ) (hB:0<B) (m:ℕ):
    actualExplicitU B m (actualRadius B b)=0:=by
  unfold actualExplicitU actualRadialTrial actualProfile
  rw [actual_X_radius B b hB (by linarith [b_bounds.1]),physical_h_endpoint]
  ring

def actualRadialClamp (B r:ℝ):ℝ:=max (actualRadius B a) (min (actualRadius B b) r)
def actualRadialZeroExtension (B:ℝ) (m:ℕ) (r:ℝ):ℝ:=
  actualExplicitU B m (actualRadialClamp B r)

theorem actual_radial_clamp_mem (B:ℝ) (hB:0<B) (r:ℝ):
    actualRadialClamp B r∈Icc (actualRadius B a) (actualRadius B b):=by
  unfold actualRadialClamp
  exact ⟨le_max_left _ _,max_le (actual_radius_monotone B hB (by linarith [a_lt_one,b_bounds.1])) (min_le_left _ _)⟩

theorem actual_radial_clamp_lipschitz (B:ℝ):LipschitzWith 1 (actualRadialClamp B):=by
  change LipschitzWith 1 (fun r:ℝ=>max (actualRadius B a) (min (actualRadius B b) r))
  exact (LipschitzWith.id.const_min (actualRadius B b)).const_max (actualRadius B a)

theorem actual_radial_zero_extension_lipschitz (B:ℝ) (hB:0<B) (m:ℕ):
    ∃ K:ℝ≥0,LipschitzWith K (actualRadialZeroExtension B m):=by
  obtain ⟨K,hK⟩:=actual_explicit_radial_closed_lipschitz B hB m
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  calc
    _≤(K:ℝ)*dist (actualRadialClamp B x) (actualRadialClamp B y):=
      hK.dist_le_mul _ (actual_radial_clamp_mem B hB x) _ (actual_radial_clamp_mem B hB y)
    _≤(K:ℝ)*dist x y:=mul_le_mul_of_nonneg_left
      (by simpa using (actual_radial_clamp_lipschitz B).dist_le_mul x y) K.coe_nonneg

theorem actual_radial_zero_extension_inside (B:ℝ) (m:ℕ) (r:ℝ)
    (hr:r∈Icc (actualRadius B a) (actualRadius B b)):
    actualRadialZeroExtension B m r=actualExplicitU B m r:=by
  simp [actualRadialZeroExtension,actualRadialClamp,min_eq_right hr.2,max_eq_right hr.1]

theorem actual_radial_zero_extension_outside (B:ℝ) (hB:0<B) (m:ℕ) (r:ℝ)
    (hr:r∉Ioo (actualRadius B a) (actualRadius B b)):actualRadialZeroExtension B m r=0:=by
  have hab:actualRadius B a≤actualRadius B b:=
    actual_radius_monotone B hB (by linarith [a_lt_one,b_bounds.1])
  simp only [mem_Ioo,not_and_or,not_lt] at hr
  rcases hr with hl|hu
  · simp only [actualRadialZeroExtension,actualRadialClamp,
      min_eq_right (hl.trans hab),max_eq_left hl]
    exact actual_explicit_radial_endpoint_a B hB m
  · simp only [actualRadialZeroExtension,actualRadialClamp,min_eq_left hu,max_eq_right hab]
    exact actual_explicit_radial_endpoint_b B hB m

#print axioms BaurAnnulus.actual_branch_radial_lipschitz
#print axioms BaurAnnulus.actual_radial_glue_lipschitz
#print axioms BaurAnnulus.actual_explicit_radial_closed_lipschitz
#print axioms BaurAnnulus.actual_explicit_radial_endpoint_a
#print axioms BaurAnnulus.actual_explicit_radial_endpoint_b
#print axioms BaurAnnulus.actual_radial_clamp_mem
#print axioms BaurAnnulus.actual_radial_clamp_lipschitz
#print axioms BaurAnnulus.actual_radial_zero_extension_lipschitz
#print axioms BaurAnnulus.actual_radial_zero_extension_inside
#print axioms BaurAnnulus.actual_radial_zero_extension_outside
end BaurAnnulus
