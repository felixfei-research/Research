import RobinScaledSurplusReadout
import RobinUniformGraphDerivatives
noncomputable section
open Set Filter
open scoped Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem localized_graph_slope_eq (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (i:Fin 2) (s:ℝ)
    (hD:DifferentiableAt ℝ (![localizedFloor K β hβ,localizedRoof K β hβ] i) s) :
    localizedGraphSlope K β hβ i s=deriv (![localizedFloor K β hβ,localizedRoof K β hβ] i) s := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let x:=localizedAxial K β hβ s
  let f:=![K.floor,K.roof] i
  let F:=![localizedFloor K β hβ,localizedRoof K β hβ] i
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have hEq (t:ℝ):f t=e*F ((t-c)/r):=by
    have H:localizedAxial K β hβ ((t-c)/r)=t:=by change c+r*((t-c)/r)=t;field_simp [hr.ne'];ring
    fin_cases i
    · change K.floor t=e*(K.floor (localizedAxial K β hβ ((t-c)/r))/e)
      rw [H,mul_div_cancel₀ _ he.ne']
    · change K.roof t=e*(K.roof (localizedAxial K β hβ ((t-c)/r))/e)
      rw [H,mul_div_cancel₀ _ he.ne']
  have hAff:HasDerivAt (fun t:ℝ=>(t-c)/r) (1/r) x:=by simpa using ((hasDerivAt_id x).sub_const c).div_const r
  have hS:(x-c)/r=s:=by change (c+r*s-c)/r=s;field_simp [hr.ne'];ring
  have H:HasDerivAt F (deriv F s) ((x-c)/r):=by rw [hS];exact hD.hasDerivAt
  have hD':HasDerivAt f (e*(deriv F s*(1/r))) x:=by
    convert (H.comp x hAff).const_mul e using 1
    · funext t;exact hEq t
  change r/e*deriv f x=deriv F s
  rw [hD'.deriv]
  field_simp [hr.ne',he.ne']
theorem localized_surplus_slope_limit (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (i:Fin 2) (x a:ℝ)
    (hD:∀ᶠ n in atTop,DifferentiableAt ℝ (localizedFloor (K n) (β n) (hβ n)) x ∧
      DifferentiableAt ℝ (localizedRoof (K n) (β n) (hβ n)) x)
    (hF:Tendsto (fun n=>deriv (localizedFloor (K n) (β n) (hβ n)) x) atTop (𝓝 a))
    (hR:Tendsto (fun n=>deriv (localizedRoof (K n) (β n) (hβ n)) x) atTop (𝓝 a)):
    Tendsto (fun n=>localizedGraphSlope (K n) (β n) (hβ n) i x) atTop (𝓝 a):=by
  fin_cases i
  · apply hF.congr'
    filter_upwards [hD] with n hn
    exact (localized_graph_slope_eq (K n) (hβ n) 0 x hn.1).symm
  · apply hR.congr'
    filter_upwards [hD] with n hn
    exact (localized_graph_slope_eq (K n) (hβ n) 1 x hn.2).symm
#print axioms localized_graph_slope_eq
#print axioms localized_surplus_slope_limit
end RobinFull
