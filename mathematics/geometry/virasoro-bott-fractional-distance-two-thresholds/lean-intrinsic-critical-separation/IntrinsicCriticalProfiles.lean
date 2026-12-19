import IntrinsicCriticalFourier

open MeasureTheory AddCircle Filter Set Function Topology
open scoped Topology

noncomputable section
namespace VirasoroCritical

local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
local notation "τ" => (2*Real.pi)
abbrev PeriodicCircle := AddCircle τ

theorem same_on_periodic_fiber {B : Type*} {f : ℝ→B}
    (h : Function.Periodic f τ) {x y : ℝ} (he : (x : PeriodicCircle)=y) : f x=f y := by
  have he₀ : ((x-y:ℝ) : PeriodicCircle) = 0 := by
    rw [AddCircle.coe_sub,he,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p := τ) (x := x-y)).mp he₀
  have hh : x=y+n•τ := by rw [hn]; ring
  rw [hh]
  exact h.zsmul n y

def periodicCircleProfile {B : Type*} (f : ℝ→B) : PeriodicCircle→B :=
  AddCircle.liftIco τ 0 f

theorem periodicCircleProfile_coe {B : Type*} {f : ℝ→B}
    (h : Function.Periodic f τ) (x : ℝ) : periodicCircleProfile f x=f x := by
  obtain ⟨y,hy,he⟩ := AddCircle.eq_coe_Ico (x : PeriodicCircle)
  unfold periodicCircleProfile
  rw [←he,AddCircle.liftIco_zero_coe_apply hy]
  exact same_on_periodic_fiber h he

theorem jointly_continuous_periodicCircleProfile {S B : Type*} [TopologicalSpace S] [TopologicalSpace B]
    {f : S×ℝ→B} (hc : Continuous f) (hp : ∀ t, Periodic (fun x => f (t,x)) τ) :
    Continuous (fun z : S×PeriodicCircle => periodicCircleProfile (fun x => f (z.1,x)) z.2) := by
  let π : S×ℝ→S×PeriodicCircle := fun q => (q.1,(q.2 : PeriodicCircle))
  have ho : IsOpenMap π :=
    IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples τ))
  have hh : IsQuotientMap π := ho.isQuotientMap (continuous_fst.prodMk
    ((AddCircle.continuous_mk' τ).comp continuous_snd))
    (fun z => by obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective z.2; exact ⟨(z.1,x),Prod.ext rfl hx⟩)
  apply hh.continuous_iff.mpr
  convert hc using 1
  funext q
  exact periodicCircleProfile_coe (hp q.1) q.2

theorem periodic_profile_continuousMap {S : Type*} [TopologicalSpace S]
    {f : S×ℝ→ℂ} (hc : Continuous f) (hp : ∀ t, Function.Periodic (fun x => f (t,x)) τ) :
    ∃ g : S→PeriodicProfile, Continuous g ∧ ∀ t (x : ℝ), g t x=f (t,x) := by
  let G : C(S×PeriodicCircle,ℂ) := ⟨_,jointly_continuous_periodicCircleProfile hc hp⟩
  exact ⟨G.curry, G.curry.continuous, fun t x => periodicCircleProfile_coe (hp t) x⟩

#print axioms periodic_profile_continuousMap
end VirasoroCritical
