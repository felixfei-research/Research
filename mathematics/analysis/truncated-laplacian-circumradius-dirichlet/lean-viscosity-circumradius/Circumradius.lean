import ClosedBalanceUpper
import ContactHull
import RadialWitness
import Mathlib.Analysis.Normed.Module.RCLike.Real
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

def admissible (Ω : Set V) : Set ℝ :=
  {μ | ∃ u : V → ℝ, LowerSemicontinuousOn u Ω ∧ (∀ x ∈ Ω, 0 < u x) ∧
    LargestHessianSupersolution Ω μ u}

def principal (Ω : Set V) : ℝ := sSup (admissible Ω)

theorem radius_strict_inside {Ω : Set V} (ho : IsOpen Ω) {c : V} {r : ℝ}
    (hcontain : ∀ x ∈ Ω, ‖x-c‖ ≤ r) : ∀ x ∈ Ω, ‖x-c‖ < r := by
  intro x hx
  have h : Ω ⊆ Metric.closedBall c r := by
    intro y hy
    simpa [Metric.mem_closedBall,dist_eq_norm] using hcontain y hy
  have hx' := interior_mono h (show x ∈ interior Ω by simpa [ho.interior_eq] using hx)
  simpa [interior_closedBall',Metric.mem_ball,dist_eq_norm] using hx'

theorem center_mem_of_closed_contact_hull {K : Set V} (hK : IsClosed K) (hC : Convex ℝ K)
    {c : V} (hz : (0:V) ∈ closure (convexHull ℝ (contactVectors K c))) : c ∈ K := by
  let D := {v : V | c+v ∈ K}
  have hD : IsClosed D := hK.preimage (continuous_const.add continuous_id)
  have hDC : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    change c+(a • x+b • y) ∈ K
    have h := hC hx hy ha hb hab
    change a • (c+x)+b • (c+y) ∈ K at h
    convert h using 1
    simp only [smul_add]
    rw [show a • c + a • x + (b • c+b • y) = (a+b) • c+(a • x+b • y)
      by rw [add_smul]; abel,hab,one_smul]
  have hs : contactVectors K c ⊆ D := by
    rintro v ⟨x,hx,rfl⟩
    change c+(x-c) ∈ K
    simpa only [add_sub_cancel] using hx.1
  have h := closure_minimal (convexHull_min hs hDC) hD hz
  simpa [D] using h

theorem closure_convexHull_normalized {S : Set V} {r : ℝ}
    (hz : (0:V) ∈ closure (convexHull ℝ S)) :
    (0:V) ∈ closure (convexHull ℝ ((fun v : V => r • v) '' S)) := by
  let D := closure (convexHull ℝ ((fun v : V => r • v) '' S))
  let B := {v : V | r • v ∈ D}
  have hB : IsClosed B := isClosed_closure.preimage (continuous_const.smul continuous_id)
  have hBC : Convex ℝ B := by
    intro v hv w hw a b ha hb hab
    change r • (a • v+b • w) ∈ D
    have H := ((convex_convexHull ℝ _).closure : Convex ℝ D) hv hw ha hb hab
    change a • (r • v)+b • (r • w) ∈ D at H
    simpa only [smul_add,smul_smul,mul_comm r _] using H
  have hs : S ⊆ B := by
    intro v hv
    exact subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ hv))
  have h := closure_minimal (convexHull_min hs hBC) hB hz
  change r • (0:V) ∈ D at h
  simpa using h

theorem compact_contraction_inside {Ω : Set V} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    {z : V} (hz : z ∈ Ω) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (fun x : V => (1-α) • z + α • x) '' closure Ω ⊆ Ω := by
  rintro p ⟨x,hx,rfl⟩
  have hz' : z ∈ interior Ω := by simpa [ho.interior_eq] using hz
  apply interior_subset (hc.openSegment_interior_closure_subset_interior hz' hx ?_)
  exact ⟨1-α,α,sub_pos.mpr hα1,hα,by ring,rfl⟩

theorem admissible_le_circumradius {Ω : Set V} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) {μ : ℝ}
    (hμ : μ ∈ admissible Ω) : μ ≤ Real.pi^2/(4*circumradius (closure Ω)^2) := by
  let K := closure Ω
  have hK : IsCompact K := hb.isCompact_closure
  have hC : Convex ℝ K := hc.closure
  have hneK : K.Nonempty := hne.closure
  obtain ⟨c,hR,hmin⟩ := exists_enclosing_center hK hneK
  let r := radiusFrom K c
  obtain ⟨p,hp,hpr,hm⟩ := radiusFrom_attained hK hneK c
  have hs := radius_strict_inside ho (fun x hx => hm x (subset_closure hx))
  obtain ⟨z,hz⟩ := hne
  have hr : 0 < r := (norm_nonneg _).trans_lt (hs z hz)
  have hbalance := zero_mem_closed_contact_hull hK hneK hmin
  have hcK := center_mem_of_closed_contact_hull hK.isClosed hC hbalance
  let S := (fun v : V => r⁻¹ • v) '' contactVectors K c
  have hS0 : (0:V) ∈ closure (convexHull ℝ S) := closure_convexHull_normalized hbalance
  change Real.pi^2/(4*circumradius K^2) ≥ μ
  rw [← hR]
  have hconst : Real.pi^2/(4*radiusFrom K c^2) = (Real.pi/(2*r))^2 := by
    change Real.pi^2/(4*r^2) = (Real.pi/(2*r))^2
    field_simp [hr.ne']
    <;> ring
  rw [hconst]
  by_contra! hh
  let q := Real.pi/(2*r)
  have hq : 0 < q := div_pos Real.pi_pos (by positivity)
  have hμ0 : 0 < μ := (sq_nonneg q).trans_lt hh
  have hqs : q < Real.sqrt μ := (Real.lt_sqrt hq.le).2 hh
  obtain ⟨α,ha,hα1⟩ := exists_between ((div_lt_one (Real.sqrt_pos.2 hμ0)).2 hqs)
  have hα : 0 < α := (div_pos hq (Real.sqrt_pos.2 hμ0)).trans ha
  let C := fun y : V => (1-α) • z + α • y
  let K' := C '' K
  let x := C c
  have hK' : IsCompact K' := hK.image (continuous_const.add (continuous_const.smul continuous_id))
  have hKC' : Convex ℝ K' := by
    intro A hA B hB a b ha' hb' hab
    obtain ⟨v,hv,rfl⟩ := hA
    obtain ⟨w,hw,rfl⟩ := hB
    refine ⟨a • v+b • w,hC hv hw ha' hb' hab,?_⟩
    change (1-α) • z + α • (a • v+b • w) =
      a • ((1-α) • z+α • v)+b • ((1-α) • z+α • w)
    simp only [smul_add,smul_smul]
    rw [mul_comm α a,mul_comm α b]
    have hsum : a*(1-α)+b*(1-α)=1-α := by rw [← add_mul,hab,one_mul]
    rw [show (a*(1-α)) • z + (a*α) • v + ((b*(1-α)) • z + (b*α) • w) =
        (a*(1-α)+b*(1-α)) • z + ((a*α) • v+(b*α) • w) by rw [add_smul]; abel,hsum]
  have hK'Ω : K' ⊆ Ω := compact_contraction_inside ho hc hz hα hα1
  have hx : x ∈ K' := mem_image_of_mem C hcK
  have he : ∀ e ∈ S, ‖e‖=1 := by
    rintro e ⟨v,⟨y,⟨hy,hyR⟩,rfl⟩,rfl⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),hyR]
    exact inv_mul_cancel₀ hr.ne'
  have hseg : ∀ e ∈ S, ∀ t ∈ Icc 0 (α*r), x+t • e ∈ K' := by
    rintro e ⟨v,⟨y,⟨hy,hyR⟩,rfl⟩,rfl⟩ t ht
    let d := t/(α*r)
    have hd : 0 ≤ d := div_nonneg ht.1 (by positivity)
    have hd1 : d ≤ 1 := (div_le_one (by positivity)).2 ht.2
    refine ⟨(1-d) • c+d • y,hC hcK hy (sub_nonneg.mpr hd1) hd (by ring),?_⟩
    change (1-α) • z + α • ((1-d) • c + d • y) =
      (1-α) • z + α • c + t • (r⁻¹ • (y-c))
    simp only [smul_add,smul_smul,smul_sub]
    have h1 : α*d = t*r⁻¹ := by dsimp [d]; field_simp [hα.ne',hr.ne']
    have h2 : α*(1-d) = α-t*r⁻¹ := by rw [mul_sub,mul_one,h1]
    rw [h1,h2]
    simp only [sub_smul]
    abel
  obtain ⟨u,hu,huP,hvis⟩ := hμ
  have H := upper_on_closed_balanced_segments ho hc hK' hKC' hK'Ω
    (show 0<α*r by positivity) hu huP hvis hx he hS0 hseg
  have hQ : Real.pi/(2*(α*r)) = q/α := by dsimp [q]; field_simp [hα.ne',hr.ne']
  rw [hQ] at H
  have H' : q/α < Real.sqrt μ := (div_lt_iff₀ hα).2 (by
    have T := (div_lt_iff₀ (Real.sqrt_pos.2 hμ0)).1 ha
    simpa [mul_comm] using T)
  exact (not_le_of_gt ((Real.lt_sqrt (div_nonneg hq.le hα.le)).1 H')) H

theorem viscosity_principal_equals_circumradius {Ω : Set V} (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) :
    principal Ω = Real.pi^2/(4*circumradius (closure Ω)^2) := by
  let K := closure Ω
  have hK : IsCompact K := hb.isCompact_closure
  have hneK : K.Nonempty := hne.closure
  obtain ⟨c,hR,_⟩ := exists_enclosing_center hK hneK
  obtain ⟨p,_,_,hm⟩ := radiusFrom_attained hK hneK c
  have hs := radius_strict_inside ho (fun x hx => hm x (subset_closure hx))
  obtain ⟨z,hz⟩ := hne
  let r := radiusFrom K c
  have hr : 0 < r := (norm_nonneg _).trans_lt (hs z hz)
  let k := Real.pi/(2*r)
  have hk : 0 < k := div_pos Real.pi_pos (by positivity)
  have hkr : k*r=Real.pi/2 := by dsimp [k]; field_simp
  have ht : k^2 = Real.pi^2/(4*circumradius (closure Ω)^2) := by
    change k^2=Real.pi^2/(4*circumradius K^2)
    rw [← hR]; dsimp [k,r]; field_simp [show radiusFrom K c ≠ 0 from hr.ne']
    <;> ring
  have hpos (x) (hx : x ∈ Ω) : 0 < Real.cos (k*‖x-c‖) := by
    have hhi : k*‖x-c‖ < Real.pi/2 := by rw [← hkr]; exact mul_lt_mul_of_pos_left (hs x hx) hk
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hk.le (norm_nonneg (x-c)),Real.pi_pos],hhi⟩
  have ha : k^2 ∈ admissible Ω := ⟨_, (Real.continuous_cos.comp (continuous_const.mul
    (continuous_norm.comp (continuous_id.sub continuous_const)))).continuousOn.lowerSemicontinuousOn,
    hpos, radial_cos_viscosity c hk.le Ω (fun x hx => by rw [← hkr]; exact mul_le_mul_of_nonneg_left (hs x hx).le hk.le)⟩
  have hbound : ∀ μ ∈ admissible Ω, μ ≤ k^2 := by
    intro μ hμ
    rw [ht]
    exact admissible_le_circumradius ho hc ⟨z,hz⟩ hb hμ
  unfold principal
  rw [← ht]
  exact (csSup_le ⟨_,ha⟩ hbound).antisymm (le_csSup ⟨_,hbound⟩ ha)
end
end TruncatedCircumradius
