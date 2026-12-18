import CriticalRaySlope
import Mathlib.Analysis.Real.Pi.Bounds
namespace TruncatedCircumradius
open Set Filter
open scoped Topology
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem inward_support_sign {Ω : Set V} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω) (hp : ∀ z ∈ Ω, 0 < u z)
    {c x : V} (hx : x ∈ Ω) (hxc : x ≠ c) {r : ℝ} (hr : 0 < r)
    (hnear : ‖x-c‖ ≤ r/4)
    (hbal : (0:V) ∈ closure (convexHull ℝ (contactVectors (closure Ω) c)))
    (hR : radiusFrom (closure Ω) c = r)
    (hv : LargestHessianSupersolution Ω ((Real.pi/(2*r))^2) u)
    {g : StrongDual ℝ V} (hg : ∀ y ∈ Ω, u y ≤ u x+g (y-x)) :
    0 < g (c-x) := by
  let k := Real.pi/(2*r)
  have hk : 0 < k := div_pos Real.pi_pos (by positivity)
  have hkr : k*r=Real.pi/2 := by dsimp [k]; field_simp
  let A := u x*k^2/2
  have hA : 0 < A := by have hp0 := hp x hx; dsimp [A]; positivity
  let H := {v : V | A*(‖x-c‖^2 - 2*@inner ℝ V _ (x-c) v) ≤ g (v+(c-x))}
  have hH : IsClosed H := isClosed_le (by
    show Continuous (fun v : V => A*(‖x-c‖^2 - 2*@inner ℝ V _ (x-c) v))
    have hd := (axis (x-c)).continuous
    exact continuous_const.mul (continuous_const.sub (continuous_const.mul hd))) (by
    show Continuous (fun v : V => g (v+(c-x))); fun_prop)
  have hHC : Convex ℝ H := by
    intro a ha b hb p q hp' hq' hpq
    change A*(‖x-c‖^2-2*axis (x-c) (p • a+q • b)) ≤ g (p • a+q • b+(c-x))
    have ha' : A*(‖x-c‖^2-2*axis (x-c) a) ≤ g (a+(c-x)) := ha
    have hb' : A*(‖x-c‖^2-2*axis (x-c) b) ≤ g (b+(c-x)) := hb
    simp only [map_add,map_smul,smul_eq_mul] at ha' hb' ⊢
    have hs := add_le_add (mul_le_mul_of_nonneg_left ha' hp') (mul_le_mul_of_nonneg_left hb' hq')
    have hL : p*(A*(‖x-c‖^2-2*axis (x-c) a))+q*(A*(‖x-c‖^2-2*axis (x-c) b)) =
      A*(‖x-c‖^2-2*(p*axis (x-c) a+q*axis (x-c) b)) := by
      rw [show q = 1-p by linarith]; ring
    have hG : p*(g a+g (c-x))+q*(g b+g (c-x)) = p*g a+q*g b+g (c-x) := by
      rw [show q = 1-p by linarith]; ring
    rwa [hL,hG] at hs
  have hsub : contactVectors (closure Ω) c ⊆ H := by
    rintro v ⟨y,⟨hy,hyR⟩,rfl⟩
    have hyr : ‖y-c‖ = r := (show ‖y-c‖ = radiusFrom (closure Ω) c from hyR).trans hR
    let d := ‖y-x‖
    have hdu : d ≤ 5*r/4 := by
      have h := norm_add_le (y-c) (c-x)
      rw [show y-c+(c-x)=y-x by abel, hyr,norm_sub_rev c x] at h
      linarith
    have hdl : 3*r/4 ≤ d := by
      have h := norm_add_le (y-x) (x-c)
      rw [show y-x+(x-c)=y-c by abel,hyr] at h
      linarith
    have hd0 : 0 < d := by linarith
    let e := d⁻¹ • (y-x)
    have he : ‖e‖=1 := by
      change ‖d⁻¹ • (y-x)‖ = 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd0)]
      exact inv_mul_cancel₀ hd0.ne'
    have hpath : ∀ t ∈ Ico 0 d, x+t • e ∈ Ω := by
      intro t ht
      by_cases h : t=0
      · simpa [h] using hx
      have h1 : 0 < t/d := div_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) hd0
      have h2 : t/d < 1 := (div_lt_one hd0).2 ht.2
      have H : x+t • e = (1-t/d) • x+(t/d) • y := by
        dsimp [e]
        rw [smul_smul,← div_eq_mul_inv,smul_sub,sub_smul,one_smul]
        abel
      rw [H]
      apply interior_subset (hc.openSegment_interior_closure_subset_interior
        (by simpa [ho.interior_eq] using hx) hy ?_)
      exact ⟨_,_,sub_pos.mpr h2,h1,by ring,rfl⟩
    have hkdlo : 3*(Real.pi/2)/4 ≤ k*d := by
      have H := mul_le_mul_of_nonneg_left hdl hk.le
      nlinarith
    have hkdhi : k*d < Real.pi := by
      have H := mul_le_mul_of_nonneg_left hdu hk.le
      nlinarith [Real.pi_pos]
    have hbnd := ray_support_slope ho hk hd0 hkdhi hu hp hv he hpath hg
    have hcot := contact_cotangent_lower
      (a := 3*(Real.pi/2)/4) (t := k*d) (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_lt_four,Real.pi_pos]) hkdlo hkdhi
    have haxis0 : g (y-x) = d * g e := by
      change g (y-x) = d * g (d⁻¹ • (y-x))
      rw [map_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hd0.ne',one_mul]
    have hd2 : d^2-r^2 = ‖x-c‖^2-2*@inner ℝ V _ (x-c) (y-c) := by
      change ‖y-x‖^2-r^2 = _
      rw [show y-x=(y-c)-(x-c) by abel,norm_sub_sq_real,hyr, real_inner_comm (x-c) (y-c)]
      ring
    have hlow : A*(d^2-r^2) ≤ g (y-x) := by
      have H1 := mul_le_mul_of_nonneg_left hbnd hd0.le
      have H2 := mul_le_mul_of_nonneg_left hcot (hp x hx).le
      rw [haxis0]
      have H3 : u x * ((k*d)^2-(Real.pi/2)^2)/2 = A*(d^2-r^2) := by
        rw [← hkr]; dsimp [A]; ring
      nlinarith only [H1,H2,H3]
    change A*(‖x-c‖^2 - 2*@inner ℝ V _ (x-c) (y-c)) ≤ g ((y-c)+(c-x))
    rw [show (y-c)+(c-x)=y-x by abel,← hd2]
    exact hlow
  have hmem := closure_minimal (convexHull_min hsub hHC) hH hbal
  change A*(‖x-c‖^2-2*axis (x-c) 0) ≤ g (0+(c-x)) at hmem
  rw [map_zero,mul_zero,sub_zero,zero_add] at hmem
  exact (mul_pos hA (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxc)) 2)).trans_le hmem

theorem boundary_center_no_zero_trace {Ω : Set V} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) {c : V}
    (hmin : ∀ d, radiusFrom (closure Ω) c ≤ radiusFrom (closure Ω) d)
    (hcbd : c ∈ frontier Ω) {u : V → ℝ} (hu : LowerSemicontinuousOn u Ω)
    (hp : ∀ z ∈ Ω, 0 < u z)
    (hv : SpectralSupersolution Ω (Real.pi^2/(4*circumradius (closure Ω)^2)) u)
    (hcont : ContinuousWithinAt u (closure Ω) c) :
    u c ≠ 0 := by
  intro hz0
  let K := closure Ω
  have hK : IsCompact K := hb.isCompact_closure
  have hneK : K.Nonempty := hne.closure
  obtain ⟨z,hz⟩ := hne
  let r := radiusFrom K c
  obtain ⟨_,_,_,hrbound⟩ := radiusFrom_attained hK hneK c
  have hzrad := radius_strict_inside ho (fun y hy => hrbound y (subset_closure hy)) z hz
  have hr : 0 < r := (norm_nonneg _).trans_lt hzrad
  have hs : IsLeast (Set.range (radiusFrom K)) (radiusFrom K c) := by
    refine ⟨mem_range_self _,?_⟩
    rintro y ⟨d,rfl⟩
    exact hmin d
  have hR : circumradius K = r := hs.csInf_eq
  let k := Real.pi/(2*r)
  have hk : 0 < k := div_pos Real.pi_pos (by positivity)
  have hkeq : Real.pi^2/(4*circumradius K^2) = k^2 := by
    rw [hR]; dsimp [k]; field_simp [hr.ne'] <;> norm_num
  have hV : LargestHessianSupersolution Ω (k^2) u := by
    apply spectral_supersolution_iff.1
    rwa [← hkeq]
  have hcK : c ∈ K := hcbd.1
  have hcΩ : c ∉ Ω := by simpa [ho.interior_eq] using hcbd.2
  have hzc : z ≠ c := fun h => hcΩ (h ▸ hz)
  let P : ℝ → V := fun t => c+t • (z-c)
  have hPin (t) (h0 : 0<t) (h1 : t<1) : P t ∈ Ω := by
    have HE : P t = (1-t) • c+t • z := by
      dsimp [P]; rw [smul_sub,sub_smul,one_smul]; abel
    rw [HE]
    apply interior_subset (hc.openSegment_closure_interior_subset_interior hcK
      (by simpa [ho.interior_eq] using hz) ?_)
    exact ⟨_,_,sub_pos.mpr h1,h0,by ring,rfl⟩
  have hcvg := positive_supersolution_concave ho hc (pow_pos hk 2) hu hp hV
  have hbalance := zero_mem_closed_contact_hull hK hneK hmin
  let b := min (1/2) (r/(8*‖z-c‖))
  have hnorm : 0 < ‖z-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
  have hb0 : 0 < b := lt_min (by norm_num) (div_pos hr (by positivity))
  have hb1 : b < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hPb := hPin b hb0 hb1
  have hf (a : ℝ) (ha0 : 0<a) (hab : a<b) : u (P b) ≤ u (P a) := by
    have hPa := hPin a ha0 (hab.trans hb1)
    obtain ⟨g,hg⟩ := concave_open_supergradient ho hcvg hPa
    have hn : ‖P a-c‖ ≤ r/4 := by
      have hlt : a ≤ r/(8*‖z-c‖) := hab.le.trans (min_le_right _ _)
      have H := (le_div_iff₀ (by positivity : 0<8*‖z-c‖)).1 hlt
      dsimp [P]
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha0]
      nlinarith
    have hneP : P a ≠ c := fun E => hcΩ (E ▸ hPa)
    have hs' := inward_support_sign ho hc hu hp hPa hneP hr hn hbalance rfl hV hg
    have hG : g (z-c) < 0 := by
      change 0 < g (c-(c+a • (z-c))) at hs'
      rw [← sub_sub,sub_self,zero_sub,map_neg,map_smul,smul_eq_mul] at hs'
      by_contra! H
      exact not_lt_of_ge (neg_nonpos.mpr (mul_nonneg ha0.le H)) hs'
    have hBg := hg _ hPb
    have hD : P b-P a=(b-a) • (z-c) := by dsimp [P]; rw [sub_smul]; abel
    rw [hD,map_smul,smul_eq_mul] at hBg
    exact hBg.trans (by linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) hG])
  have hPc : P 0 = c := by simp [P]
  have hm : MapsTo P (Icc 0 b) (closure Ω) := by
    intro a ha
    by_cases H : a=0
    · simpa [H,hPc] using hcK
    · exact subset_closure (hPin a (lt_of_le_of_ne ha.1 (Ne.symm H)) (ha.2.trans_lt hb1))
  have hE : ∀ᶠ a in 𝓝[>] (0:ℝ), a < b := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb0)
  have hPt : Tendsto P (𝓝[>] (0:ℝ)) (𝓝[K] c) := by
    have hPcont : Continuous P := by unfold P; fun_prop
    have H := hPcont.continuousWithinAt.tendsto_nhdsWithin (x:=0) hm
    rw [hPc] at H
    apply H.mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin,hE] with a ha ha'
    exact ⟨(show 0<a from ha).le,ha'.le⟩
  have hT : Tendsto u (𝓝[K] c) (𝓝 (u c)) := hcont
  have hU := hT.comp hPt
  have hneg : u (P b) ≤ u c := by
    apply ge_of_tendsto hU
    filter_upwards [self_mem_nhdsWithin,hE] with a ha ha'
    exact hf a ha ha'
  exact (not_le_of_gt (hp _ hPb)) (hz0 ▸ hneg)

end
end TruncatedCircumradius
