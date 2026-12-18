import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QuantumDotContinuation

noncomputable def ray (w : ℂ) (t : ℝ) : ℂ := (t:ℂ)*w

theorem negative_ray_exists (n : ℕ) (hn : 1≤n) :
    ∃ w : ℂ, ‖w‖=1 ∧ 0<w.im ∧ (w^(2*n+1)).im = -1 := by
  let k := 2*n+1
  have hk : (3:ℝ)≤k := by exact_mod_cast (show 3≤k by dsimp [k]; omega)
  let θ := 3*Real.pi/(2*(k:ℝ))
  have hp : 0<θ := by dsimp [θ]; positivity
  have hlt : θ<Real.pi := by
    dsimp [θ]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [Real.pi_pos]
  let w := Complex.exp ((θ:ℂ)*Complex.I)
  refine ⟨w,?_ ,?_ ,?_⟩
  · simp [w,Complex.norm_exp]
  · rw [show w=Complex.exp ((θ:ℂ)*Complex.I) by rfl,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
    simpa [Complex.add_im,Complex.mul_im] using Real.sin_pos_of_pos_of_lt_pi hp hlt
  · change (w^k).im = -1
    have hθ : (k:ℝ)*θ=3*Real.pi/2 := by dsimp [θ]; field_simp
    have he : (k:ℂ)*((θ:ℂ)*Complex.I)=((3*Real.pi/2:ℝ):ℂ)*Complex.I := by
      rw [←mul_assoc,←Complex.ofReal_natCast,←Complex.ofReal_mul,hθ]
    rw [show w=Complex.exp ((θ:ℂ)*Complex.I) by rfl,←Complex.exp_nat_mul,he,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
      Complex.I_re,mul_one,mul_zero,zero_add,add_zero]
    rw [show 3*Real.pi/2=Real.pi/2+Real.pi by ring,Real.sin_add_pi,Real.sin_pi_div_two]

noncomputable def radialFlux (u v : ℂ→ℂ) (w : ℂ) (t : ℝ) : ℝ :=
  (Complex.I * (star (u (ray w t)) * v (ray w t) * star w)).re

theorem radial_flux_limit (u v : ℂ→ℂ) (w α : ℂ) (n : ℕ)
    (hu : Tendsto (fun t : ℝ => u (ray w t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (α*w^n)))
    (hv : Tendsto (fun t : ℝ => v (ray w t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (α*(star w)^n))) :
    Tendsto (fun t : ℝ => radialFlux u v w t/t^(2*n)) (𝓝[>] 0)
      (𝓝 (‖α‖^2*(w^(2*n+1)).im)) := by
  have hconj := (Complex.continuous_conj.continuousAt (x:=α*w^n)).tendsto.comp hu
  have hprod := (hconj.mul hv).mul_const (star w)
  have hI := hprod.const_mul Complex.I
  have hreal := (Complex.continuous_re.continuousAt (x:=_)).tendsto.comp hI
  have hl : (Complex.I * (star (α*w^n) * (α*(star w)^n) * star w)).re =
      ‖α‖^2*(w^(2*n+1)).im := by
    rw [star_mul,star_pow]
    have he : star (w)^n * star α * (α * star (w)^n) * star w =
        (α*star α)*(star w)^(2*n+1) := by
      rw [show 2*n+1=n+n+1 by omega,pow_succ,pow_add]
      ring
    rw [he,show α*star α=((‖α‖^2:ℝ):ℂ) by simpa [Complex.star_def] using Complex.mul_conj' α,←star_pow]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,add_zero,sub_zero,zero_sub]
    change -(1 * (‖α‖ ^ 2 * (conj (w^(2*n+1))).im)) = _
    rw [Complex.conj_im]; ring
  rw [←hl]
  apply hreal.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  have hn' : (t:ℂ)^n≠0 := pow_ne_zero _ (by exact_mod_cast ht'.ne')
  have hstep : (Complex.I *
      (star (u (ray w t) / ((t^n:ℝ):ℂ)) * (v (ray w t) / ((t^n:ℝ):ℂ)) * star w)) =
      (Complex.I * (star (u (ray w t)) * v (ray w t) * star w)) / ((t^(2*n):ℝ):ℂ) := by
    push_cast
    simp only [Complex.star_def,map_div₀,map_pow,Complex.conj_ofReal]
    rw [show 2*n=n+n by omega,pow_add]
    field_simp
  change (Complex.I *
      (star (u (ray w t) / ((t^n:ℝ):ℂ)) * (v (ray w t) / ((t^n:ℝ):ℂ)) * star w)).re = _
  rw [hstep,Complex.div_ofReal_re]
  rfl

theorem boundary_matching_coefficients (u v : ℂ→ℂ) (α γ : ℂ) (n : ℕ) (R : ℝ)
    (hR : 0<R)
    (hu : Tendsto (fun t : ℝ => u (ray 1 t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0) (𝓝 α))
    (hv : Tendsto (fun t : ℝ => v (ray 1 t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0) (𝓝 γ))
    (hmatch : ∀ t ∈ Ioo 0 R, u (ray 1 t)=v (ray 1 t)) : α=γ := by
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t<R := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      u (ray 1 t) / ((t^n:ℝ):ℂ) = v (ray 1 t) / ((t^n:ℝ):ℂ) := by
    filter_upwards [self_mem_nhdsWithin,hb] with t ht htR
    rw [hmatch t ⟨ht,htR⟩]
  exact tendsto_nhds_unique (hu.congr' he) hv

theorem actual_boundary_stream_exclusion (u v : ℂ→ℂ) (p : ℂ→ℝ) (R : ℝ) (hR : 0<R)
    (hzero : p 0=0)
    (hcont : ContinuousAt p 0)
    (hnonneg : ∀ w t, ‖w‖=1 → 0<w.im → t∈Ioo 0 R → 0≤p (ray w t))
    (hstream : ∀ w t, ‖w‖=1 → 0<w.im → t∈Ioo 0 R →
      HasDerivAt (fun r => p (ray w r)) (radialFlux u v w t) t)
    (hmatch : ∀ t ∈ Ioo 0 R, u (ray 1 t)=v (ray 1 t))
    (n : ℕ) (hn : 1≤n) (α γ : ℂ) (hlead : α≠0 ∨ γ≠0)
    (hu : ∀ w : ℂ, Tendsto (fun t : ℝ => u (ray w t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (α*w^n)))
    (hv : ∀ w : ℂ, Tendsto (fun t : ℝ => v (ray w t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (γ*(star w)^n))) :
    False := by
  have he : α=γ := boundary_matching_coefficients u v α γ n R hR
    (by simpa using hu 1) (by simpa using hv 1) hmatch
  subst γ
  have hα : α≠0 := hlead.elim id id
  obtain ⟨w,hwn,hw,hwi⟩ := negative_ray_exists n hn
  have hlim := radial_flux_limit u v w α n (hu w) (hv w)
  have hneg : ‖α‖^2*(w^(2*n+1)).im < 0 := by
    rw [hwi]
    have h := norm_pos_iff.mpr hα
    nlinarith
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, radialFlux u v w t/t^(2*n)<0 := hlim (gt_mem_nhds hneg)
  have hnear := eventually_nhdsWithin_iff.1 hev
  obtain ⟨δ,hδ,hδspec⟩ := Metric.eventually_nhds_iff.1 hnear
  let b := min δ R/2
  have hb : 0<b := by dsimp [b]; positivity
  have hbδ : b<δ := by dsimp [b]; have := min_le_left δ R; linarith
  have hbR : b<R := by dsimp [b]; have := min_le_right δ R; linarith
  have hnegFlux (t : ℝ) (ht : t ∈ Ioo 0 b) : radialFlux u v w t<0 := by
    have hd : dist t 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]; exact ht.2.trans hbδ
    exact (div_lt_iff₀ (pow_pos ht.1 _)).1 (hδspec hd ht.1) |>.trans_eq (zero_mul _)
  have hc : ContinuousOn (fun r => p (ray w r)) (Icc 0 b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · apply ContinuousAt.continuousWithinAt
      have hwC : Continuous (ray w) := by unfold ray; fun_prop
      have hp' : ContinuousAt p (ray w 0) := by simpa [ray] using hcont
      exact hp'.comp hwC.continuousAt
    · exact (hstream w t hwn hw ⟨hpos,ht.2.trans_lt hbR⟩).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun r => p (ray w r)) (Icc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro t ht
    rw [interior_Icc] at ht
    rw [(hstream w t hwn hw ⟨ht.1,ht.2.trans hbR⟩).deriv]
    exact hnegFlux t ht
  have ht := hanti ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ hb
  have hu' := hnonneg w b hwn hw ⟨hb,hbR⟩
  have hz : p (ray w 0)=0 := by simpa [ray] using hzero
  exact (not_lt_of_ge hu') (ht.trans_eq hz)

structure Ground (K : Type*) [TopologicalSpace K] where
  u : C(K,ℂ)
  v : C(K,ℂ)
  p : C(K,ℝ)

noncomputable def W {K : Type*} [TopologicalSpace K] (a : ℝ) (g : Ground K) (x : K) : ℝ :=
  ‖g.u x‖^2-a*g.p x

theorem W_continuous {K : Type*} [TopologicalSpace K] (a : ℝ) (g : Ground K) :
    Continuous (W a g) := by unfold W; fun_prop

def Good {K : Type*} [TopologicalSpace K] (g : Ground K) : Prop := ∀ x, g.u x≠0

abbrev Spinor : Type := ℂ × ℂ

def FactorizationNearZero (u v : ℂ→ℂ) : Prop :=
  ∃ (Q : ℂ→(Spinor→L[ℂ] Spinor)) (H : ℂ→Spinor),
    ContinuousAt Q 0 ∧ Function.Injective (Q 0) ∧ AnalyticAt ℂ H 0 ∧ H 0=0 ∧
    (¬∀ᶠ z in 𝓝 (0:ℂ), H z=0) ∧
    ∀ᶠ z in 𝓝 (0:ℂ), (u z, star (v z))=Q z (H z)

theorem leading_spinor_from_factorization (u v : ℂ→ℂ) (h : FactorizationNearZero u v) :
    ∃ (n : ℕ) (α γ : ℂ), 1≤n ∧ (α≠0 ∨ γ≠0) ∧
      (∀ w : ℂ, Tendsto (fun t : ℝ => u (ray w t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (α*w^n))) ∧
      (∀ w : ℂ, Tendsto (fun t : ℝ => v (ray w t) / ((t^n:ℝ):ℂ)) (𝓝[>] 0)
        (𝓝 (γ*(star w)^n))) := by
  obtain ⟨Q,H,hQ,hQin,hH,hH0,hHnz,hF⟩ := h
  let n := analyticOrderNatAt H (0:ℂ)
  have hfinite := (not_congr analyticOrderAt_eq_top).2 hHnz
  obtain ⟨G,hG,hG0,hfac⟩ := hH.analyticOrderAt_ne_top.mp hfinite
  change ∀ᶠ z in 𝓝 (0:ℂ), H z = (z-0)^n • G z at hfac
  have hn : 1≤n := by
    by_contra! hn'
    have he : n=0 := by omega
    have hf := hfac.self_of_nhds
    rw [he,pow_zero,one_smul,hH0] at hf
    exact hG0 hf.symm
  let g := Q 0 (G 0)
  have hgn : g≠0 := by
    intro hz
    apply hG0
    exact hQin (hz.trans (map_zero (Q 0)).symm)
  refine ⟨n,g.1,star g.2,hn,?_,?_,?_⟩
  · contrapose! hgn
    exact Prod.ext hgn.1 (by simpa using hgn.2)
  · intro w
    have hwr : ContinuousAt (ray w) 0 := by unfold ray; fun_prop
    have ht : Tendsto (ray w) (𝓝[>] 0) (𝓝 0) := by
      simpa [ray] using hwr.tendsto.mono_left nhdsWithin_le_nhds
    have hg : Tendsto (fun t : ℝ => Q (ray w t) (G (ray w t))) (𝓝[>] 0) (𝓝 g) :=
      ((hQ.clm_apply hG.continuousAt).tendsto.comp ht)
    have hc := (continuous_fst.continuousAt (x:=w^n • g)).tendsto.comp ((tendsto_const_nhds (x:=w^n)).smul hg)
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, u (ray w t) / ((t^n:ℝ):ℂ) =
        (w^n • Q (ray w t) (G (ray w t))).1 := by
      filter_upwards [ht hF,ht hfac,self_mem_nhdsWithin] with t hFt hFt' htp
      change (u (ray w t),star (v (ray w t)))=Q (ray w t) (H (ray w t)) at hFt
      change H (ray w t)=(ray w t-0)^n • G (ray w t) at hFt'
      rw [sub_zero,show (ray w t)^n=(t:ℂ)^n*w^n by simp [ray,mul_pow]] at hFt'
      have ht0 : ((t^n:ℝ):ℂ)≠0 := by
        exact_mod_cast (pow_ne_zero n (ne_of_gt (show 0<t from htp)))
      have hv := congrArg Prod.fst hFt
      simp only at hv
      rw [hv,hFt',map_smul]
      change ((t:ℂ)^n*w^n)*(Q (↑t*w) (G (↑t*w))).1 / ((t^n:ℝ):ℂ) = _
      rw [←Complex.ofReal_pow, mul_assoc]
      field_simp
      rfl
    have hc' := hc.congr' (he.mono fun _ h => h.symm)
    simpa [mul_comm] using hc'
  · intro w
    have hwr : ContinuousAt (ray w) 0 := by unfold ray; fun_prop
    have ht : Tendsto (ray w) (𝓝[>] 0) (𝓝 0) := by
      simpa [ray] using hwr.tendsto.mono_left nhdsWithin_le_nhds
    have hg : Tendsto (fun t : ℝ => Q (ray w t) (G (ray w t))) (𝓝[>] 0) (𝓝 g) :=
      ((hQ.clm_apply hG.continuousAt).tendsto.comp ht)
    have hc := (continuous_snd.continuousAt (x:=w^n • g)).tendsto.comp ((tendsto_const_nhds (x:=w^n)).smul hg)
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, star (v (ray w t)) / ((t^n:ℝ):ℂ) =
        (w^n • Q (ray w t) (G (ray w t))).2 := by
      filter_upwards [ht hF,ht hfac,self_mem_nhdsWithin] with t hFt hFt' htp
      change (u (ray w t),star (v (ray w t)))=Q (ray w t) (H (ray w t)) at hFt
      change H (ray w t)=(ray w t-0)^n • G (ray w t) at hFt'
      rw [sub_zero,show (ray w t)^n=(t:ℂ)^n*w^n by simp [ray,mul_pow]] at hFt'
      have ht0 : ((t^n:ℝ):ℂ)≠0 := by
        exact_mod_cast (pow_ne_zero n (ne_of_gt (show 0<t from htp)))
      have hv := congrArg Prod.snd hFt
      simp only at hv
      rw [hv,hFt',map_smul]
      change ((t:ℂ)^n*w^n)*(Q (↑t*w) (G (↑t*w))).2 / ((t^n:ℝ):ℂ) = _
      rw [←Complex.ofReal_pow,mul_assoc]
      field_simp
      rfl
    have hh := (Complex.continuous_conj.continuousAt (x:=_)).tendsto.comp (hc.congr' (he.mono fun _ h => h.symm))
    simpa [Function.comp_def,Complex.star_def,map_div₀, mul_comm] using hh

/-- The literal radial version of the reflected spinor chart at a possible zero.
The expansion data describe the spinors, not the stream. -/
def ReflectedZeroChart : Prop :=
  ∃ (u v : ℂ→ℂ) (p : ℂ→ℝ) (R : ℝ), 0<R ∧ p 0=0 ∧ ContinuousAt p 0 ∧
  (∀ w t, ‖w‖=1 → 0<w.im → t∈Ioo 0 R → 0≤p (ray w t)) ∧
  (∀ w t, ‖w‖=1 → 0<w.im → t∈Ioo 0 R →
      HasDerivAt (fun r => p (ray w r)) (radialFlux u v w t) t) ∧
  (∀ t ∈ Ioo 0 R, u (ray 1 t)=v (ray 1 t)) ∧
  FactorizationNearZero u v

theorem no_reflected_zero_chart : ¬ReflectedZeroChart := by
  rintro ⟨u,v,p,R,hR,hzero,hcont,hnonneg,hstream,hmatch,hfact⟩
  obtain ⟨n,α,γ,hn,hlead,hu,hv⟩ := leading_spinor_from_factorization u v hfact
  exact actual_boundary_stream_exclusion u v p R hR hzero hcont hnonneg hstream hmatch
    n hn α γ hlead hu hv

structure StreamIdentities {K : Type*} [TopologicalSpace K] (B : Set K)
    (a b : ℝ) (g : Ground K) : Prop where
  boundary : ∀ x ∈ B, g.p x=0
  streamMinimum : ∀ x ∉ B, (∀ y, g.p x≤g.p y) →
    (star (g.u x)*g.v x=0 ∧ 0≤a*‖g.v x‖^2 - b*‖g.u x‖^2)
  WMinimum : ∃ uz : K → ℂ, ∀ x ∉ B, (∀ y, W a g x≤W a g y) →
    (g.u x*star (uz x)=0 ∧ 0≤4*‖uz x‖^2-a*b*‖g.u x‖^2)

theorem nonvanishing_stream_nonnegative {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {B : Set K} {a b : ℝ} (hb : 0<b)
    (g : Ground K) (idt : StreamIdentities B a b g) (hg : Good g) : ∀ x, 0≤g.p x := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.p.continuous.continuousOn
  have hMin : ∀ y, g.p x≤g.p y := fun y => hx (mem_univ y)
  by_cases hB : x∈B
  · intro y
    simpa only [idt.boundary x hB] using hMin y
  · obtain ⟨hcrit,hLap⟩ := idt.streamMinimum x hB hMin
    have hv : g.v x=0 := (mul_eq_zero.mp hcrit).resolve_left (by simpa using hg x)
    rw [hv,norm_zero] at hLap
    have hh := mul_pos hb (sq_pos_of_pos (norm_pos_iff.mpr (hg x)))
    nlinarith only [hh,hLap]

theorem nonvanishing_W_ge_boundaryMin {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {B : Set K} {a b c : ℝ} (ha : 0<a) (hb : 0<b)
    (g : Ground K) (idt : StreamIdentities B a b g) (hg : Good g)
    (hc : ∀ x ∈ B, c≤‖g.u x‖^2) : ∀ y, c≤W a g y := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (W_continuous a g).continuousOn
  have hMin : ∀ y, W a g x≤W a g y := fun y => hx (mem_univ y)
  by_cases hB : x∈B
  · intro y
    have hxx : c≤W a g x := by simpa only [W,idt.boundary x hB,mul_zero,sub_zero] using hc x hB
    exact hxx.trans (hMin y)
  · obtain ⟨uz,hid⟩ := idt.WMinimum
    obtain ⟨hcrit,hLap⟩ := hid x hB hMin
    have hu : uz x=0 := by simpa using (mul_eq_zero.mp hcrit).resolve_left (hg x)
    rw [hu,norm_zero] at hLap
    have hh := mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (hg x)))
    nlinarith only [hh,hLap]

theorem nonvanishing_stream_positive {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {B : Set K} {a b : ℝ} (hb : 0<b)
    (g : Ground K) (idt : StreamIdentities B a b g) (hg : Good g) :
    ∀ x ∉ B, 0<g.p x := by
  have hp := nonvanishing_stream_nonnegative hb g idt hg
  intro x hx
  by_contra! hh
  have hzero : g.p x=0 := le_antisymm hh (hp x)
  obtain ⟨hcrit,hLap⟩ := idt.streamMinimum x hx (fun y => hzero ▸ hp y)
  have hv : g.v x=0 := (mul_eq_zero.mp hcrit).resolve_left (by simpa using hg x)
  rw [hv,norm_zero] at hLap
  have h := mul_pos hb (sq_pos_of_pos (norm_pos_iff.mpr (hg x)))
  nlinarith only [h,hLap]

theorem compact_u_lower_bound {K : Type*} [TopologicalSpace K] (B : Set K)
    (hB : IsCompact B) (hBn : B.Nonempty)
    (u : C(K,ℂ)) (hu : ∀ x ∈ B, u x≠0) :
    ∃ m>0, ∀ x ∈ B, m≤‖u x‖ := by
  obtain ⟨x,hx,hmin⟩ := hB.exists_isMinOn hBn u.continuous.norm.continuousOn
  exact ⟨‖u x‖,norm_pos_iff.mpr (hu x hx),fun y hy => hmin hy⟩

theorem nonvanishing_W_positive {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {B : Set K} (hB : IsCompact B) (hBn : B.Nonempty)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (g : Ground K)
    (idt : StreamIdentities B a b g) (hg : Good g) :
    ∀ x, 0<W a g x := by
  obtain ⟨m,hm,hml⟩ := compact_u_lower_bound B hB hBn g.u (fun x _ => hg x)
  intro x
  have hh := nonvanishing_W_ge_boundaryMin ha hb g idt hg
    (c:=m^2) (fun y hy => pow_le_pow_left₀ hm.le (hml y hy) 2) x
  exact (pow_pos hm 2).trans_le hh

def SimpleAt {K : Type*} [TopologicalSpace K] (mode : ℝ→Ground K→Prop)
    (a : ℝ) (g : Ground K) : Prop :=
  ∀ g' : Ground K, mode a g' → ∃ c : ℂ, ∀ x, g'.u x=c*g.u x

noncomputable def transformDensity {K : Type*} [TopologicalSpace K] (a : ℝ)
    (g : Ground K) (qz qbar : K→ℂ) (x : K) : ℝ :=
  W a g x * ‖qbar x‖^2 + a*g.p x*‖qz x‖^2

def GroundTransform {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (μ : Measure K) (B : Set K) (a : ℝ) (g g' : Ground K) : Prop :=
  ∃ qz qbar : K→ℂ,
    Integrable (transformDensity a g qz qbar) (μ.restrict Bᶜ) ∧
    (∫ x, transformDensity a g qz qbar x ∂(μ.restrict Bᶜ)) = 0 ∧
    ((∀ᵐ x ∂(μ.restrict Bᶜ), qz x=0 ∧ qbar x=0) →
      ∃ c : ℂ, ∀ x, g'.u x / g.u x=c)

theorem actual_ground_transform_simple {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] [MeasurableSpace K] (μ : Measure K)
    {B : Set K} (hB : IsCompact B) (hBn : B.Nonempty) (hBm : MeasurableSet B)
    {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (g g' : Ground K) (idt : StreamIdentities B a b g) (hg : Good g)
    (hT : GroundTransform μ B a g g') :
    ∃ c : ℂ, ∀ x, g'.u x=c*g.u x := by
  obtain ⟨qz,qbar,hi,hEq,hconst⟩ := hT
  have hW := nonvanishing_W_positive hB hBn ha hb g idt hg
  have hp := nonvanishing_stream_positive hb g idt hg
  have hin : ∀ᵐ x ∂(μ.restrict Bᶜ), x∉B := ae_restrict_mem hBm.compl
  have hnn : 0 ≤ᵐ[μ.restrict Bᶜ] transformDensity a g qz qbar := by
    filter_upwards [hin] with x hx
    unfold transformDensity
    have hy := hp x hx
    have hw := hW x
    positivity
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp hEq
  have hgrad : ∀ᵐ x ∂(μ.restrict Bᶜ), qz x=0 ∧ qbar x=0 := by
    filter_upwards [hin,hz] with x hx hzero
    change transformDensity a g qz qbar x=0 at hzero
    change W a g x * ‖qbar x‖^2 + a*g.p x*‖qz x‖^2=0 at hzero
    have hAp := mul_pos ha (hp x hx)
    have hW0 := hW x
    constructor
    · by_contra h
      have hpz := mul_pos hAp (pow_pos (norm_pos_iff.mpr h) 2)
      have hpb := mul_nonneg hW0.le (sq_nonneg ‖qbar x‖)
      linarith only [hzero,hpz,hpb]
    · by_contra h
      have hpb := mul_pos hW0 (pow_pos (norm_pos_iff.mpr h) 2)
      have hpz := mul_nonneg hAp.le (sq_nonneg ‖qz x‖)
      linarith only [hzero,hpz,hpb]
  obtain ⟨c,hc⟩ := hconst hgrad
  exact ⟨c,fun x => (div_eq_iff (hg x)).1 (hc x)⟩

abbrev Positive := Ioi (0:ℝ)

structure ClassicalContinuation {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] (μ : Measure K) (B : Set K) (coef : Positive→ℝ)
    (mode : ℝ→Ground K→Prop) : Prop where
  boundaryCompact : IsCompact B
  boundaryNonempty : B.Nonempty
  boundaryMeasurable : MeasurableSet B
  positiveCoef : ∀ a, 0<coef a
  initial : ∃ (a : Positive) (g : Ground K), mode a.val g ∧ Good g
  identities : ∀ (a : Positive) (g : Ground K), mode a.val g → StreamIdentities B a.val (coef a) g
  transform : ∀ (a : Positive) (g g' : Ground K), mode a.val g → mode a.val g' → Good g →
    GroundTransform μ B a.val g g'
  simpleContinuation : ∀ (a : Positive) (g : Ground K), mode a.val g → SimpleAt mode a.val g →
    ∃ f : Positive→Ground K, (∀ᶠ t in 𝓝 a, mode t.val (f t)) ∧
      Tendsto (fun t => (f t).u) (𝓝 a) (𝓝 g.u)
  subsequence : ∀ (a : Positive) (aN : ℕ→Positive) (gN : ℕ→Ground K),
    Tendsto aN atTop (𝓝 a) → (∀ j, mode (aN j).val (gN j)) →
    ∃ (φ : ℕ→ℕ) (g : Ground K), StrictMono φ ∧ mode a.val g ∧
      Tendsto (fun j => (gN (φ j)).u) atTop (𝓝 g.u) ∧
      Tendsto (fun j => (gN (φ j)).p) atTop (𝓝 g.p)
  reflected : ∀ (a : Positive) (g : Ground K), mode a.val g →
    (∀ x, 0≤g.p x) → ∀ x ∈ B, g.u x=0 → ReflectedZeroChart

theorem uniform_stable_good {K F : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    {l : Filter F} (u : C(K,ℂ)) (uN : F→C(K,ℂ))
    (hu : ∀ x, u x≠0) (ht : Tendsto uN l (𝓝 u)) :
    ∀ᶠ n in l, ∀ x, uN n x≠0 := by
  obtain ⟨m,hm,hml⟩ := compact_u_lower_bound univ isCompact_univ univ_nonempty u (fun x _ => hu x)
  have hh : ∀ᶠ n in l, dist (uN n) u<m :=
    ht (Metric.ball_mem_nhds u hm)
  filter_upwards [hh] with n hn x
  intro hz
  have hdist := ContinuousMap.dist_apply_le_dist (f := uN n) (g := u) x
  rw [hz,dist_zero_left] at hdist
  exact (not_lt_of_ge ((hml x (mem_univ x)).trans hdist)) hn

theorem limit_closed_through_W {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] (μ : Measure K) (B : Set K) (coef : Positive→ℝ)
    (mode : ℝ→Ground K→Prop) (F : ClassicalContinuation μ B coef mode)
    (a : Positive) (aN : ℕ→Positive) (gN : ℕ→Ground K) (g : Ground K)
    (hm : mode a.val g) (hmN : ∀ n, mode (aN n).val (gN n))
    (hgood : ∀ n, Good (gN n))
    (haN : Tendsto aN atTop (𝓝 a))
    (huN : Tendsto (fun n => (gN n).u) atTop (𝓝 g.u))
    (hpN : Tendsto (fun n => (gN n).p) atTop (𝓝 g.p)) :
    Good g := by
  have pt (x : K) : Tendsto (fun n => (gN n).p x) atTop (𝓝 (g.p x)) :=
    ((continuous_eval_const x).continuousAt (x:=g.p)).tendsto.comp hpN
  have ut (x : K) : Tendsto (fun n => (gN n).u x) atTop (𝓝 (g.u x)) :=
    ((continuous_eval_const x).continuousAt (x:=g.u)).tendsto.comp huN
  have pp : ∀ x, 0≤g.p x := by
    intro x
    exact ge_of_tendsto (pt x) (Eventually.of_forall fun n =>
      nonvanishing_stream_nonnegative (F.positiveCoef (aN n)) (gN n)
        (F.identities (aN n) (gN n) (hmN n)) (hgood n) x)
  have hB : ∀ x ∈ B, g.u x≠0 :=
    fun x hx hz => no_reflected_zero_chart (F.reflected a g hm pp x hx hz)
  obtain ⟨m,hmpos,hmL⟩ := compact_u_lower_bound B F.boundaryCompact F.boundaryNonempty g.u hB
  have hh : ∀ᶠ n in atTop, dist (gN n).u g.u<m/2 :=
    huN (Metric.ball_mem_nhds g.u (by positivity))
  have hwa (x : K) : Tendsto (fun n => W (aN n).val (gN n) x) atTop (𝓝 (W a.val g x)) :=
    ((ut x).norm.pow 2).sub ((continuous_subtype_val.continuousAt (x:=a)).tendsto.comp haN |>.mul (pt x))
  have hPos (x : K) : 0<W a.val g x := by
    refine (pow_pos (by positivity : 0<m/2) 2).trans_le (ge_of_tendsto (hwa x) ?_)
    filter_upwards [hh] with n hn
    apply nonvanishing_W_ge_boundaryMin (aN n).prop (F.positiveCoef (aN n)) (gN n)
      (F.identities (aN n) (gN n) (hmN n)) (hgood n) _ x
    intro y hy
    apply pow_le_pow_left₀ (by positivity)
    have hdist := ContinuousMap.dist_apply_le_dist (f := (gN n).u) (g := g.u) y
    have htri := dist_triangle_left (g.u y) 0 ((gN n).u y)
    rw [dist_zero_right,dist_zero_right] at htri
    linarith only [htri,hdist,hmL y hy,hn]
  intro x hz
  have hp0 := mul_nonneg a.prop.le (pp x)
  have hh' := hPos x
  simp only [W,hz,norm_zero,zero_pow (by decide : 2≠0),zero_sub] at hh'
  linarith

theorem actual_all_scalar_parameters_nonvanishing {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] [MeasurableSpace K] (μ : Measure K) (B : Set K)
    (coef : Positive→ℝ) (mode : ℝ→Ground K→Prop) (F : ClassicalContinuation μ B coef mode) :
    ∀ a>0, ∃ g : Ground K, mode a g ∧ Good g ∧ SimpleAt mode a g := by
  let S : Set Positive := {a | ∃ g : Ground K, mode a.val g ∧ Good g}
  have simple (a : Positive) (g : Ground K) (hm : mode a.val g) (hgood : Good g) :
      SimpleAt mode a.val g := by
    intro g' hg'
    exact actual_ground_transform_simple μ F.boundaryCompact F.boundaryNonempty F.boundaryMeasurable
      a.prop (F.positiveCoef a) g g' (F.identities a g hm) hgood
      (F.transform a g g' hm hg' hgood)
  have hOpen : IsOpen S := by
    apply isOpen_iff_mem_nhds.2
    intro a ha
    obtain ⟨g,hm,hg⟩ := ha
    obtain ⟨f,hf,ht⟩ := F.simpleContinuation a g hm (simple a g hm hg)
    filter_upwards [hf,uniform_stable_good g.u (fun t => (f t).u) hg ht] with t hm' hgood
    exact ⟨f t,hm',hgood⟩
  have hClosed : IsClosed S := by
    apply isSeqClosed_iff_isClosed.mp
    intro aN a haN hall
    choose gN hmN hgood using haN
    obtain ⟨φ,g,hφ,hm,hu,hp⟩ := F.subsequence a aN gN hall hmN
    exact ⟨g,hm,limit_closed_through_W μ B coef mode F a (aN∘φ) (gN∘φ) g hm
      (fun j => hmN (φ j)) (fun j => hgood (φ j)) (hall.comp hφ.tendsto_atTop) hu hp⟩
  letI : PreconnectedSpace Positive := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have hs : S.Nonempty := F.initial
  have hAll : S=univ := IsClopen.eq_univ ⟨hClosed,hOpen⟩ hs
  intro a ha
  let a' : Positive := ⟨a,ha⟩
  have hmS : a'∈S := hAll.symm ▸ (mem_univ a')
  obtain ⟨g,hm,hg⟩ := hmS
  exact ⟨g,hm,hg,simple a' g hm hg⟩

def PlanarContinuation (Ω : Set ℂ) (hBound : Bornology.IsBounded Ω) (hNonempty : Ω.Nonempty)
    (bottom : ℝ→ℝ) (mode : ℝ→Ground (closure Ω)→Prop) : Prop := by
  letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hBound.isCompact_closure
  letI : Nonempty (closure Ω) := nonempty_subtype.mpr (hNonempty.mono subset_closure)
  exact ClassicalContinuation (Measure.comap Subtype.val volume)
    (Subtype.val ⁻¹' frontier Ω) (fun a => bottom a.val/a.val) mode

theorem planar_scalar_nonvanishing_and_simplicity (Ω : Set ℂ) (hBound : Bornology.IsBounded Ω)
    (hNonempty : Ω.Nonempty) (bottom : ℝ→ℝ) (mode : ℝ→Ground (closure Ω)→Prop)
    (facts : PlanarContinuation Ω hBound hNonempty bottom mode) :
    ∀ a>0, ∃ g : Ground (closure Ω), mode a g ∧ Good g ∧ SimpleAt mode a g := by
  letI : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hBound.isCompact_closure
  letI : Nonempty (closure Ω) := nonempty_subtype.mpr (hNonempty.mono subset_closure)
  exact actual_all_scalar_parameters_nonvanishing (Measure.comap Subtype.val volume)
    (Subtype.val ⁻¹' frontier Ω) (fun a => bottom a.val/a.val) mode facts

end QuantumDotContinuation

