import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.ProjIcc
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open Set MeasureTheory Filter
open scoped Topology
set_option linter.unusedSectionVars false

namespace MZRaw
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def fromWeak (q : WeakDual ℂ H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual q)
theorem weakPair_continuous :
    Continuous (fun p : H × WeakDual ℂ H => toWeakSpace ℂ (H × H) (p.1, fromWeak p.2)) := by
  apply WeakBilin.continuous_of_continuous_eval
  intro f
  change Continuous (fun p : H × WeakDual ℂ H => f (p.1, fromWeak p.2))
  let g : StrongDual ℂ H := f.comp (ContinuousLinearMap.inr ℂ H H)
  let v : H := (InnerProductSpace.toDual ℂ H).symm g
  have hg : ∀ u, f (0, u) = inner ℂ v u := by
    intro u
    change g u = inner ℂ ((InnerProductSpace.toDual ℂ H).symm g) u
    exact InnerProductSpace.toDual_symm_apply.symm
  have he : ∀ (p : H × WeakDual ℂ H),
      f (p.1, fromWeak p.2) = f (p.1, 0) + (starRingEnd ℂ) (p.2 v) := by
    intro p
    rw [← show (p.1, 0) + (0, fromWeak p.2) = (p.1, fromWeak p.2) by simp,
        map_add, hg, ← inner_conj_symm]
    congr 1
    exact congrArg (starRingEnd ℂ) (InnerProductSpace.toDual_symm_apply)
  simp_rw [he]
  exact (f.continuous.comp (continuous_fst.prodMk continuous_const)).add
    (RCLike.continuous_conj.comp ((WeakBilin.eval_continuous _ v).comp continuous_snd))
theorem weakGraph_closed (G : Submodule ℂ (H × H))
    (hG : IsClosed (G : Set (H × H))) :
    IsClosed {p : H × WeakDual ℂ H | (p.1, fromWeak p.2) ∈ G} := by
  have hc : Convex ℝ (G : Set (H × H)) := (G.restrictScalars ℝ).convex
  have hw : IsClosed (toWeakSpace ℂ (H × H) '' (G : Set (H × H))) := by
    rw [← hG.closure_eq, hc.toWeakSpace_closure ℂ]
    exact isClosed_closure
  convert hw.preimage (weakPair_continuous (H := H)) using 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨q, hq, he⟩ => (LinearEquiv.injective _ he) ▸ hq⟩

theorem weakGraph_boundedRange_closed (G : Submodule ℂ (H × H))
    (hG : IsClosed (G : Set (H × H))) (r : ℝ) :
    IsClosed {x : H | ∃ y, ‖y‖ ≤ r ∧ (x, y) ∈ G} := by
  let D : Set (WeakDual ℂ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r
  letI : CompactSpace D :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall ℂ 0 r)
  have hc : IsClosed {p : H × D | (p.1, fromWeak p.2.1) ∈ G} :=
    (weakGraph_closed G hG).preimage
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ hc using 1
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    let q := (WeakDual.toStrongDual (𝕜 := ℂ) (E := H)).symm (InnerProductSpace.toDual ℂ H y)
    have hq : q ∈ D := by
      change dist (InnerProductSpace.toDual ℂ H y) 0 ≤ r
      simpa using hy
    have hback : fromWeak q = y := by
      change (InnerProductSpace.toDual ℂ H).symm
        (WeakDual.toStrongDual (WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ H y))) = y
      rw [LinearEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨(x, ⟨q, hq⟩), by simpa [hback] using hxy, rfl⟩
  · rintro ⟨⟨x', q⟩, h, rfl⟩
    refine ⟨fromWeak q.1, ?_, h⟩
    have hq := q.2
    change dist (WeakDual.toStrongDual q.1) 0 ≤ r at hq
    simpa [fromWeak] using hq
theorem weakEval_continuous (g : StrongDual ℂ H) :
    Continuous (g ∘ fromWeak : WeakDual ℂ H → ℂ) := by
  let v : H := (InnerProductSpace.toDual ℂ H).symm g
  have he : ∀ q : WeakDual ℂ H, g (fromWeak q) = (starRingEnd ℂ) (q v) := by
    intro q
    rw [← InnerProductSpace.toDual_symm_apply (x := fromWeak q) (y := g),
        ← inner_conj_symm]
    congr 1
    exact InnerProductSpace.toDual_symm_apply
  change Continuous (fun q : WeakDual ℂ H => g (fromWeak q))
  simp_rw [he]
  exact RCLike.continuous_conj.comp (WeakBilin.eval_continuous (topDualPairing ℂ H) v)

theorem weakGraph_projected_closed (G : Submodule ℂ (H × H))
    (hG : IsClosed (G : Set (H × H))) (Q : H →L[ℂ] H) (r : ℝ) :
    IsClosed {xz : H × H | ∃ y, ‖y‖ ≤ r ∧ (xz.1,y) ∈ G ∧ Q y = xz.2} := by
  let D : Set (WeakDual ℂ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r
  letI : CompactSpace D :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall ℂ 0 r)
  let M := (H × H) × D
  have hc₁ : IsClosed {p : M | (p.1.1, fromWeak p.2.1) ∈ G} :=
    (weakGraph_closed G hG).preimage
      ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hc₂ : IsClosed {p : M | Q (fromWeak p.2.1) = p.1.2} := by
    have he : {p : M | Q (fromWeak p.2.1) = p.1.2} =
        ⋂ g : StrongDual ℂ H, {p | g (Q (fromWeak p.2.1)) = g p.1.2} := by
      ext p
      simp only [mem_setOf_eq, mem_iInter]
      constructor
      · intro h g; rw [h]
      · intro h
        let u : H := Q (fromWeak p.2.1) - p.1.2
        have hu : inner ℂ u u = 0 := by
          rw [← InnerProductSpace.toDual_apply]
          change InnerProductSpace.toDual ℂ H u (Q (fromWeak p.2.1) - p.1.2) = 0
          rw [map_sub, h, sub_self]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hu)
    rw [he]
    refine isClosed_iInter fun g => isClosed_eq ?_ ?_
    · exact (weakEval_continuous (g.comp Q)).comp (continuous_subtype_val.comp continuous_snd)
    · exact g.continuous.comp (continuous_snd.comp continuous_fst)
  convert isClosedMap_fst_of_compactSpace _ (hc₁.inter hc₂) using 1
  ext x
  constructor
  · rintro ⟨y, hy, hxy, hQ⟩
    let q := (WeakDual.toStrongDual (𝕜 := ℂ) (E := H)).symm (InnerProductSpace.toDual ℂ H y)
    have hq : q ∈ D := by
      change dist ((WeakDual.toStrongDual (𝕜 := ℂ) (E := H)) q) 0 ≤ r
      simpa [q] using hy
    have hback : fromWeak q = y := by
      change (InnerProductSpace.toDual ℂ H).symm
        (WeakDual.toStrongDual (WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ H y))) = y
      rw [LinearEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
    exact ⟨(x, ⟨q, hq⟩), by
      change (x.1, fromWeak q) ∈ G ∧ Q (fromWeak q) = x.2
      rw [hback]
      exact ⟨hxy, hQ⟩, rfl⟩
  · rintro ⟨⟨x', q⟩, ⟨h, hQ⟩, rfl⟩
    refine ⟨fromWeak q.1, ?_, h, hQ⟩
    have hq := q.2
    change dist (WeakDual.toStrongDual q.1) 0 ≤ r at hq
    simpa [fromWeak] using hq
theorem projectedGraph_convex (G : Submodule ℂ (H × H)) (Q : H →L[ℂ] H) (r : ℝ) :
    Convex ℝ {xz : H × H | ∃ y, ‖y‖ ≤ r ∧ (xz.1,y) ∈ G ∧ Q y = xz.2} := by
  rintro xz ⟨x, hx, hxx, hxz⟩ yz ⟨y, hy, hyy, hyz⟩ a b ha hb hab
  refine ⟨a • x + b • y, ?_, ?_, ?_⟩
  · calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · exact (G.restrictScalars ℝ).add_mem ((G.restrictScalars ℝ).smul_mem a hxx)
        ((G.restrictScalars ℝ).smul_mem b hyy)
  · change Q (a • x + b • y) = a • xz.2 + b • yz.2
    rw [map_add]
    rw [← hxz, ← hyz]
    exact congrArg₂ (· + ·) ((Q.restrictScalars ℝ).map_smul a x) ((Q.restrictScalars ℝ).map_smul b y)

theorem projectedGraph_integral (G : Submodule ℂ (H × H))
    (hG : IsClosed (G : Set (H × H))) (Q : H →L[ℂ] H) (r d : ℝ) (hd : 0 < d)
    (f : ℝ → H × H) (hf : ContinuousOn f (Icc 0 d))
    (hm : ∀ t ∈ Ioc 0 d, ∃ y, ‖y‖ ≤ r ∧ ((f t).1,y) ∈ G ∧ Q y = (f t).2) :
    ∃ y, ((∫ t in (0 : ℝ)..d, f t).1,y) ∈ G ∧ Q y = (∫ t in (0 : ℝ)..d, f t).2 := by
  let V : Set (H × H) := {xz | ∃ y, ‖y‖ ≤ r ∧ (xz.1,y) ∈ G ∧ Q y = xz.2}
  have hi : IntegrableOn f (Ioc (0 : ℝ) d) :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm' : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) d)), f t ∈ V :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hm)
  have hvol : volume (Ioc (0 : ℝ) d) = ENNReal.ofReal d := by simp
  have hv := (projectedGraph_convex G Q r).set_average_mem
    (weakGraph_projected_closed G hG Q r) (by rw [hvol]; exact ENNReal.ofReal_ne_zero_iff.mpr hd)
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) hm' hi
  rw [MeasureTheory.setAverage_eq] at hv
  have hsm : volume.real (Ioc (0 : ℝ) d) = d := by
    change (volume (Ioc (0 : ℝ) d)).toReal = d
    rw [hvol, ENNReal.toReal_ofReal hd.le]
  rw [hsm, ← intervalIntegral.integral_of_le hd.le] at hv
  obtain ⟨y, -, hy, hQ⟩ := hv
  refine ⟨d • y, ?_, ?_⟩
  · have h := (G.restrictScalars ℝ).smul_mem d hy
    change (d • (d⁻¹ • (∫ t in (0 : ℝ)..d, f t).1), d • y) ∈ G at h
    rwa [smul_smul, mul_inv_cancel₀ hd.ne', one_smul] at h
  · have hh : d * d⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
    change Q (d • y) = _
    rw [show Q (d • y) = d • Q y from (Q.restrictScalars ℝ).map_smul d y, hQ]
    change d • (d⁻¹ • (∫ t in (0 : ℝ)..d, f t).2) = _
    rw [smul_smul, hh, one_smul]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
theorem raw_localBound (G : Submodule ℂ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hunique : ∀ {x y z : H}, (x,y) ∈ G → (x,z) ∈ G → y = z)
    {T : ℝ} (hT : 0 < T) (J : ℝ → K → H)
    (S : ℝ → K → K) (B : ℝ → K →L[ℂ] H)
    (hcont : ∀ x, ContinuousOn (fun t => J t x) (Icc 0 T))
    (hmem : ∀ t ∈ Icc 0 T, ∀ x, (J t x,B t x) ∈ G)
    (hBsplit : ∀ a h, 0 ≤ a → 0 ≤ h → a+h ≤ T →
      ∀ x, B h x = B (a+h) x - B a (S h x))
    {C : ℝ} (hC : 0 ≤ C) (hS : ∀ h ∈ Icc 0 T, ∀ x, ‖S h x‖ ≤ C * ‖x‖) :
    ∃ d ∈ Ioc 0 T, ∃ R ≥ 0, ∀ t ∈ Icc 0 d, ∀ x, ‖B t x‖ ≤ R * ‖x‖ := by
  let I := Ioo (0 : ℝ) T
  letI : Nonempty I := ⟨⟨T/2, by dsimp [I]; constructor <;> linarith⟩⟩
  letI : LocallyCompactSpace I := isOpen_Ioo.locallyCompactSpace
  let F (n : ℕ) : Set I := {t | ‖B t.1‖ ≤ n}
  have hF : ∀ n, IsClosed (F n) := by
    intro n
    have he : F n = ⋂ x : K, {t : I | ∃ y, ‖y‖ ≤ (n : ℝ) * ‖x‖ ∧ (J t.1 x,y) ∈ G} := by
      ext t
      simp only [F, mem_setOf_eq, mem_iInter]
      have hTt : t.1 ∈ Icc 0 T := Ioo_subset_Icc_self t.2
      constructor
      · intro hn x
        exact ⟨B t.1 x, ((B t.1).le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x)), hmem t.1 hTt x⟩
      · intro hx
        apply ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg n)
        intro x
        obtain ⟨y, hy, hgy⟩ := hx x
        rwa [hunique hgy (hmem t.1 hTt x)] at hy
    rw [he]
    exact isClosed_iInter fun x => (weakGraph_boundedRange_closed G hG _).preimage
      (continuousOn_iff_continuous_restrict.mp ((hcont x).mono Ioo_subset_Icc_self))
  have hcover : ⋃ n, F n = univ := by
    ext t
    simp only [mem_iUnion, F, mem_setOf_eq, mem_univ, iff_true]
    exact exists_nat_ge ‖B t.1‖
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hF hcover
  have hnear : F n ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp ha
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨ha0, haT⟩ := a.2
  let d : ℝ := min (δ/2) ((T-a.1)/2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdT : d ≤ T := (min_le_right _ _).trans (by linarith)
  refine ⟨d, ⟨hd,hdT⟩, n * (1+C), mul_nonneg (Nat.cast_nonneg _) (by linarith), ?_⟩
  intro h hh x
  have hahT : a.1 + h < T := by
    have := hh.2.trans (min_le_right (δ/2) ((T-a.1)/2))
    linarith
  let p : I := ⟨a.1+h, by dsimp [I]; exact ⟨by linarith [hh.1], hahT⟩⟩
  have hdist : p ∈ Metric.ball a δ := by
    change |(a.1+h)-a.1| < δ
    rw [show a.1+h-a.1 = h by ring, abs_of_nonneg hh.1]
    have := hh.2.trans (min_le_left (δ/2) ((T-a.1)/2))
    linarith
  have hpB : ‖B (a.1+h)‖ ≤ n := hs hdist
  have haB : ‖B a.1‖ ≤ n := show a ∈ F n from interior_subset ha
  calc
    ‖B h x‖ = ‖B (a.1+h) x - B a.1 (S h x)‖ :=
      congrArg norm (hBsplit a.1 h ha0.le hh.1 hahT.le x)
    _ ≤ ‖B (a.1+h) x‖ + ‖B a.1 (S h x)‖ := norm_sub_le _ _
    _ ≤ (n : ℝ) * ‖x‖ + n * (C * ‖x‖) := add_le_add
      (((B (a.1+h)).le_opNorm x).trans (mul_le_mul_of_nonneg_right hpB (norm_nonneg x)))
      ((((B a.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right haB (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left
        (hS h ⟨hh.1,hh.2.trans hdT⟩ x) (Nat.cast_nonneg _)))
    _ = n * (1+C) * ‖x‖ := by ring
theorem norm_energy (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection]
    (G : Submodule ℂ (H × H)) {ω a b : ℝ}
    (hdiss : ∀ {x y : H}, (x,y) ∈ G → (inner ℂ x y).re ≤ ω * ‖x‖^2)
    (z : ℝ → H) (hcon : ContinuousOn z (Icc a b))
    (hmem : ∀ t ∈ Ioo a b, z t ∈ K₀)
    (hder : ∀ t ∈ Ioo a b, ∃ y, (z t,y) ∈ G ∧ HasDerivAt z (K₀.starProjection y) t)
    (hab : a ≤ b) : ‖z b‖ ≤ Real.exp (ω*(b-a)) * ‖z a‖ := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let f : ℝ → ℝ := fun t => Real.exp (-2*ω*(t-a)) * ‖z t‖^2
  have hp : ∀ t ∈ Ioo a b, ∃ v ≤ 0, HasDerivAt f v t := by
    intro t ht
    obtain ⟨y,hy,hdy⟩ := hder t ht
    have hipp : inner ℂ (z t) (K₀.starProjection y) = inner ℂ (z t) y := by
      have h := K₀.starProjection_inner_eq_zero y (z t) (hmem t ht)
      rw [inner_sub_left, sub_eq_zero] at h
      rw [← inner_conj_symm (z t) y, ← inner_conj_symm (z t) (K₀.starProjection y), h]
    have hn := hdy.hasFDerivAt.norm_sq.hasDerivAt
    have hnn : HasDerivAt (fun x => ‖z x‖^2)
        (2 * (inner ℂ (z t) (K₀.starProjection y)).re) t := by
      simpa [InnerProductSpace.rclikeToReal] using hn
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-2*ω*(u-a)))
        (Real.exp (-2*ω*(t-a)) * (-2*ω)) t := by
      convert (((hasDerivAt_id t).sub_const a).const_mul (-2*ω)).exp using 1
      simp only [id_eq]
      ring
    refine ⟨_, ?_, hexp.mul hnn⟩
    rw [hipp]
    have hh : (inner ℂ (z t) y).re ≤ ω * ‖z t‖^2 := hdiss hy
    have hz : 0 ≤ Real.exp (-2*ω*(t-a)) := (Real.exp_pos _).le
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hh)]
  have hc : ContinuousOn f (Icc a b) := by
    exact (by fun_prop : Continuous (fun t => Real.exp (-2*ω*(t-a)))).continuousOn.mul
      (hcon.norm.pow _)
  have hanti : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => ((hp t ht).choose_spec.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨v,hv,hfd⟩ := hp t ht
      rwa [hfd.deriv]
  have hfin := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hr : Real.exp (-2*ω*(b-a)) * ‖z b‖^2 ≤ ‖z a‖^2 := by
    simpa [f] using hfin
  have he : Real.exp (-2*ω*(b-a)) * (Real.exp (ω*(b-a)) ^ 2) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, show -2*ω*(b-a)+(2:ℕ)* (ω*(b-a)) = 0 by norm_num; ring,
      Real.exp_zero]
  have hpow : ‖z b‖^2 ≤ (Real.exp (ω*(b-a)) * ‖z a‖)^2 := by
    have h := (mul_le_mul_iff_right₀ (Real.exp_pos (-2*ω*(b-a)))).mp
      (show Real.exp (-2*ω*(b-a)) * ‖z b‖^2 ≤
        Real.exp (-2*ω*(b-a)) * (Real.exp (ω*(b-a)) * ‖z a‖)^2 by
          rw [mul_pow, ← mul_assoc, he, one_mul]
          exact hr)
    exact h
  nlinarith [norm_nonneg (z b), mul_nonneg (Real.exp_pos (ω*(b-a))).le (norm_nonneg (z a))]
noncomputable def prim {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : ℝ → V) (t : ℝ) :=
  ∫ s in (0 : ℝ)..t, w s

theorem prim_der {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {w : ℝ → V} (hc : Continuous w) (t : ℝ) : HasDerivAt (prim w) (w t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem prim_restart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {w : ℝ → V} (hc : Continuous w) (a t : ℝ) :
    prim (fun s => w (s+a)) t = prim w (t+a) - prim w a := by
  rw [prim, intervalIntegral.integral_comp_add_right, zero_add]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (t+a)) |>.trans (by rfl))

structure RawMotion (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection]
    (G : Submodule ℂ (H × H)) (T : ℝ) (x : H) where
  w : ℝ → H
  u : ℝ → H
  continuous_w : Continuous w
  inK : ∀ t ∈ Icc 0 T, w t ∈ K₀
  primK : ∀ t ∈ Icc 0 T, prim w t ∈ K₀
  rawGraph : ∀ t ∈ Icc 0 T, (prim w t, u t) ∈ G
  equation : ∀ t ∈ Icc 0 T, w t = x + K₀.starProjection (u t)

theorem motion_initial {K₀ : Submodule ℂ H} [K₀.HasOrthogonalProjection]
    {G : Submodule ℂ (H × H)}
    (hunique : ∀ {a b c : H}, (a,b) ∈ G → (a,c) ∈ G → b = c)
    {T : ℝ} (hT : 0 ≤ T) {x : H} (M : RawMotion K₀ G T x) : M.w 0 = x := by
  have hz : (prim M.w 0, (0 : H)) ∈ G := by
    rw [prim, intervalIntegral.integral_same]
    exact G.zero_mem
  have hu : M.u 0 = 0 := hunique (M.rawGraph 0 ⟨le_rfl,hT⟩) hz
  simp [M.equation 0 ⟨le_rfl,hT⟩, hu]
theorem motion_unique {K₀ : Submodule ℂ H} [K₀.HasOrthogonalProjection]
    {G : Submodule ℂ (H × H)} {T ω : ℝ}
    (hdiss : ∀ {x y : H}, (x,y) ∈ G → (inner ℂ x y).re ≤ ω * ‖x‖^2)
    (hunique : ∀ {a b c : H}, (a,b) ∈ G → (a,c) ∈ G → b = c)
    {x : H} (M N : RawMotion K₀ G T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    M.w t = N.w t := by
  let z := fun s => prim M.w s - prim N.w s
  have hp : ∀ t ∈ Icc 0 T, z t = 0 := by
    intro v hv
    have hh := norm_energy K₀ G hdiss z
      (fun s hs => ((prim_der M.continuous_w s).sub
        (prim_der N.continuous_w s)).continuousAt.continuousWithinAt)
      (fun s hs => K₀.sub_mem (M.primK s ⟨hs.1.le,hs.2.le.trans hv.2⟩)
        (N.primK s ⟨hs.1.le,hs.2.le.trans hv.2⟩))
      (fun s hs => ?_) hv.1
    · have hz : z 0 = 0 := by simp [z, prim]
      simpa [hz] using hh
    · have hss : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans hv.2⟩
      refine ⟨M.u s - N.u s, G.sub_mem (M.rawGraph s hss) (N.rawGraph s hss), ?_⟩
      have hde := (prim_der M.continuous_w s).sub (prim_der N.continuous_w s)
      have he : M.w s - N.w s = K₀.starProjection (M.u s - N.u s) := by
        rw [M.equation s hss, N.equation s hss, map_sub]
        abel
      rwa [he] at hde
  let hd := (prim_der M.continuous_w t).sub (prim_der N.continuous_w t)
  have hh : HasDerivWithinAt z (M.w t - N.w t) (Icc 0 T) t := hd.hasDerivWithinAt
  have hTsplit : T = 0 ∨ 0 < T := eq_or_lt_of_le (ht.1.trans ht.2) |>.elim (fun h => Or.inl h.symm) Or.inr
  obtain h0 | hT := hTsplit
  · subst T
    have hz : t = 0 := le_antisymm ht.2 ht.1
    subst t
    rw [motion_initial hunique le_rfl M, motion_initial hunique le_rfl N]
  · have hu : UniqueDiffWithinAt ℝ (Icc (0:ℝ) T) t := uniqueDiffOn_Icc hT _ ht
    have hc : HasDerivWithinAt z 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc (0:ℝ) T) (0:H)).congr (fun x hx => hp x hx) (hp t ht)
    exact sub_eq_zero.mp ((hh.derivWithin hu).symm.trans (hc.derivWithin hu))
theorem motion_growth {K₀ : Submodule ℂ H} [K₀.HasOrthogonalProjection]
    {G : Submodule ℂ (H × H)} {T ω : ℝ} (hT : 0 < T)
    (hdiss : ∀ {x y : H}, (x,y) ∈ G → (inner ℂ x y).re ≤ ω * ‖x‖^2)
    (hunique : ∀ {a b c : H}, (a,b) ∈ G → (a,c) ∈ G → b = c)
    {x : H} (M : RawMotion K₀ G T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖M.w t‖ ≤ Real.exp (ω*t) * ‖x‖ := by
  have hb : ∀ r ∈ Icc (0 : ℝ) T, r < T → ‖M.w r‖ ≤ Real.exp (ω*r) * ‖x‖ := by
    intro r hr hrt
    have he : ∀ h, 0 < h → h < T-r →
        ‖h⁻¹ • (prim M.w (r+h) - prim M.w r)‖ ≤
          Real.exp (ω*r) * ‖h⁻¹ • (prim M.w h - prim M.w 0)‖ := by
      intro h h0 h1
      let z := fun s => prim M.w (s+h) - prim M.w s
      have hrh : ∀ {s}, s ∈ Ioo (0 : ℝ) r → s+h ∈ Icc 0 T := by
        intro s hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hh := norm_energy K₀ G hdiss z
        (by
          have hc : Continuous (prim M.w) := continuous_iff_continuousAt.mpr
            fun s => (prim_der M.continuous_w s).continuousAt
          exact ((hc.comp (continuous_id.add continuous_const)).sub hc).continuousOn)
        (fun s hs => K₀.sub_mem (M.primK (s+h) (hrh hs))
          (M.primK s ⟨hs.1.le,hs.2.le.trans hr.2⟩))
        (fun s hs => ?_) hr.1
      · simp only [z, zero_add, sub_zero] at hh
        rw [norm_smul, norm_smul]
        nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (h⁻¹ : ℝ))]
      · have hs₀ : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans hr.2⟩
        refine ⟨M.u (s+h) - M.u s, G.sub_mem (M.rawGraph _ (hrh hs)) (M.rawGraph s hs₀), ?_⟩
        have hde := ((prim_der M.continuous_w (s+h)).scomp s
          ((hasDerivAt_id s).add_const h)).sub (prim_der M.continuous_w s)
        have he : M.w (s+h) - M.w s = K₀.starProjection (M.u (s+h) - M.u s) := by
          rw [M.equation _ (hrh hs), M.equation _ hs₀, map_sub]
          abel
        simpa [z, he] using hde
    have H1 := (prim_der M.continuous_w r).tendsto_slope_zero_right
    have H0 := (prim_der M.continuous_w 0).tendsto_slope_zero_right
    have hf : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ),
        ‖h⁻¹ • (prim M.w (r+h) - prim M.w r)‖ ≤ Real.exp (ω*r) *
          ‖h⁻¹ • (prim M.w h - prim M.w 0)‖ := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < T-r by linarith))] with h hh hh'
      exact he h hh hh'
    have x0 : M.w 0 = x := motion_initial hunique hT.le M
    have hlim := le_of_tendsto_of_tendsto H1.norm (H0.norm.const_mul (Real.exp (ω*r)))
    have hfin := hlim (by simpa only [zero_add] using hf)
    simpa only [x0] using hfin
  by_cases hlt : t < T
  · exact hb t ht hlt
  · have h : t = T := le_antisymm ht.2 (le_of_not_gt hlt)
    subst t
    let F := 𝓝[<] T
    have hLt : Tendsto (fun r => ‖M.w r‖) F (𝓝 ‖M.w T‖) :=
      M.continuous_w.continuousAt.norm.continuousWithinAt
    have hRt : Tendsto (fun r => Real.exp (ω*r) * ‖x‖) F
        (𝓝 (Real.exp (ω*T) * ‖x‖)) := (by fun_prop :
          Continuous (fun r => Real.exp (ω*r) * ‖x‖)).continuousAt.continuousWithinAt
    apply le_of_tendsto_of_tendsto hLt hRt
    filter_upwards [self_mem_nhdsWithin (s := Iio T),
      nhdsWithin_le_nhds (Ioi_mem_nhds hT)] with r hr hr'
    exact hb r ⟨le_of_lt hr', hr.le⟩ hr
section MotionOps
variable {K₀ : Submodule ℂ H} [K₀.HasOrthogonalProjection]
variable {G : Submodule ℂ (H × H)} {T : ℝ}
noncomputable def motionAdd {x y : H} (M : RawMotion K₀ G T x) (N : RawMotion K₀ G T y) :
    RawMotion K₀ G T (x+y) := by
  have hprim : ∀ t, prim (fun s => M.w s + N.w s) t = prim M.w t + prim N.w t :=
    fun t => intervalIntegral.integral_add (M.continuous_w.intervalIntegrable _ _)
      (N.continuous_w.intervalIntegrable _ _)
  refine ⟨fun t => M.w t+N.w t, fun t => M.u t+N.u t, M.continuous_w.add N.continuous_w,
    fun t ht => K₀.add_mem (M.inK t ht) (N.inK t ht), ?_, ?_, ?_⟩
  · intro t ht; rw [hprim]; exact K₀.add_mem (M.primK t ht) (N.primK t ht)
  · intro t ht; rw [hprim]; exact G.add_mem (M.rawGraph t ht) (N.rawGraph t ht)
  · intro t ht; dsimp only; rw [M.equation t ht, N.equation t ht, map_add]; abel

noncomputable def motionSMul {x : H} (c : ℂ) (M : RawMotion K₀ G T x) :
    RawMotion K₀ G T (c • x) := by
  have hprim : ∀ t, prim (fun s => c • M.w s) t = c • prim M.w t :=
    fun t => intervalIntegral.integral_smul c _
  refine ⟨fun t => c • M.w t, fun t => c • M.u t, M.continuous_w.const_smul c,
    fun t ht => K₀.smul_mem c (M.inK t ht), ?_, ?_, ?_⟩
  · intro t ht; rw [hprim]; exact K₀.smul_mem c (M.primK t ht)
  · intro t ht; rw [hprim]; exact G.smul_mem c (M.rawGraph t ht)
  · intro t ht; dsimp only; rw [M.equation t ht, smul_add, map_smul]

noncomputable def motionRestrict {x : H} {T' : ℝ} (h : T' ≤ T) (M : RawMotion K₀ G T x) :
    RawMotion K₀ G T' x :=
  ⟨M.w, M.u, M.continuous_w,
    fun t ht => M.inK t ⟨ht.1,ht.2.trans h⟩,
    fun t ht => M.primK t ⟨ht.1,ht.2.trans h⟩,
    fun t ht => M.rawGraph t ⟨ht.1,ht.2.trans h⟩,
    fun t ht => M.equation t ⟨ht.1,ht.2.trans h⟩⟩

noncomputable def motionRestart {x : H} {a : ℝ} (ha : a ∈ Icc 0 T)
    (M : RawMotion K₀ G T x) : RawMotion K₀ G (T-a) (M.w a) := by
  have hsub : ∀ {t}, t ∈ Icc (0:ℝ) (T-a) → t+a ∈ Icc 0 T :=
    fun ht => ⟨by linarith [ht.1,ha.1], by linarith [ht.2]⟩
  refine ⟨fun t => M.w (t+a), fun t => M.u (t+a) - M.u a,
    M.continuous_w.comp (continuous_id.add continuous_const),
    fun t ht => M.inK (t+a) (hsub ht), ?_, ?_, ?_⟩
  · intro t ht; rw [prim_restart M.continuous_w]; exact K₀.sub_mem (M.primK _ (hsub ht)) (M.primK a ha)
  · intro t ht; rw [prim_restart M.continuous_w]; exact G.sub_mem (M.rawGraph _ (hsub ht)) (M.rawGraph a ha)
  · intro t ht; dsimp only; rw [M.equation _ (hsub ht), M.equation _ ha, map_sub]; abel
end MotionOps
section Chosen
variable {K₀ : Submodule ℂ H} [K₀.HasOrthogonalProjection]
variable {G : Submodule ℂ (H × H)} {T ω : ℝ}
variable (hunique : ∀ {a b c : H}, (a,b) ∈ G → (a,c) ∈ G → b = c)
variable (hdiss : ∀ {x y : H}, (x,y) ∈ G → (inner ℂ x y).re ≤ ω * ‖x‖^2)
variable (M : ∀ x : K₀, RawMotion K₀ G T x)

noncomputable def chosenS₀ {t : ℝ} (ht : t ∈ Icc 0 T) : K₀ →ₗ[ℂ] K₀ where
  toFun x := ⟨(M x).w t, (M x).inK t ht⟩
  map_add' x y := Subtype.ext (motion_unique hdiss hunique (M (x+y)) (motionAdd (M x) (M y)) ht)
  map_smul' c x := Subtype.ext (motion_unique hdiss hunique (M (c • x)) (motionSMul c (M x)) ht)

noncomputable def chosenS (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : K₀ →L[ℂ] K₀ :=
  (chosenS₀ hunique hdiss M ht).mkContinuous (Real.exp (ω*t))
    (fun x => motion_growth hT hdiss hunique (M x) ht)

noncomputable def chosenJ₀ {t : ℝ} (ht : t ∈ Icc 0 T) : K₀ →ₗ[ℂ] H where
  toFun x := prim (M x).w t
  map_add' x y := by
    change prim (M (x+y)).w t = prim (M x).w t + prim (M y).w t
    unfold prim
    rw [← intervalIntegral.integral_add ((M x).continuous_w.intervalIntegrable _ _)
      ((M y).continuous_w.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact motion_unique hdiss hunique (M (x+y)) (motionAdd (M x) (M y))
      ⟨hs.1, hs.2.trans ht.2⟩
  map_smul' c x := by
    change prim (M (c • x)).w t = c • prim (M x).w t
    unfold prim
    rw [← intervalIntegral.integral_smul c (M x).w]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact motion_unique hdiss hunique (M (c • x)) (motionSMul c (M x))
      ⟨hs.1, hs.2.trans ht.2⟩

noncomputable def chosenJ (hT : 0 < T) {t : ℝ} (ht : t ∈ Icc 0 T) : K₀ →L[ℂ] H :=
  (chosenJ₀ hunique hdiss M ht).mkContinuous (Real.exp (|ω| * T) * t) (by
    intro x
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (C := Real.exp (|ω| * T) * ‖x‖) (f := (M x).w) (by
        intro q hq
        rw [uIoc_of_le ht.1] at hq
        have hqT := hq.2.trans ht.2
        refine (motion_growth hT hdiss hunique (M x) ⟨hq.1.le,hqT⟩).trans ?_
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self ω) hq.1.le).trans
          (mul_le_mul_of_nonneg_left hqT (abs_nonneg ω))))
    rw [sub_zero, abs_of_nonneg ht.1] at hb
    exact hb.trans_eq (by ring))

noncomputable def chosenB₀ {t : ℝ} (ht : t ∈ Icc 0 T) : K₀ →ₗ[ℂ] H where
  toFun x := (M x).u t
  map_add' x y := by
    have h := G.add_mem ((M x).rawGraph t ht) ((M y).rawGraph t ht)
    have hj := (chosenJ₀ hunique hdiss M ht).map_add x y
    change (prim (M x).w t + prim (M y).w t, (M x).u t + (M y).u t) ∈ G at h
    change prim (M (x+y)).w t = prim (M x).w t + prim (M y).w t at hj
    rw [← hj] at h
    exact hunique ((M (x+y)).rawGraph t ht) h
  map_smul' c x := by
    have h := G.smul_mem c ((M x).rawGraph t ht)
    have hj := (chosenJ₀ hunique hdiss M ht).map_smul c x
    change (c • prim (M x).w t, c • (M x).u t) ∈ G at h
    change prim (M (c • x)).w t = c • prim (M x).w t at hj
    rw [← hj] at h
    exact hunique ((M (c • x)).rawGraph t ht) h

noncomputable def chosenB (hT : 0 < T) [CompleteSpace K₀]
    (hG : IsClosed (G : Set (H × H))) {t : ℝ} (ht : t ∈ Icc 0 T) : K₀ →L[ℂ] H := by
  apply ContinuousLinearMap.ofIsClosedGraph (g := chosenB₀ hunique hdiss M ht)
  let F : K₀ × H → H × H := fun p => (chosenJ hunique hdiss M hT ht p.1, p.2)
  have hc : Continuous F := ((chosenJ hunique hdiss M hT ht).continuous.comp
    continuous_fst).prodMk continuous_snd
  convert hG.preimage hc using 1
  ext p
  rw [SetLike.mem_coe, LinearMap.mem_graph_iff, eq_comm]
  change (chosenB₀ hunique hdiss M ht p.1 = p.2) ↔ (prim (M p.1).w t,p.2) ∈ G
  exact ⟨fun h => h ▸ (M p.1).rawGraph t ht,
    fun h => hunique ((M p.1).rawGraph t ht) h⟩

include hunique hdiss in
theorem chosen_restart {a h : ℝ} (ha : a ∈ Icc 0 T) (hh : h ∈ Icc 0 (T-a)) (x : K₀) :
    (M x).u (h+a) - (M x).u a = (M ⟨(M x).w a, (M x).inK a ha⟩).u h := by
  let v : K₀ := ⟨(M x).w a, (M x).inK a ha⟩
  let R := motionRestart ha (M x)
  let N := motionRestrict (show T-a ≤ T by linarith [ha.1]) (M v)
  have he : prim R.w h = prim N.w h := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hh.1] at hs
    exact motion_unique hdiss hunique R N ⟨hs.1,hs.2.trans hh.2⟩
  have hr := R.rawGraph h hh
  rw [he] at hr
  exact hunique hr (N.rawGraph h hh)
end Chosen
theorem finite_laplace_graph {K₀ : Submodule ℂ H} [K₀.HasOrthogonalProjection]
    {G : Submodule ℂ (H × H)} (hG : IsClosed (G : Set (H × H)))
    {T : ℝ} {d : ℝ} (hd : d ∈ Ioc 0 T) {x : H} (M : RawMotion K₀ G T x)
    (hBd : ∃ C, ∀ t ∈ Icc 0 d, ‖M.u t‖ ≤ C) (lam : ℝ) :
    ∃ a ∈ K₀, ∃ y, (a,y) ∈ G ∧ lam • a - K₀.starProjection y =
      x - Real.exp (-lam*d) • M.w d := by
  obtain ⟨C,hC⟩ := hBd
  let Q := K₀.starProjection
  let e := fun t : ℝ => Real.exp (-lam*t)
  let J := prim M.w
  let f := fun t => (e t • J t, e t • (M.w t-x))
  have hwe : Continuous e := by fun_prop
  have hJ : Continuous J := continuous_iff_continuousAt.mpr
    fun t => (prim_der M.continuous_w t).continuousAt
  have hf : Continuous f :=
    (hwe.smul hJ).prodMk (hwe.smul (M.continuous_w.sub continuous_const))
  have hB : ∀ t ∈ Ioc 0 d, ∃ y, ‖y‖ ≤ Real.exp (|lam| * d) * max C 0 ∧
      ((f t).1,y) ∈ G ∧ Q y = (f t).2 := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.trans hd.2⟩
    refine ⟨e t • M.u t, ?_, (G.restrictScalars ℝ).smul_mem (e t) (M.rawGraph t htT), ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul ?_ ((hC t ⟨ht.1.le,ht.2⟩).trans (le_max_left _ _))
        (norm_nonneg _) (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
        (neg_le_abs lam) ht.1.le).trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)))
    · have he : Q (M.u t) = M.w t-x := by
        change K₀.starProjection (M.u t) = M.w t - x
        rw [M.equation t htT]
        abel
      exact ((Q.restrictScalars ℝ).map_smul (e t) (M.u t)).trans (congrArg (e t • ·) he)
  obtain ⟨y, hy, hQ⟩ := projectedGraph_integral G hG Q _ d hd.1 f hf.continuousOn hB
  let A := ∫ t in (0:ℝ)..d, e t • J t
  let U := ∫ t in (0:ℝ)..d, e t • M.w t
  have hfi : IntervalIntegrable f volume 0 d := hf.intervalIntegrable 0 d
  have hA : (∫ t in (0:ℝ)..d, f t).1 = A := by
    exact ((ContinuousLinearMap.fst ℂ H H).intervalIntegral_comp_comm hfi).symm
  have hF : Q y = U - (∫ t in (0:ℝ)..d, e t) • x := by
    rw [hQ]
    change (ContinuousLinearMap.snd ℂ H H) (∫ t in (0:ℝ)..d, f t) = _
    rw [← (ContinuousLinearMap.snd ℂ H H).intervalIntegral_comp_comm hfi]
    change (∫ t in (0:ℝ)..d, e t • (M.w t - x)) = _
    simp_rw [smul_sub]
    rw [intervalIntegral.integral_sub ((hwe.smul M.continuous_w).intervalIntegrable _ _)
      ((hwe.smul continuous_const).intervalIntegrable _ _), intervalIntegral.integral_smul_const]
  have he' (t : ℝ) : HasDerivAt e ((-lam)*e t) t := by
    simpa [e, mul_comm] using (((hasDerivAt_id t).const_mul (-lam)).exp)
  have hei : lam * (∫ t in (0:ℝ)..d, e t) = e 0-e d := by
    have hde : (∫ t in (0:ℝ)..d, (-lam)*e t) = e d-e 0 :=
      intervalIntegral.integral_deriv_eq_sub' e (funext fun t => (he' t).deriv)
        (fun t _ => (he' t).differentiableAt)
        ((continuous_const.mul hwe).continuousOn)
    rw [intervalIntegral.integral_const_mul] at hde
    linarith
  have hIBP : U = e d • J d + lam • A := by
    have hp (t : ℝ) : HasDerivAt (fun t => e t • J t)
        (e t • M.w t - lam • (e t • J t)) t := by
      convert (he' t).smul (prim_der M.continuous_w t) using 1
      rw [sub_eq_add_neg, smul_smul, neg_mul, neg_smul]
    have hfi' : Continuous (fun t => e t • M.w t - lam • (e t • J t)) :=
      ((hwe.smul M.continuous_w).sub ((hwe.smul hJ).const_smul lam))
    have heq := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := d) (fun t => e t • J t)
      (funext fun t => (hp t).deriv) (fun t _ => (hp t).differentiableAt)
      hfi'.continuousOn
    rw [intervalIntegral.integral_sub ((hwe.smul M.continuous_w).intervalIntegrable _ _)
      (((hwe.smul hJ).const_smul lam).intervalIntegrable _ _), intervalIntegral.integral_smul] at heq
    change U - lam • A = e d • J d - e 0 • J 0 at heq
    have hz : J 0 = 0 := by simp [J, prim]
    rw [hz, smul_zero, sub_zero] at heq
    exact eq_add_of_sub_eq heq
  have hUk : U ∈ K₀ := by
    apply (K₀.starProjection_eq_self_iff).mp
    change (Q.restrictScalars ℝ) (∫ t in (0:ℝ)..d, e t • M.w t) = U
    rw [← (Q.restrictScalars ℝ).intervalIntegral_comp_comm
      ((hwe.smul M.continuous_w).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hd.1.le] at ht
    change (Q.restrictScalars ℝ) (e t • M.w t) = e t • M.w t
    rw [show (Q.restrictScalars ℝ) (e t • M.w t) = e t • Q (M.w t) from
      (Q.restrictScalars ℝ).map_smul (e t) (M.w t)]
    congr 1
    exact K₀.starProjection_eq_self_iff.mpr (M.inK t ⟨ht.1,ht.2.trans hd.2⟩)
  let z := e d • M.u d + lam • y
  refine ⟨U,hUk,z,?_,?_⟩
  · rw [hIBP, ← hA]
    exact (G.restrictScalars ℝ).add_mem
      ((G.restrictScalars ℝ).smul_mem (e d) (M.rawGraph d ⟨hd.1.le,hd.2⟩))
      ((G.restrictScalars ℝ).smul_mem lam hy)
  · have hQd : Q (M.u d) = M.w d - x := by
      change K₀.starProjection (M.u d) = _
      rw [M.equation d ⟨hd.1.le,hd.2⟩]; abel
    change lam • U - Q z = _
    rw [show Q z = e d • Q (M.u d) + lam • Q y from by
      change (Q.restrictScalars ℝ) (_ + _) = _
      rw [map_add, map_smul, map_smul]; rfl, hQd, hF, smul_sub, smul_sub, smul_smul, hei,
      sub_smul, show e 0 = 1 by simp [e], one_smul]
    change lam • U - (e d • M.w d - e d • x + (lam • U - (x - e d • x))) =
      x - e d • M.w d
    abel
theorem raw_R1_core (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection] [CompleteSpace K₀]
    (G : Submodule ℂ (H × H)) (hG : IsClosed (G : Set (H × H)))
    (hunique : ∀ {a b c : H}, (a,b) ∈ G → (a,c) ∈ G → b = c)
    {T ω : ℝ} (hT : 0 < T)
    (hdiss : ∀ {x y : H}, (x,y) ∈ G → (inner ℂ x y).re ≤ ω * ‖x‖^2)
    (M : ∀ x : K₀, RawMotion K₀ G T x) {lam : ℝ} (hlam : ω < lam) (z : K₀) :
    ∃ a ∈ K₀, ∃ y, (a,y) ∈ G ∧ lam • a - K₀.starProjection y = (z : H) := by
  let B : ℝ → K₀ →L[ℂ] H :=
    fun t => if ht : t ∈ Icc 0 T then chosenB hunique hdiss M hT hG ht else 0
  let S : ℝ → K₀ → K₀ :=
    fun t x => if ht : t ∈ Icc 0 T then ⟨(M x).w t,(M x).inK t ht⟩ else 0
  have hB (t : ℝ) (ht : t ∈ Icc 0 T) (x : K₀) : B t x = (M x).u t := by
    simp only [B, dif_pos ht]
    rfl
  have hS (t : ℝ) (ht : t ∈ Icc 0 T) (x : K₀) :
      S t x = ⟨(M x).w t,(M x).inK t ht⟩ := dif_pos ht
  have hBsplit a h (ha : 0 ≤ a) (hh : 0 ≤ h) (hah : a+h ≤ T) (x : K₀) :
      B h x = B (a+h) x - B a (S h x) := by
    have ha' : a ∈ Icc 0 T := ⟨ha, by linarith⟩
    have hh' : h ∈ Icc 0 T := ⟨hh, by linarith⟩
    have hah' : a+h ∈ Icc 0 T := ⟨by linarith, hah⟩
    rw [hB _ hh', hB _ hah', hB _ ha', hS _ hh']
    rw [← chosen_restart hunique hdiss M hh' ⟨ha,by linarith⟩ x]
    abel
  have hbound h (hh : h ∈ Icc 0 T) (x : K₀) :
      ‖S h x‖ ≤ Real.exp (|ω| * T) * ‖x‖ := by
    rw [hS _ hh]
    exact (motion_growth hT hdiss hunique (M x) hh).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_abs_self ω) hh.1).trans
          (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _)))) (norm_nonneg _))
  obtain ⟨d, hd, R, hR, hloc⟩ := raw_localBound G hG hunique hT
    (fun t x => prim (M x).w t) S B
    (fun x t _ => (prim_der (M x).continuous_w t).continuousAt.continuousWithinAt)
    (fun t ht x => by rw [hB _ ht]; exact (M x).rawGraph t ht)
    hBsplit (Real.exp_pos _).le hbound
  have hdT : d ∈ Icc 0 T := ⟨hd.1.le, hd.2⟩
  let E : K₀ →L[ℂ] K₀ := (Real.exp (-lam*d) : ℂ) • chosenS hunique hdiss M hT hdT
  have hExp (x : K₀) : (E x : H) = Real.exp (-lam*d) • (M x).w d := rfl
  have hEnorm : ‖E‖ < 1 := by
    calc
      ‖E‖ ≤ Real.exp ((ω-lam)*d) := by
        apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
        intro x
        change ‖(E x : H)‖ ≤ _
        rw [hExp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        have hZ := motion_growth hT hdiss hunique (M x) hdT
        have hY := mul_le_mul_of_nonneg_left hZ (Real.exp_pos (-lam*d)).le
        rw [← mul_assoc, ← Real.exp_add, show -lam*d + ω*d = (ω-lam)*d by ring] at hY
        exact hY
      _ < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hlam) hd.1)
  let v := Units.oneSub E hEnorm
  let x := ((v⁻¹ : (K₀ →L[ℂ] K₀)ˣ) : K₀ →L[ℂ] K₀) z
  have hsolve : x - E x = z := by
    have h := congrArg (fun F : K₀ →L[ℂ] K₀ => F z) v.mul_inv
    change (v.val * (↑v⁻¹ : K₀ →L[ℂ] K₀)) z = (1 : K₀ →L[ℂ] K₀) z at h
    rw [ContinuousLinearMap.mul_apply, Units.val_oneSub] at h
    exact h
  obtain ⟨a,ha,y,hgy,hxy⟩ := finite_laplace_graph hG hd (M x)
    ⟨R * ‖x‖, fun t ht => by
      have htT : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans hd.2⟩
      rw [← hB _ htT]
      exact hloc t ht x⟩ lam
  refine ⟨a,ha,y,hgy,hxy.trans ?_⟩
  have hh := congrArg (fun x : K₀ => (x : H)) hsolve
  change (x:H) - (E x:H) = (z:H) at hh
  rwa [hExp] at hh
/-- Theorem 1, (R.1), necessity on the actual hidden subspace and original ambient domain. -/
theorem theorem1_raw_range_necessity (K₀ : Submodule ℂ H) [K₀.HasOrthogonalProjection]
    (hK : IsClosed (K₀ : Set H)) (L : H →ₗ.[ℂ] H)
    (hL : IsClosed (L.graph : Set (H × H)))
    {T ω : ℝ} (hT : 0 < T)
    (hdiss : ∀ y : L.domain, (inner ℂ (y : H) (L y)).re ≤ ω * ‖(y : H)‖^2)
    (hex : ∀ x : K₀, ∃ w : ℝ → H, ContinuousOn w (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, w t ∈ K₀ ∧ ∃ u : L.domain,
        (u : H) = prim w t ∧ w t = (x : H) + K₀.starProjection (L u))
    {lam : ℝ} (hlam : ω < lam) (z : K₀) :
    ∃ a : L.domain, (a : H) ∈ K₀ ∧
      lam • (a : H) - K₀.starProjection (L a) = (z : H) := by
  classical
  letI : CompleteSpace K₀ := hK.completeSpace_coe
  have huniq : ∀ {a b c : H}, (a,b) ∈ L.graph → (a,c) ∈ L.graph → b = c := by
    intro a b c hb hc
    obtain ⟨u, hu, hbu⟩ := L.mem_graph_iff.mp hb
    obtain ⟨v, hv, hcv⟩ := L.mem_graph_iff.mp hc
    have huv : u = v := Subtype.ext (hu.trans hv.symm)
    exact hbu.symm.trans (huv ▸ hcv)
  have hdG : ∀ {a b : H}, (a,b) ∈ L.graph → (inner ℂ a b).re ≤ ω * ‖a‖^2 := by
    intro a b h
    obtain ⟨u, hu, hb⟩ := L.mem_graph_iff.mp h
    simpa only [hu,hb] using hdiss u
  let M : ∀ x : K₀, RawMotion K₀ L.graph T x := fun x => by
    let w := (hex x).choose
    have hw := (hex x).choose_spec.1
    have hwsol := (hex x).choose_spec.2
    let W := fun t => w (projIcc 0 T hT.le t)
    have hW : Continuous W := hw.restrict.comp continuous_projIcc
    have heq (t : ℝ) (ht : t ∈ Icc 0 T) : W t = w t :=
      congrArg (fun s : Icc (0:ℝ) T => w s.1) (projIcc_of_mem hT.le ht)
    have hJ (t : ℝ) (ht : t ∈ Icc 0 T) : prim W t = prim w t := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact heq s ⟨hs.1,hs.2.trans ht.2⟩
    let v (t : ℝ) (ht : t ∈ Icc 0 T) := (hwsol t ht).2.choose
    let u (t : ℝ) := if ht : t ∈ Icc 0 T then L (v t ht) else 0
    refine ⟨W,u,hW,fun t ht => (heq t ht).symm ▸ (hwsol t ht).1,?_,?_,?_⟩
    · intro t ht
      apply K₀.starProjection_eq_self_iff.mp
      unfold prim
      rw [← K₀.starProjection.intervalIntegral_comp_comm (hW.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hh : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      exact K₀.starProjection_eq_self_iff.mpr ((heq s hh).symm ▸ (hwsol s hh).1)
    · intro t ht
      rw [hJ t ht, show u t = L (v t ht) from dif_pos ht, ← (hwsol t ht).2.choose_spec.1]
      exact L.mem_graph (v t ht)
    · intro t ht
      rw [heq t ht, show u t = L (v t ht) from dif_pos ht]
      exact (hwsol t ht).2.choose_spec.2
  obtain ⟨a, ha, y, hgy, haf⟩ := raw_R1_core K₀ L.graph hL huniq hT hdG M hlam z
  obtain ⟨u, hu, hy⟩ := L.mem_graph_iff.mp hgy
  exact ⟨u,by simpa only [hu] using ha,by simpa only [hu,hy] using haf⟩

end MZRaw
