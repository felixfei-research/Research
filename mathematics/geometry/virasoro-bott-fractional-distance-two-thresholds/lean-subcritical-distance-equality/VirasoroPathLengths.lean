import VirasoroRightTranslation
import VirasoroCollapse

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology

structure BaseLeg where
  duration : ℝ
  duration_pos : 0 < duration
  lift : ℝ → SmoothLift
  phiT : ℝ → ℝ → ℝ
  ellT : ℝ → ℝ → ℝ
  ellX : ℝ → ℝ → ℝ
  phi_cont : ContinuousOn (fun p : ℝ × ℝ => (lift p.1).f p.2)
    (Icc 0 duration ×ˢ (univ : Set ℝ))
  ell_cont : ContinuousOn (fun p : ℝ × ℝ => (lift p.1).ell p.2)
    (Icc 0 duration ×ˢ (univ : Set ℝ))
  phiT_cont : ContinuousOn (fun p : ℝ × ℝ => phiT p.1 p.2)
    (Icc 0 duration ×ˢ (univ : Set ℝ))
  ellT_cont : ContinuousOn (fun p : ℝ × ℝ => ellT p.1 p.2)
    (Icc 0 duration ×ˢ (univ : Set ℝ))
  ellX_cont : ContinuousOn (fun p : ℝ × ℝ => ellX p.1 p.2)
    (Icc 0 duration ×ˢ (univ : Set ℝ))
  ellT_periodic : ∀ t ∈ Icc 0 duration, Periodic (ellT t) turn
  ellX_exact : ∀ t ∈ Icc 0 duration, ∀ x, HasDerivAt (lift t).ell (ellX t x) x
  phiT_exact : ∀ t ∈ Ioo 0 duration, ∀ x,
    HasDerivAt (fun r => (lift r).f x) (phiT t x) t
  ellT_exact : ∀ t ∈ Ioo 0 duration, ∀ x,
    HasDerivAt (fun r => (lift r).ell x) (ellT t x) t

def BaseLeg.euler (p : BaseLeg) (t x : ℝ) : ℂ :=
  (p.phiT t ((p.lift t).inv x) : ℝ)

def BaseLeg.drift (p : BaseLeg) (t : ℝ) := centerDrift (p.ellT t) (p.ellX t)

def BaseLeg.baseSpeed (p : BaseLeg) (s t : ℝ) : ℝ≥0∞ :=
  let E := VirasoroCollapse.normSq s (p.euler t)
  if E = ∞ then ∞ else ENNReal.ofReal (Real.sqrt E.toReal)

def BaseLeg.length (p : BaseLeg) (s : ℝ) := ∫⁻ t in Icc 0 p.duration, p.baseSpeed s t

def BaseLeg.globallyIntegrable (p : BaseLeg) (f : ℝ → ℝ) :=
  IntervalIntegrable f volume 0 p.duration

lemma continuousOn_circle_integral {a : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 a ×ˢ (univ : Set ℝ))) :
    ContinuousOn (fun t => ∫ x in (0:ℝ)..turn, f t x) (Icc 0 a) := by
  have hturn : 0 ≤ turn := by unfold turn; positivity
  have U : uIoc (0:ℝ) turn ⊆ Icc 0 turn := by
    rw [uIoc_of_le hturn]
    exact Ioc_subset_Icc_self
  have hCompact : IsCompact (Icc 0 a ×ˢ Icc 0 turn) := isCompact_Icc.prod isCompact_Icc
  have hnorm := (hCompact.image_of_continuousOn (hf.mono
    (prod_mono subset_rfl (subset_univ _))).norm)
  obtain ⟨C,hC⟩ := hnorm.bddAbove
  have Hc (t) (ht : t ∈ Icc 0 a) : Continuous (f t) := by
    apply continuousOn_univ.mp
    exact hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht,mem_univ _⟩)
  intro t ht
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with r hr using (Hc r hr).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    refine Filter.Eventually.of_forall (fun x hx => hC ?_)
    exact ⟨(r,x),show (r,x) ∈ Icc (0:ℝ) a ×ˢ Icc (0:ℝ) turn from ⟨hr,U hx⟩,rfl⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun x _ =>
      (hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr => (show (r,x) ∈ Icc (0:ℝ) a ×ˢ (univ : Set ℝ) from ⟨hr,mem_univ x⟩))) t ht)

theorem BaseLeg.drift_cont (p : BaseLeg) : ContinuousOn p.drift (Icc 0 p.duration) := by
  apply continuousOn_const.mul
  exact continuousOn_circle_integral (p.ellT_cont.mul p.ellX_cont)

structure CentralLeg where
  base : BaseLeg
  A : ℝ → ℝ
  At : ℝ → ℝ
  center_cont : ContinuousOn A (Icc 0 base.duration)
  center_deriv_cont : ContinuousOn At (Icc 0 base.duration)
  center_deriv : ∀ t ∈ Ioo 0 base.duration, HasDerivAt A (At t) t

def CentralLeg.speed (p : CentralLeg) (s t : ℝ) : ℝ≥0∞ :=
  let E := VirasoroCollapse.normSq s (p.base.euler t)
  if E = ∞ then ∞ else ENNReal.ofReal (Real.sqrt (E.toReal+(p.At t-p.base.drift t)^2))

def CentralLeg.length (p : CentralLeg) (s : ℝ) := ∫⁻ t in Icc 0 p.base.duration, p.speed s t

theorem CentralLeg.projection_le (p : CentralLeg) (s : ℝ) : p.base.length s ≤ p.length s := by
  apply lintegral_mono
  intro t
  by_cases H : VirasoroCollapse.normSq s (p.base.euler t) = ∞
  · simp [BaseLeg.baseSpeed,CentralLeg.speed,H]
  · simp only [BaseLeg.baseSpeed,CentralLeg.speed,H,if_false]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

def BaseLeg.horizontal (p : BaseLeg) (A₀ : ℝ) : CentralLeg where
  base := p
  A := fun t => A₀ + ∫ x in (0:ℝ)..t, p.drift x
  At := p.drift
  center_cont := by
    apply continuousOn_const.add
    have H : IntegrableOn p.drift (uIcc 0 p.duration) volume := by
      rw [uIcc_of_le p.duration_pos.le]
      exact p.drift_cont.integrableOn_Icc
    simpa only [uIcc_of_le p.duration_pos.le] using
      intervalIntegral.continuousOn_primitive_interval H
  center_deriv_cont := p.drift_cont
  center_deriv t ht := by
    apply HasDerivAt.const_add
    have hc : ContinuousAt p.drift t :=
      (p.drift_cont t ⟨ht.1.le,ht.2.le⟩).continuousAt
        (Icc_mem_nhds ht.1 ht.2)
    have hi : IntervalIntegrable p.drift volume 0 t :=
      (p.drift_cont.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (p.drift_cont.mono Ioo_subset_Icc_self) _ ht) hc

theorem BaseLeg.horizontal_sameLength (p : BaseLeg) (A₀ s : ℝ) :
    (p.horizontal A₀).length s = p.length s := by
  unfold CentralLeg.length BaseLeg.length
  congr 1
  funext t
  simp [CentralLeg.speed,BaseLeg.baseSpeed,BaseLeg.horizontal]

#print axioms BaseLeg.horizontal_sameLength
#print axioms CentralLeg.projection_le
end VirasoroDistance
end

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology

theorem SmoothLift.ext_f {g ψ : SmoothLift} (h : g.f = ψ.f) : g = ψ := by
  have H : g.inv = ψ.inv := by
    funext x
    have E := g.rightInv x
    rw [h] at E
    calc
      g.inv x = ψ.inv (ψ.f (g.inv x)) := (ψ.leftInv _).symm
      _ = ψ.inv x := congrArg ψ.inv E
  cases g
  cases ψ
  congr

def SmoothLift.idLift : SmoothLift where
  f := id
  inv := id
  leftInv _ := rfl
  rightInv _ := rfl
  smooth := contDiff_id
  smoothInv := contDiff_id
  jacPos x := by rw [deriv_id]; norm_num
  equivariant _ := rfl

theorem SmoothLift.id_rightComp (ψ : SmoothLift) : idLift.rightComp ψ = ψ :=
  SmoothLift.ext_f rfl

theorem SmoothLift.id_bott (ψ : SmoothLift) : bottCocycle idLift ψ = 0 := by
  unfold bottCocycle SmoothLift.ell SmoothLift.idLift
  simp

def BaseLeg.compRight (p : BaseLeg) (ψ : SmoothLift) : BaseLeg where
  duration := p.duration
  duration_pos := p.duration_pos
  lift t := (p.lift t).rightComp ψ
  phiT t x := p.phiT t (ψ.f x)
  ellT t x := p.ellT t (ψ.f x)
  ellX t x := p.ellX t (ψ.f x)*deriv ψ.f x + deriv ψ.ell x
  phi_cont := p.phi_cont.comp
    (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
    (fun ⟨t,x⟩ ht => ⟨ht.1,mem_univ _⟩)
  ell_cont := by
    simp_rw [SmoothLift.rightComp_ell]
    have F : ContinuousOn (fun h : ℝ × ℝ => (p.lift h.1).ell (ψ.f h.2)) (Icc 0 p.duration ×ˢ univ) :=
      p.ell_cont.comp (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
        (fun ⟨t,x⟩ ht => ⟨ht.1,mem_univ _⟩)
    exact F.add (ψ.ell_smooth.continuous.comp continuous_snd).continuousOn
  phiT_cont := p.phiT_cont.comp
    (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
    (fun ⟨t,x⟩ ht => ⟨ht.1,mem_univ _⟩)
  ellT_cont := p.ellT_cont.comp
    (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
    (fun ⟨t,x⟩ ht => ⟨ht.1,mem_univ _⟩)
  ellX_cont := by
    have F : ContinuousOn (fun q : ℝ × ℝ => p.ellX q.1 (ψ.f q.2)) (Icc 0 p.duration ×ˢ univ) := p.ellX_cont.comp
      (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
      (fun ⟨t,x⟩ ht => ⟨ht.1,mem_univ _⟩)
    exact (F.mul (ψ.jac_cont.comp continuous_snd).continuousOn).add
      ((ψ.ell_smooth.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn
  ellT_periodic t ht x := by
    change p.ellT t (ψ.f (x+turn)) = p.ellT t (ψ.f x)
    rw [ψ.equivariant, p.ellT_periodic t ht (ψ.f x)]
  ellX_exact t ht x := by
    change HasDerivAt (fun y => ((p.lift t).rightComp ψ).ell y) _ x
    simp_rw [SmoothLift.rightComp_ell]
    exact ((p.ellX_exact t ht (ψ.f x)).comp x
      ((ψ.smooth.differentiable (by norm_num) x).hasDerivAt)).add
      ((ψ.ell_smooth.differentiable (by norm_num) x).hasDerivAt)
  phiT_exact t ht x := p.phiT_exact t ht (ψ.f x)
  ellT_exact t ht x := by
    simp_rw [SmoothLift.rightComp_ell]
    exact (p.ellT_exact t ht (ψ.f x)).add_const _

theorem BaseLeg.right_euler (p : BaseLeg) (ψ : SmoothLift) (t : ℝ) :
    (p.compRight ψ).euler t = p.euler t := by
  funext x
  change (p.phiT t (ψ.f (ψ.inv ((p.lift t).inv x))) : ℂ) = (p.phiT t ((p.lift t).inv x) : ℂ)
  rw [ψ.rightInv]

theorem BaseLeg.right_drift (p : BaseLeg) (ψ : SmoothLift) {t : ℝ} (ht : t ∈ Icc 0 p.duration) :
    (p.compRight ψ).drift t = p.drift t +
      (1/2:ℝ)*(∫ x in (0:ℝ)..turn, p.ellT t (ψ.f x)*deriv ψ.ell x) := by
  have HT : Continuous (p.ellT t) := by
    apply continuousOn_univ.mp
    exact p.ellT_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,mem_univ _⟩)
  have HX : Continuous (p.ellX t) := by
    apply continuousOn_univ.mp
    exact p.ellX_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht,mem_univ _⟩)
  have hP : Periodic (p.ellX t) turn := by
    intro x
    have F (z : ℝ) := p.ellX_exact t ht z
    have L := (F (x+turn)).comp x ((hasDerivAt_id x).add_const turn)
    have R : HasDerivAt (fun y => (p.lift t).ell (y+turn)) (p.ellX t x) x := by
      have E : (fun y => (p.lift t).ell (y+turn)) = (p.lift t).ell := funext ((p.lift t).ell_periodic)
      rw [E]
      exact F x
    simpa using L.unique R
  exact rightComp_centerDrift ψ _ _ HT HX (p.ellT_periodic t ht) hP

#print axioms BaseLeg.right_euler
#print axioms BaseLeg.right_drift
end VirasoroDistance
end

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology

def BaseLeg.rightCocycle (p : BaseLeg) (ψ : SmoothLift) (t : ℝ) :=
  bottCocycle (p.lift t) ψ

def BaseLeg.rightCocycleDeriv (p : BaseLeg) (ψ : SmoothLift) (t : ℝ) :=
  (1/2:ℝ)*(∫ x in (0:ℝ)..turn, p.ellT t (ψ.f x)*deriv ψ.ell x)

theorem BaseLeg.rightCocycle_cont (p : BaseLeg) (ψ : SmoothLift) :
    ContinuousOn (p.rightCocycle ψ) (Icc 0 p.duration) := by
  apply continuousOn_const.mul
  apply continuousOn_circle_integral
  have F : ContinuousOn (fun h : ℝ × ℝ => (p.lift h.1).ell (ψ.f h.2)) (Icc 0 p.duration ×ˢ univ) :=
    p.ell_cont.comp (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
      (fun ⟨t,x⟩ ht => ⟨ht.1,mem_univ _⟩)
  exact F.mul ((ψ.ell_smooth.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn

theorem BaseLeg.rightCocycleDeriv_cont (p : BaseLeg) (ψ : SmoothLift) :
    ContinuousOn (p.rightCocycleDeriv ψ) (Icc 0 p.duration) := by
  apply continuousOn_const.mul
  apply continuousOn_circle_integral
  have F : ContinuousOn (fun h : ℝ × ℝ => p.ellT h.1 (ψ.f h.2)) (Icc 0 p.duration ×ˢ univ) :=
    p.ellT_cont.comp (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
      (fun ⟨t,x⟩ ht => ⟨ht.1,mem_univ _⟩)
  exact F.mul ((ψ.ell_smooth.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn

theorem BaseLeg.rightCocycle_derivative (p : BaseLeg) (ψ : SmoothLift)
    {t : ℝ} (ht : t ∈ Ioo 0 p.duration) :
    HasDerivAt (p.rightCocycle ψ) (p.rightCocycleDeriv ψ t) t := by
  let F := fun r x => (p.lift r).ell (ψ.f x)*deriv ψ.ell x
  let D := fun r x => p.ellT r (ψ.f x)*deriv ψ.ell x
  let ε : ℝ := min t (p.duration-t)
  have hε : 0<ε := lt_min ht.1 (sub_pos.mpr ht.2)
  have ballSubset : Metric.ball t ε ⊆ Ioo 0 p.duration := by
    intro r hr
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hr
    have l : ε ≤ t := min_le_left _ _
    have u : ε ≤ p.duration-t := min_le_right _ _
    exact ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have Dc : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc 0 p.duration ×ˢ univ) := by
    have Q : ContinuousOn (fun q : ℝ × ℝ => p.ellT q.1 (ψ.f q.2)) (Icc 0 p.duration ×ˢ univ) :=
      p.ellT_cont.comp (continuous_fst.prodMk (ψ.smooth.continuous.comp continuous_snd)).continuousOn
        (fun ⟨r,x⟩ hr => ⟨hr.1,mem_univ _⟩)
    exact Q.mul ((ψ.ell_smooth.continuous_deriv (by norm_num)).comp continuous_snd).continuousOn
  have Dslice (r : ℝ) (hr : r ∈ Icc 0 p.duration) : Continuous (D r) :=
    continuousOn_univ.mp (Dc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨hr,mem_univ x⟩))
  have Fslice (r : ℝ) : Continuous (F r) :=
    (((p.lift r).ell_smooth.continuous).comp ψ.smooth.continuous).mul
      (ψ.ell_smooth.continuous_deriv (by norm_num))
  have hc : IsCompact (Icc (0:ℝ) p.duration ×ˢ Icc (0:ℝ) turn) := isCompact_Icc.prod isCompact_Icc
  have hnorm := hc.image_of_continuousOn ((Dc.mono (prod_mono subset_rfl (subset_univ _))).norm)
  obtain ⟨M,hM⟩ := hnorm.bddAbove
  have hturn : 0≤turn := by unfold turn; positivity
  have B (r : ℝ) (hr : r ∈ Metric.ball t ε) (x : ℝ) (hx : x ∈ uIoc 0 turn) : ‖D r x‖ ≤ M := by
    have H : (r,x) ∈ Icc (0:ℝ) p.duration ×ˢ Icc (0:ℝ) turn :=
      ⟨Ioo_subset_Icc_self (ballSubset hr),Ioc_subset_Icc_self (by simpa only [uIoc_of_le hturn] using hx)⟩
    exact hM ⟨(r,x),H,rfl⟩
  have HD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := turn) (F := F) (F' := D) (bound := fun _ => M) hε
    (Filter.Eventually.of_forall fun r => (Fslice r).aestronglyMeasurable)
    ((Fslice t).intervalIntegrable _ _)
    (Dslice t (Ioo_subset_Icc_self ht)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx r hr => B r hr x hx)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x _ r hr => (p.ellT_exact r (ballSubset hr) (ψ.f x)).mul_const _)).2
  exact HD.const_mul (1/2:ℝ)

def CentralLeg.compRight (p : CentralLeg) (ψ : SmoothLift) : CentralLeg where
  base := p.base.compRight ψ
  A t := p.A t + p.base.rightCocycle ψ t
  At t := p.At t + p.base.rightCocycleDeriv ψ t
  center_cont := p.center_cont.add (p.base.rightCocycle_cont ψ)
  center_deriv_cont := p.center_deriv_cont.add (p.base.rightCocycleDeriv_cont ψ)
  center_deriv t ht := (p.center_deriv t ht).add (p.base.rightCocycle_derivative ψ ht)

theorem CentralLeg.right_sameLength (p : CentralLeg) (ψ : SmoothLift) (s : ℝ) :
    (p.compRight ψ).length s = p.length s := by
  unfold CentralLeg.length
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  unfold CentralLeg.speed
  rw [show (p.compRight ψ).base.euler t = p.base.euler t from p.base.right_euler ψ t]
  have H := p.base.right_drift ψ ht
  have J : (p.compRight ψ).At t-(p.compRight ψ).base.drift t = p.At t-p.base.drift t := by
    change p.At t+p.base.rightCocycleDeriv ψ t - (p.base.compRight ψ).drift t = _
    rw [H]
    unfold BaseLeg.rightCocycleDeriv
    ring
  simp only [J]

#print axioms BaseLeg.rightCocycle_derivative
#print axioms CentralLeg.right_sameLength
end VirasoroDistance
end

noncomputable section
namespace VirasoroDistance
open Set Filter Function MeasureTheory
open scoped ENNReal Topology

lemma reverse_mem_Icc {T t : ℝ} (h : t ∈ Icc 0 T) : T-t ∈ Icc 0 T :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

lemma reverse_mem_Ioo {T t : ℝ} (h : t ∈ Ioo 0 T) : T-t ∈ Ioo 0 T :=
  ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

def BaseLeg.reverse (p : BaseLeg) : BaseLeg where
  duration := p.duration
  duration_pos := p.duration_pos
  lift t := p.lift (p.duration-t)
  phiT t x := -p.phiT (p.duration-t) x
  ellT t x := -p.ellT (p.duration-t) x
  ellX t x := p.ellX (p.duration-t) x
  phi_cont := p.phi_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    (fun ⟨t,x⟩ ht => ⟨reverse_mem_Icc ht.1,ht.2⟩)
  ell_cont := p.ell_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    (fun ⟨t,x⟩ ht => ⟨reverse_mem_Icc ht.1,ht.2⟩)
  phiT_cont := (p.phiT_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    (fun ⟨t,x⟩ ht => ⟨reverse_mem_Icc ht.1,ht.2⟩)).neg
  ellT_cont := (p.ellT_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    (fun ⟨t,x⟩ ht => ⟨reverse_mem_Icc ht.1,ht.2⟩)).neg
  ellX_cont := p.ellX_cont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    (fun ⟨t,x⟩ ht => ⟨reverse_mem_Icc ht.1,ht.2⟩)
  ellT_periodic t ht x := congrArg Neg.neg (p.ellT_periodic _ (reverse_mem_Icc ht) x)
  ellX_exact t ht x := p.ellX_exact _ (reverse_mem_Icc ht) x
  phiT_exact t ht x := by
    simpa using (p.phiT_exact _ (reverse_mem_Ioo ht) x).comp t ((hasDerivAt_id t).const_sub p.duration)
  ellT_exact t ht x := by
    simpa using (p.ellT_exact _ (reverse_mem_Ioo ht) x).comp t ((hasDerivAt_id t).const_sub p.duration)

theorem BaseLeg.reverse_euler (p : BaseLeg) (t : ℝ) :
    p.reverse.euler t = fun x => -(p.euler (p.duration-t) x) := by
  funext x
  simp [BaseLeg.reverse,BaseLeg.euler]

theorem BaseLeg.reverse_drift (p : BaseLeg) (t : ℝ) :
    p.reverse.drift t = -p.drift (p.duration-t) := by
  simp only [BaseLeg.drift,BaseLeg.reverse,centerDrift,neg_mul,intervalIntegral.integral_neg,mul_neg]

def CentralLeg.reverse (p : CentralLeg) : CentralLeg where
  base := p.base.reverse
  A t := p.A (p.base.duration-t)
  At t := -p.At (p.base.duration-t)
  center_cont := p.center_cont.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ h => reverse_mem_Icc h)
  center_deriv_cont := (p.center_deriv_cont.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ h => reverse_mem_Icc h)).neg
  center_deriv t ht := by
    simpa using (p.center_deriv _ (reverse_mem_Ioo ht)).comp t
      ((hasDerivAt_id t).const_sub p.base.duration)

lemma normSq_neg (s : ℝ) (f : ℝ → ℂ) :
    VirasoroCollapse.normSq s (fun x => -f x) = VirasoroCollapse.normSq s f := by
  rw [show (fun x => -f x) = (fun x => (-1:ℂ)*f x) by simp]
  rw [VirasoroCollapse.normSq_mul_const]
  simp

theorem CentralLeg.reverse_sameLength (p : CentralLeg) (s : ℝ) :
    p.reverse.length s = p.length s := by
  unfold CentralLeg.length
  change (∫⁻ t in Icc (0:ℝ) p.base.duration, p.reverse.speed s t) = _
  rw [← VirasoroCollapse.reversal_lintegral p.base.duration (p.speed s)]
  apply lintegral_congr
  intro t
  unfold CentralLeg.speed
  rw [show p.reverse.base.euler t = _ from p.base.reverse_euler t, normSq_neg]
  have H : p.reverse.At t - p.reverse.base.drift t = -(p.At (p.base.duration-t)-p.base.drift (p.base.duration-t)) := by
    change -p.At (p.base.duration-t) - p.base.reverse.drift t = _
    rw [p.base.reverse_drift]; ring
  rw [H,neg_sq]

#print axioms CentralLeg.reverse_sameLength
end VirasoroDistance
end
