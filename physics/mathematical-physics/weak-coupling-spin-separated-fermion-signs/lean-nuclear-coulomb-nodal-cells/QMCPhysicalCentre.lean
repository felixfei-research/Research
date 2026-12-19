import QMCTwoSpinConclusion
import QMCHeatGeometry
import QMCFourierPair
open Set Filter MeasureTheory
open scoped Topology FourierTransform
namespace QMCFinite
noncomputable section

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def nucleus (s : ℝ) : Point := fun i=>if i=2 then s else 0
def particles (x : Config) : Fin 2 ⊕ Fin 2 → Point := Sum.elim x.1 x.2
def regularConfig (R : ℝ) : Set Config :=
  {x | Function.Injective (particles x) ∧
    ∀ i, particles x i≠nucleus (R/2) ∧ particles x i≠nucleus (-R/2)}

def parallelShift (s : ℝ) : Point := fun i=>if i=0 then s else 0
def slide (x : Spin) (s : ℝ) : Config := (x,fun i => x i+parallelShift s)

lemma double_swap_regular {R : ℝ} {x : Config} (hx : x∈regularConfig R) :
    spinPairAct (true,true) x∈regularConfig R := by
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have he (i : Fin 2) : e i=if i=0 then 1 else 0 := by
    fin_cases i <;> simp [e,show (1:Fin 2)≠0 by decide]
  let f := Equiv.sumCongr e e
  have hmap (i : Fin 2 ⊕ Fin 2) : particles (spinPairAct (true,true) x) i=particles x (f i) := by
    cases i <;> rename_i j
    · change (swapBlock x.1) j = x.1 (e j)
      rw [he]; split <;> simp_all [swapBlock]
    · change (swapBlock x.2) j = x.2 (e j)
      rw [he]; split <;> simp_all [swapBlock]
  refine ⟨?_,fun i=> hmap i ▸ hx.2 (f i)⟩
  intro i j hij
  rw [hmap i,hmap j] at hij
  exact f.injective (hx.1 hij)

lemma slide_regular_small (R : ℝ) (hR : 0<R) (x : Spin)
    (hx : Function.Injective x) (hMirror : ∀ i,x i 2=0)
    (f : Config→ℝ) (hc : ContinuousAt f (x,x)) (hn : f (x,x)<0)
    {r : ℝ} (hr : 0<r) :
    ∃ s∈Ioo 0 r, slide x s ∈ regularConfig R ∧ f (slide x s)<0 := by
  have hslide : Continuous (slide x) := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun s => x i j+if j=0 then s else 0)
    split <;> fun_prop
  have h0 : slide x 0=(x,x) := by
    refine Prod.ext ?_ ?_
    · rfl
    · funext i j
      change x i j + (if j=0 then 0 else 0) = x i j
      simp
  have hlim := (show ContinuousAt f (slide x 0) by rwa [h0]).comp hslide.continuousAt
  have hn' : ∀ᶠ s : ℝ in 𝓝 0, f (slide x s)<0 :=
    hlim (Iio_mem_nhds (by simpa [Function.comp_def,h0] using hn))
  obtain ⟨ε,hε,hεb⟩ := Metric.eventually_nhds_iff.mp hn'
  let bad := Set.range (fun a : Fin 2×Fin 2 => x a.1 0-x a.2 0)
  obtain ⟨s,hs,hnBad⟩ := (Set.Ioo_infinite (lt_min hε hr)).exists_notMem_finite (show bad.Finite from Set.finite_range _)
  have hs0 : 0<s := hs.1
  refine ⟨s,⟨hs0,hs.2.trans_le (min_le_right _ _)⟩,⟨?_,?_⟩,?_⟩
  · intro i j hij
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg Sum.inl (hx hij)
    · apply False.elim
      apply hnBad
      refine ⟨(i,j),?_⟩
      change x i 0-x j 0=s
      have hh := congrFun hij (0:Fin 3)
      change x i 0=x j 0 + (if (0:Fin 3)=0 then s else 0) at hh
      simp at hh
      linarith
    · apply False.elim
      apply hnBad
      refine ⟨(j,i),?_⟩
      change x j 0-x i 0=s
      have hh := congrFun hij (0:Fin 3)
      change x i 0+(if (0:Fin 3)=0 then s else 0)=x j 0 at hh
      simp at hh
      linarith
    · apply congrArg Sum.inr
      apply hx
      exact add_right_cancel hij
  · intro i
    have hz : particles (slide x s) i 2=0 := by
      cases i <;> simp [particles,slide,parallelShift,hMirror,show (2:Fin 3)≠0 by decide]
    constructor
    all_goals
      intro v
      have h := congrFun v (2:Fin 3)
      simp [hz,nucleus] at h
      linarith
  · apply hεb
    simpa [Real.dist_eq,abs_of_pos hs0] using hs.2.trans_le (min_le_left _ _)

def mirrorSource (p q : Point→ℝ) (x : Spin) (e : ℝ) (K : ℝ→E3→E3→ℝ) (t : ℝ) : E3→ℝ :=
  QMC.mirrorDensity (p (x 0)) (p (x 1)) e (q ∘ WithLp.ofLp)
    (fun t => K t (WithLp.toLp 2 (x 0))) (fun t => K t (WithLp.toLp 2 (x 1))) t

theorem reduced_mirror_negative
    (p q : Point→ℝ) (x : Spin) (e : ℝ) (K : ℝ→E3→E3→ℝ)
    (n : E3) (hN : ‖n‖=1) (hX : Function.Injective x) (hp : ∀ z,0<p z)
    (hqZ : q (x 1)=0) {v : ℝ} (hv : v≠0)
    (hq' : HasDerivAt (fun s : ℝ=>q (WithLp.ofLp (WithLp.toLp 2 (x 1)+s • n))) v 0)
    {C D : ℝ} (hC : 0<C) (hD : 0<D)
    (hK : ∀ t : ℝ, 0<t → t≤1 → ∀ a b, QMC.gaussianFree3 t a b≤K t a b ∧
      K t a b≤C*QMC.heatScale t*Real.exp (-(dist a b)^2/(D*t)))
    (hCont : ∀ t>0, Continuous (mirrorSource p q x e K t))
    (hL1 : ∀ t>0, Integrable (mirrorSource p q x e K t))
    (hFourier : ∀ t>0, Integrable (QMC.coulombSpectralDensity
      (𝓕 (fun z => Complex.ofReal (mirrorSource p q x e K t z)))))
    (hTime : Integrable (fun t=> QMC.actualCoulombPair (mirrorSource p q x e K t))
      (volume.restrict (Ioi 0))) :
    -(∫ t in Ioi 0, QMC.actualCoulombPair (mirrorSource p q x e K t))<0 := by
  have he : (WithLp.toLp 2 (x 0):E3) ≠ WithLp.toLp 2 (x 1) := by
    intro h
    exact (by decide : (0:Fin 2)≠1) (hX (congrArg WithLp.ofLp h))
  obtain ⟨ha,hL,hG⟩ := QMC.actual_double_well_heat_profiles he hN K hC hD hK
  have hq0 : (q ∘ WithLp.ofLp) (WithLp.toLp 2 (x 1)+(0:ℝ) • n)=0 := by simpa using hqZ
  exact QMC.actual_double_well_mirror_heat_sign (hp (x 0)) (hp (x 1)) hL hC ha (q ∘ WithLp.ofLp)
    (fun t=>K t (WithLp.toLp 2 (x 0))) (fun t=>K t (WithLp.toLp 2 (x 1)))
    (fun s=>WithLp.toLp 2 (x 1)+s • n) hq0 hv hq' (fun s=>QMC.heatScale (s^2))
    hG QMC.actualCoulombPair (fun _=>QMC.actual_coulomb_pair_nonneg _)
    (fun t ht=>QMC.actual_coulomb_pair_strict _ (hCont t ht) (hL1 t ht) (hFourier t ht)) hTime
end
end QMCFinite
