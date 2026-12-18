import BGKWSmallFamily
import BGKCellSobolev

noncomputable section
namespace BGKEnergyOrbit
open Filter Set MeasureTheory
open scoped Topology SchwartzMap BigOperators

/-- Standard sum-of-Lp-jet norm on a period cell for classical C² periodic
profiles, in the equivalent convention taking the p-th root after summation. -/
def periodW2p (F G : ℝ → ℝ → ℝ) (T p : ℝ) : ℝ :=
  (∑ i : Fin 6, ∫ z, jetPowerDensity F G p i z ∂cylinder T)^(1/p)

theorem actual_BGK_W2p_period_cell (g : 𝓢(ℝ,ℝ)) {q : ℝ} (hq : 0<q)
    (hf : ∀ v, |v|<q → g v=g 0) (hp : ∀ v, 0<g v)
    (hm : (∫ v, g v)=1) (hLam : 0<dielectric g) {p : ℝ} (hpExp : 1<p) :
    let T := 2*Real.pi/Real.sqrt (dielectric g)
    ∃ a₀>0, ∃ F : ℝ → ℝ → ℝ → ℝ, ∃ E : ℝ → ℝ → ℝ, ∃ P : ℝ → ℝ,
    ∃ F₀ : ℝ → ℝ → ℝ → ℝ, ∃ E₀ : ℝ → ℝ → ℝ,
      Tendsto P (𝓝 0) (𝓝 T) ∧
      (∀ a ∈ Ioo 0 a₀, 0<P a ∧ ClassicalWave (F₀ a) (E₀ a) (P a) ∧
        ClassicalWave (F a) (E a) T ∧ ContDiff ℝ 2 (fun z : ℝ×ℝ => F a z.1 z.2) ∧
        (∀ x v, F a x v=(P a/T) * F₀ a ((P a/T)*x) ((P a/T)*v)) ∧
        (∀ x, E a x=(P a/T)⁻¹ * E₀ a ((P a/T)*x))) ∧
      (∀ a ∈ Ioo 0 a₀, ∀ v i, Function.Periodic (fun x => classicalJets (F a) x v i) T) ∧
      (∀ ε>0, ∀ᶠ a in 𝓝[>] (0:ℝ),
        ∀ x, (∫ v, (1+v^2)*|F a x v-g v|) < ε ∧ |E a x|<ε) ∧
      (∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i : Fin 6,
        Integrable (jetPowerDensity (F a) (fun _=>g) p i) (cylinder T)) ∧
      Tendsto (fun a => periodW2p (F a) (fun _=>g) T p) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let T := 2*Real.pi/Real.sqrt (dielectric g)
  have hT : 0<T := div_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.2 hLam)
  obtain ⟨a₀,ha₀,F,E,P,F₀,E₀,hPlim,hW,hL,hJ⟩ := actual_jet_Lp_wave_family g hq hf hp hm hLam hpExp
  have hvalid : ∀ᶠ a : ℝ in 𝓝[>] 0, a∈Ioo 0 a₀ :=
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0<a from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha₀))
  have hG : ContDiff ℝ 2 (fun z : ℝ×ℝ => g z.2) := (g.smooth 2).comp contDiff_snd
  have H (δ : ℝ) (hδ : 0<δ) : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i : Fin 6,
      Integrable (jetPowerDensity (F a) (fun _=>g) p i) (cylinder T) ∧
        (∫ z, jetPowerDensity (F a) (fun _=>g) p i z ∂cylinder T) ≤ δ*T := by
    have HE : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i : Fin 6, ∀ x,
        Integrable (fun v => jetPowerDensity (F a) (fun _=>g) p i (x,v)) ∧
        (∫ v, jetPowerDensity (F a) (fun _=>g) p i (x,v)) < δ :=
      Filter.eventually_all.mpr (fun i => hJ i δ hδ)
    filter_upwards [hvalid,HE] with a ha J
    intro i
    exact actual_cylinder_jet (hW a ha).2.2.2.1 hG hT hδ.le
      (fun x => ⟨(J i x).1,(J i x).2.le⟩)
  refine ⟨a₀,ha₀,F,E,P,F₀,E₀,hPlim,hW,?_ ,hL,
    (H 1 (by norm_num)).mono (fun a h i => (h i).1),?_⟩
  · intro a ha v i
    have W := hW a ha
    exact classical_jets_periodic W.2.2.2.1 W.2.2.1.2.2.2.2.1 v i
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε^p/(12*T)
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [H δ hδ] with a Ha
  rw [Real.dist_eq,sub_zero,periodW2p]
  let X := ∑ i : Fin 6, ∫ z, jetPowerDensity (F a) (fun _=>g) p i z ∂cylinder T
  have hX : 0≤X := Finset.sum_nonneg fun i _ => integral_nonneg
    (fun z => Real.rpow_nonneg (abs_nonneg _) _)
  rw [abs_of_nonneg (Real.rpow_nonneg hX _)]
  have hB : X ≤ 6*(δ*T) := by
    have Hs := (Finset.sum_le_sum (s:=Finset.univ)
      (fun (i : Fin 6) _ => (Ha i).2))
    simpa [X] using Hs
  have hB' : X < ε^p := by
    have R : 6*(δ*T) = ε^p/2 := by dsimp [δ]; field_simp; ring
    exact hB.trans_lt (by rw [R]; linarith [Real.rpow_pos_of_pos hε p])
  have ht : 0<p := by linarith
  have Q := Real.rpow_lt_rpow hX hB' (one_div_pos.mpr ht)
  have Eps : (ε^p)^(1/p)=ε := by
    rw [←Real.rpow_mul hε.le, mul_one_div_cancel ht.ne',Real.rpow_one]
  exact Eps ▸ Q
end BGKEnergyOrbit
