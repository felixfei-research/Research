import WilsonParityEnergy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace WilsonUpper
open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory

def EdgePoincareBound (n : ℕ) (β C : ℝ) : Prop :=
  ∀ (f : (Edge n → CircleAngle) → ℝ) (G : (Edge n → CircleAngle) → EDeriv n),
    Continuous f → GaugeInvariant f → ContDiff ℝ (⊤ : ℕ∞) (edgeFn f) → Continuous G →
    (∀ x, G (circleEdges x) = fderiv ℝ (edgeFn f) x) →
    variance f (actualWilsonEdgeLaw n β) ≤ C *
      ∫ x, ∑ j : Edge n,(G x (Pi.single j 1))^2 ∂actualWilsonEdgeLaw n β

theorem actual_edges_lower_bound (n : ℕ) (hn : 0<n) (hm : 0<plaqueCount n)
    (β C r d a : ℝ) (hβ : 0≤β) (hr : 0≤r) (hd : 0<d) (hp : 2*d<Real.pi)
    (ha : 0<a) (haP : a≤Real.pi)
    (N : ℕ) (hN : 0<N) (hW : binWidth N ≤ Real.pi-2*d)
    (hsmall : r + 4*Real.pi/(plaqueCount n:ℝ) ≤ Real.pi-2*d)
    (p : ℝ) (hp0 : 0<p)
    (hpMass : p ≤ (angleProduct (quotientTemperature (plaqueCount n) β)).real (repGood n r))
    (B : ℝ) (hB : 0<B)
    (hBd : ∀ x ∈ Icc (-Real.pi) Real.pi, |deriv (cutoff d hd hp) x| ≤ B)
    (hC : 0≤C) (hPC : EdgePoincareBound n β C) :
    (p/(N:ℝ))^2 / (2*(4*B)^2 * (2*Real.pi/a)) *
      Real.exp ((2 - (2*d)^2/2 - a^2/2 - (binWidth N)^2 -
        8*Real.pi*(r+4*Real.pi/(plaqueCount n:ℝ)))*β) / (area n : ℝ)^4 ≤ C := by
  let f := parityObservable n d hd hp
  let μ := actualWilsonEdgeLaw n β
  let M := (area n : ℝ)
  let p₀ := p/(N:ℝ)
  let W := 4*Real.pi*β*(r+4*Real.pi/(plaqueCount n:ℝ)) + β*(binWidth N)^2/2
  let E := (2*d)^2/2 + a^2/2
  let Z := tiltZ (angleProduct (quotientTemperature (plaqueCount n) β)) (quotientTilt (plaqueCount n) β)
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hM : 0<M := by dsimp [M,area]; positivity
  have v₀ := actual_parity_mass n hn hm β r d hβ hr hd hp N hN hW hsmall p hp0.le hpMass false
  have v₁ := actual_parity_mass n hn hm β r d hβ hr hd hp N hN hW hsmall p hp0.le hpMass true
  have PZ : p₀ * Real.exp (β-W) ≤ Z := by convert v₀.1 using 2 <;> dsimp [p₀,W] <;> ring
  have hZ : 0<Z := (mul_pos (div_pos hp0 hN') (Real.exp_pos _)).trans_le PZ
  let S : Set (Edge n → CircleAngle) := {x | f x = 1}
  let T : Set (Edge n → CircleAngle) := {x | f x = -1}
  have hf : Continuous f := parityObservable_continuous n d hd hp
  haveI := edgeGibbs_probability n hn β hβ
  have V := parity_variance_lower μ f (continuous_bounded_compact hf) S T
    (hf.measurable (measurableSet_singleton _)) (hf.measurable (measurableSet_singleton _))
    (fun _ h => h) (fun _ h => h)
  have VV : p₀ * Real.exp (-W) ≤ variance f μ := by
    refine (le_min ?_ ?_).trans V
    · convert v₀.2 using 2 <;> dsimp [S,f,μ,p₀,W] <;> ring
    · convert v₁.2 using 2 <;> dsimp [T,f,μ,p₀,W] <;> ring
  obtain ⟨G,hG,hGe,hEng⟩ := actual_parity_energy n hn β d a hβ hd hp ha haP B hB.le hBd
  have PC := hPC f G hf (parityObservable_gauge n d hd hp)
    (parityObservable_chart_smooth n d hd hp) hG hGe
  have L := VV.trans (PC.trans (mul_le_mul_of_nonneg_left hEng hC))
  let D := 2*(4*B)^2*(2*Real.pi/a)
  have hD : 0<D := by positivity
  have hQ : p₀^2 * Real.exp (β-2*W) ≤ C * (D * M^4 * Real.exp (-β+β*E)) := by
    have Q₀ := mul_le_mul_of_nonneg_right PZ (show 0≤p₀*Real.exp (-W) by positivity)
    have Q₁ := mul_le_mul_of_nonneg_left L hZ.le
    have H := Q₀.trans Q₁
    have LE : (p₀*Real.exp (β-W))*(p₀*Real.exp (-W)) = p₀^2*Real.exp (β-2*W) := by
      rw [show β-2*W = (β-W)+(-W) by ring,Real.exp_add]; ring
    have RE : Z*(C*(2*M^2*(4*B*M)^2*
        (Z⁻¹*Real.exp β*((2*Real.pi)*Real.exp (-2*β+β*(2*d)^2/2) /
          (a*Real.exp (-β*a^2/2)))))) = C*(D*M^4*Real.exp (-β+β*E)) := by
      have E' : -β+β*E = β+(-2*β+β*(2*d)^2/2)-(-β*a^2/2) := by dsimp [E]; ring
      rw [E', Real.exp_sub,Real.exp_add β (-2*β+β*(2*d)^2/2)]
      dsimp [D]
      field_simp [(Real.exp_pos (-β*a^2/2)).ne',hZ.ne',ha.ne']
    exact LE ▸ RE ▸ H
  have H := (div_le_iff₀ (show 0 < D*M^4*Real.exp (-β+β*E) by positivity)).mpr hQ
  convert H using 1
  have EE : ((2 - (2*d)^2/2 - a^2/2 - (binWidth N)^2 -
        8*Real.pi*(r+4*Real.pi/(plaqueCount n:ℝ)))*β) =
      (β-2*W)-(-β+β*E) := by dsimp [W,E]; ring
  rw [EE, Real.exp_sub]
  change p₀^2/D*(Real.exp (β-2*W)/Real.exp (-β+β*E))/M^4 = _
  field_simp [hD.ne',hM.ne',(Real.exp_pos (-β+β*E)).ne']

#print axioms actual_edges_lower_bound
end WilsonUpper
end

noncomputable section
namespace WilsonUpper
open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology

theorem plaqueCount_eq (n : ℕ) : plaqueCount n = area n - 1 := by
  classical
  unfold plaqueCount independentPlaquette
  rw [Fintype.card_subtype_compl]
  simp [area,pow_two]

theorem eventually_pow_exp_small (k : ℕ) (a : ℝ) (ha : 0<a) (c : ℝ) (hc : 0<c) :
    ∀ᶠ β : ℝ in atTop, β^k*Real.exp (-a*β) ≤ c := by
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) a ha).eventually_le_const hc
  simpa only [Real.rpow_natCast] using H

set_option maxHeartbeats 650000

/-- The lower Arrhenius exponent on each two-sided linear area scale, for every
actual admissible Poincaré constant. The approach does not assert a sharp prefactor. -/
theorem wilson_edges_eventual_lower (n : ℝ → ℕ) (a₀ a₁ : ℝ)
    (ha₀ : 0<a₀) (ha₁ : 0<a₁)
    (hscale : ∀ᶠ β : ℝ in atTop, a₀*β ≤ (area (n β):ℝ) ∧ (area (n β):ℝ) ≤ a₁*β)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ C : ℝ, 0 ≤ C → EdgePoincareBound (n β) β C →
      Real.exp ((2-ε)*β) ≤ C := by
  let s := min 1 (min (Real.pi/8) (ε / (2*(4+16*Real.pi))))
  have hs : 0<s := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsP : s ≤ Real.pi/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hsE : s ≤ ε / (2*(4+16*Real.pi)) := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 2*s<Real.pi := by linarith [Real.pi_pos]
  let a := s/(2*Real.pi)
  have ha : 0<a := by positivity
  have haS : a ≤ s := by
    apply (div_le_iff₀ (show 0<2*Real.pi by positivity)).mpr
    nlinarith [Real.pi_gt_three]
  have haP : a ≤ Real.pi := by linarith [Real.pi_pos]
  have hE : (4+16*Real.pi)*s ≤ ε/2 := by
    have H := (le_div_iff₀ (show 0 < 2*(4+16*Real.pi) by positivity)).mp hsE
    linarith
  obtain ⟨N,hN₀⟩ := exists_nat_gt (4*Real.pi/s)
  have hN' : (0:ℝ) < N := (show 0 < 4*Real.pi/s by positivity).trans hN₀
  have hN : 0<N := by exact_mod_cast hN'
  have hNw : binWidth N ≤ s := by
    apply (div_le_iff₀ hN').mpr
    have J := (div_lt_iff₀ hs).mp hN₀
    linarith
  have hbW : 0 < binWidth N := by unfold binWidth; positivity
  obtain ⟨B₀,hB₀,hB⟩ := cutoff_deriv_bounded s hs hd
  let B := B₀+1
  have hBP : 0<B := by dsimp [B]; positivity
  have hBd (x : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) : |deriv (cutoff s hs hd) x| ≤ B :=
    (hB x hx).trans (by dsimp [B]; linarith)
  let c := 2*s^2/Real.pi^2 - a^2/2
  have hc : 0<c := by
    dsimp [c,a]
    have E : 2*s^2/Real.pi^2 - (s/(2*Real.pi))^2/2 = (15/8)*(s/Real.pi)^2 := by ring
    rw [E]
    positivity
  have hz : 0 < (1/2:ℝ) / ((2*Real.pi/a)*a₁) := by positivity
  have hz' := eventually_pow_exp_small 1 c hc _ hz
  let K := ((1/2:ℝ)/(N:ℝ))^2/(2*(4*B)^2*(2*Real.pi/a))
  have hK : 0<K := by positivity
  have hbudget := eventually_pow_exp_small 4 (ε/2) (by positivity) _ (show 0<K/a₁^4 by positivity)
  have hLarge := eventually_ge_atTop (max 1 ((4*Real.pi/s+2)/a₀))
  filter_upwards [hscale,hz',hbudget,hLarge] with β hβ hGood hAbs hBlarge
  have hβ1 : 1≤β := (le_max_left _ _).trans hBlarge
  have hβ0 : 0≤β := by linarith
  have hMlow : 4*Real.pi/s+2 ≤ (area (n β):ℝ) := by
    have H := (div_le_iff₀ ha₀).mp ((le_max_right _ _).trans hBlarge)
    linarith [hβ.1]
  have hn : 0 < n β := by
    by_contra! H
    have E : n β = 0 := by omega
    rw [E] at hMlow
    have J : (0:ℝ) < 4*Real.pi/s := by positivity
    norm_num [area] at hMlow
    linarith
  have hmEq : ((plaqueCount (n β):ℕ):ℝ) = (area (n β):ℝ)-1 := by
    rw [plaqueCount_eq,Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    norm_num
  have hm : 0 < plaqueCount (n β) := by
    have H : (0:ℝ) < (plaqueCount (n β):ℝ) := by
      rw [hmEq]
      have J : (0:ℝ) < 4*Real.pi/s := by positivity
      linarith
    exact_mod_cast H
  have hmβ : (plaqueCount (n β):ℝ) ≤ a₁*β := by rw [hmEq]; linarith [hβ.2]
  have hmP : (0:ℝ) < (plaqueCount (n β):ℝ) := by exact_mod_cast hm
  have hShift : 4*Real.pi/(plaqueCount (n β):ℝ) ≤ s := by
    apply (div_le_iff₀ hmP).mpr
    have H : 4*Real.pi/s ≤ (plaqueCount (n β):ℝ) := by rw [hmEq]; linarith
    simpa [mul_comm] using (div_le_iff₀ hs).mp H
  have hu : s+4*Real.pi/(plaqueCount (n β):ℝ) ≤ 2*s := by linarith
  have hsmall : s+4*Real.pi/(plaqueCount (n β):ℝ) ≤ Real.pi-2*s := hu.trans (by linarith)
  have hW : binWidth N ≤ Real.pi-2*s := hNw.trans (by linarith)
  have hMass₀ := representative_good_mass (n β) β s a hβ0 hs.le ha haP
  have rew : ((2*Real.pi)*Real.exp (-2*β*s^2/Real.pi^2)/(a*Real.exp (-β*a^2/2))) =
      (2*Real.pi/a)*Real.exp (-c*β) := by
    have H : -c*β = (-2*β*s^2/Real.pi^2)-(-β*a^2/2) := by dsimp [c]; ring
    rw [H,Real.exp_sub]; ring
  rw [rew] at hMass₀
  have hTail : (plaqueCount (n β):ℝ)*((2*Real.pi/a)*Real.exp (-c*β)) ≤ 1/2 := by
    have H := (le_div_iff₀ (show 0<(2*Real.pi/a)*a₁ by positivity)).mp hGood
    rw [pow_one] at H
    have J := mul_le_mul_of_nonneg_right hmβ (show 0≤(2*Real.pi/a)*Real.exp (-c*β) by positivity)
    apply J.trans
    convert H using 1
    ring
  have hMass : (1/2:ℝ) ≤ (angleProduct (quotientTemperature (plaqueCount (n β)) β)).real
     (repGood (n β) s) := by linarith
  intro C hC hPC
  have L := actual_edges_lower_bound (n β) hn hm β C s s a hβ0 hs.le hs hd ha haP
    N hN hW hsmall (1/2) (by norm_num) hMass B hBP hBd hC hPC
  have hLoss : (2*s)^2/2+a^2/2+(binWidth N)^2+
      8*Real.pi*(s+4*Real.pi/(plaqueCount (n β):ℝ)) ≤ ε/2 := by
    have H₁ := pow_le_pow_left₀ ha.le haS 2
    have H₂ := pow_le_pow_left₀ hbW.le hNw 2
    have H₃ := mul_le_mul_of_nonneg_left hu (show 0≤8*Real.pi by positivity)
    have H₄ : s^2 ≤ s := by nlinarith only [hs.le,hs1,mul_nonneg hs.le (sub_nonneg.mpr hs1)]
    nlinarith only [H₁,H₂,H₃,H₄,hE,show (2*s)^2 = 4*s^2 by ring]
  have L' : K*Real.exp ((2-ε/2)*β) / (area (n β):ℝ)^4 ≤ C := by
    apply (?_ : K*Real.exp ((2-ε/2)*β)/(area (n β):ℝ)^4 ≤ _).trans L
    have H₅ : (2-ε/2)*β ≤
      (2-(2*s)^2/2-a^2/2-(binWidth N)^2-
        8*Real.pi*(s+4*Real.pi/(plaqueCount (n β):ℝ)))*β :=
      mul_le_mul_of_nonneg_right (by linarith only [hLoss]) hβ0
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H₅) hK.le)
      (by positivity)
  refine (?_ : Real.exp ((2-ε)*β) ≤ K*Real.exp ((2-ε/2)*β)/(area (n β):ℝ)^4).trans L'
  have hAP : 0 < (area (n β):ℝ) := by unfold area; positivity
  apply (le_div_iff₀ (pow_pos hAP _)).mpr
  have J := (le_div_iff₀ (pow_pos ha₁ 4)).mp hAbs
  have Y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hAP.le hβ.2 4)
    (Real.exp_pos ((2-ε)*β)).le
  rw [mul_comm] at Y
  apply Y.trans
  have HH := mul_le_mul_of_nonneg_right J (Real.exp_pos ((2-ε/2)*β)).le
  convert HH using 1
  rw [mul_pow]
  have Q : - (ε/2) * β + (2-ε/2)*β = (2-ε)*β := by ring
  rw [← Q,Real.exp_add]
  ring

#print axioms wilson_edges_eventual_lower
end WilsonUpper
end
