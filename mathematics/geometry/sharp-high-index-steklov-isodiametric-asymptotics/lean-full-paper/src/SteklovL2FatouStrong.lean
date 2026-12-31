import SteklovMollifierJensen
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
namespace SharpSteklov
set_option maxHeartbeats 2000000

/-- A real L² sequence converging almost everywhere and bounded by the
norm of its limit converges strongly. Fatou applied to the sum and the
Hilbert parallelogram identity show this without a dominated bound. -/
theorem steklov_L2_ae_contract_strong {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X→ℝ) (fn : ℕ→X→ℝ) (hf : MemLp f 2 μ) (hn : ∀ n,MemLp (fn n) 2 μ)
    (hAE : ∀ᵐ x ∂μ,Tendsto (fun n=>fn n x) atTop (𝓝 (f x)))
    (hN : ∀ n,‖(hn n).toLp (fn n)‖≤‖hf.toLp f‖) :
    Tendsto (fun n=>(hn n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) := by
  let u:=hf.toLp f
  let v (n : ℕ):=(hn n).toLp (fn n)
  change Tendsto v atTop (𝓝 u)
  by_contra H
  rw [Metric.tendsto_atTop] at H
  push_neg at H
  obtain ⟨ε,hε,Hε⟩:=H
  obtain ⟨φ,hφ,hbad⟩:=extraction_of_frequently_atTop (frequently_atTop.mpr Hε)
  let B:=4*‖u‖^2-ε^2
  have Hplus (n : ℕ) : ‖v (φ n)+u‖^2≤B := by
    have Hp:=parallelogram_law_with_norm ℝ (v (φ n)) u
    have Hbad:=hbad n
    rw [dist_eq_norm] at Hbad
    have hbad2:=pow_le_pow_left₀ hε.le Hbad 2
    have hn2:=pow_le_pow_left₀ (norm_nonneg (v (φ n))) (hN (φ n)) 2
    dsimp [B]
    nlinarith only [Hp,hbad2,hn2]
  have hB : 0≤B := (sq_nonneg _).trans (Hplus 0)
  let F (n : ℕ) (x : X):=ENNReal.ofReal ((fn (φ n) x+f x)^2)
  have hFm (n : ℕ) : AEMeasurable (F n) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (((hn (φ n)).add hf).aestronglyMeasurable.aemeasurable.pow_const 2)
  have hF (n : ℕ) : (∫⁻ x,F n x ∂μ)≤ENNReal.ofReal B := by
    let hM := (hn (φ n)).add hf
    have hEq := steklov_memLp_norm_lintegral hM
    rw [MemLp.toLp_add] at hEq
    change ENNReal.ofReal ‖v (φ n)+u‖^2=∫⁻ x,F n x ∂μ at hEq
    rw [←hEq,←ENNReal.ofReal_pow (norm_nonneg _) 2]
    exact ENNReal.ofReal_le_ofReal (Hplus n)
  have hLim : (fun x=>liminf (fun n=>F n x) atTop)=ᵐ[μ] (fun x=>ENNReal.ofReal ((f x+f x)^2)) := by
    filter_upwards [hAE] with x hx
    have ht:=hx.comp hφ.tendsto_atTop
    have HT : Tendsto (fun n=>F n x) atTop (𝓝 (ENNReal.ofReal ((f x+f x)^2))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ht.add (tendsto_const_nhds (x:=f x))).pow 2)
    exact HT.liminf_eq
  have HF := lintegral_liminf_le' hFm
  rw [lintegral_congr_ae hLim] at HF
  have HB := liminf_le_of_frequently_le' (f:=atTop) (Frequently.of_forall hF)
  have HH := HF.trans HB
  have he := steklov_memLp_norm_lintegral (hf.add hf)
  rw [MemLp.toLp_add] at he
  change ENNReal.ofReal ‖u+u‖^2=∫⁻ x,ENNReal.ofReal ((f x+f x)^2) ∂μ at he
  rw [←he,←ENNReal.ofReal_pow (norm_nonneg _) 2] at HH
  have hcontr:= (ENNReal.ofReal_le_ofReal_iff hB).1 HH
  rw [←two_smul ℝ u,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at hcontr
  dsimp [B] at hcontr
  nlinarith [sq_pos_of_pos hε]

#print axioms steklov_L2_ae_contract_strong
end SharpSteklov
