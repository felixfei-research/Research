import GarriguePhysicalPureCompact
import GarrigueGenericDensityLimit

set_option maxHeartbeats 2500000
noncomputable section
open scoped ENNReal Topology
open MeasureTheory Filter
namespace GarrigueFull
open LiebFiniteSpinSewing FermionicCompactness
variable {N d:ℕ}
local notation "X" => (Fin (N+1)→Fin (d+1)→ℝ)
local notation "Y" => PhysicalConfig d N
local notation "P" => PhysicalPoint d
local notation "V" => complexFermionGraph
local notation "L" => Lp ℂ 2 (volume:Measure Y)

theorem pureGraphDensity_valueCLM {Ω:Set X} (v:V Ω) :
    pureGraphDensity (N:=N) (d:=d) v=ᵐ[volume]
      physicalOneBodyIntensity volume (fun y:Y=>‖euclideanFermionValueCLM Ω v y‖^2) := by
  let f:=euclideanFermionValue v
  let g:=euclideanFermionValueCLM Ω v
  have hf:=euclideanFermionValue_memLp v
  have hF:Integrable (fun y=>‖f y‖^2) volume:=(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hG:Integrable (fun y=>‖g y‖^2) volume:=(memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
  have hE:(fun y:Y=>g y)=ᵐ[volume] f := by
    change (euclideanFermionValueCLM Ω v:Y→ℂ)=ᵐ[volume] f
    rw [euclideanFermionValueCLM_eq]
    exact hf.coeFn_toLp
  have h:=physicalIntensity_ae_congr _ _ hF hG (hE.symm.mono fun y hy=>congrArg (fun c:ℂ=>‖c‖^2) hy)
  have he:complexConfigurationProbability f=(fun y=>‖f y‖^2):=funext fun _=>Complex.normSq_eq_norm_sq _
  change physicalOneBodyIntensity volume (complexConfigurationProbability f)=ᵐ[volume] physicalOneBodyIntensity volume (fun y=>‖g y‖^2)
  rw [he]
  exact h

theorem pureGraphDensity_limit {Ω:Set X} (u:ℕ→V Ω) (v:V Ω)
    (h:Tendsto (fun n=>euclideanFermionValueCLM Ω (u n)) atTop (𝓝 (euclideanFermionValueCLM Ω v)))
    (a:ℕ→P→ℝ) (a₀:P→ℝ) (ha:∀ k,Measurable (a k)) (ha₀:Measurable a₀)
    (haI:∀ k,Integrable (fun x=>(a k x)^2) volume) (haI₀:Integrable (fun x=>a₀ x^2) volume)
    (hAConv:Tendsto (fun k=>∫ x,(a k x-a₀ x)^2) atTop (𝓝 0))
    (hρ:∀ k,pureGraphDensity (N:=N) (d:=d) (u k)=ᵐ[volume] fun x=>a k x^2)
    (M B:ℝ) (hM:∀ k,‖euclideanFermionValueCLM Ω (u k)‖^2≤M) (hB:∀ k,(∫ x,(a k x)^2)≤B) :
    pureGraphDensity (N:=N) (d:=d) v=ᵐ[volume] fun x=>a₀ x^2 := by
  let f k:=euclideanFermionValueCLM Ω (u k)
  let g:=euclideanFermionValueCLM Ω v
  have hD:Tendsto (fun k=>∫ y,‖f k y-g y‖^2) atTop (𝓝 0) := by
    simp_rw [Lp_square_diff_integral]
    change Tendsto f atTop (𝓝 g) at h
    simpa only [sub_self,norm_zero,zero_pow (by norm_num:2≠0)] using (h.sub (tendsto_const_nhds (x:=g))).norm.pow 2
  have hρ' k:physicalOneBodyIntensity volume (fun y:Y=>‖f k y‖^2)=ᵐ[volume] fun x=>a k x^2 :=
    (pureGraphDensity_valueCLM (u k)).symm.trans (hρ k)
  have hMass k:(∫ y,‖f k y‖^2)≤M := by rw [Lp_square_integral_real];exact hM k
  exact (pureGraphDensity_valueCLM v).trans (actual_Hilbert_density_limit (fun k=>(f k:Y→ℂ)) g
    (fun k=>Lp.memLp _) (Lp.memLp _) hD a a₀ ha ha₀ haI haI₀ hAConv hρ' M B hMass hB)

#print axioms pureGraphDensity_valueCLM
#print axioms pureGraphDensity_limit
end GarrigueFull
