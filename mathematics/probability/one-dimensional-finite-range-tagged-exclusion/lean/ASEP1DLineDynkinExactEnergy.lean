import ASEP1DLineDynkinEnergyError
import ASEP1DLineDynkinEnergyAdd
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem lineDynkinIncrement_gridEnergyError (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace)
    (ε:ℝ) (hε:0<ε):
    let A:= -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F))
    ∃K:ℝ,0≤K∧∀n:ℕ,∀d:NNReal,
      |(∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F 0 ((n:NNReal)*d) ω)^2∂pathLaw S ρ hρ hρ1 p hp)-A*(n:ℝ)*(d:ℝ)|≤ε * |A| *(n:ℝ)*(d:ℝ)+K*(n:ℝ)*(d:ℝ)^2:=by
  dsimp only
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:= -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F))
  obtain ⟨K,hK,HK⟩:=lineDynkinIncrement_uniformEnergyError m S hS ρ hρ hρ1 p hp hpos L hL hZ F ε hε
  refine ⟨K,hK,?_⟩
  intro n d
  induction n with
  | zero =>simp [lineDynkinIncrement]
  | succ n ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul,lineDynkinIncrement_energyAdd m S hS ρ hρ hρ1 p hp hpos L hL hZ F]
    let s:NNReal:=(n:NNReal)*d
    let E:=∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F 0 s ω)^2∂μ
    let I:=∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F s d ω)^2∂μ
    have H:=HK s d
    change |I-A*(d:ℝ)|≤ε * |A| *(d:ℝ)+K*(d:ℝ)^2 at H
    change |E+I-A*((n:ℝ)+1)*(d:ℝ)|≤_
    rw [show E+I-A*((n:ℝ)+1)*(d:ℝ)=(E-A*(n:ℝ)*(d:ℝ))+(I-A*(d:ℝ)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ih H).trans_eq (by ring))
theorem lineDynkinIncrement_exactEnergy (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (T:NNReal):
    (∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F 0 T ω)^2∂pathLaw S ρ hρ hρ1 p hp)=
      (-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F)))*(T:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:= -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear m S hS p hp L hL hZ F))
  let E:=∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F 0 T ω)^2∂μ
  have hB:∀ε:ℝ,0<ε→|E-A*(T:ℝ)|≤ε * |A| *(T:ℝ):=by
    intro ε hε
    obtain ⟨K,hK,HK⟩:=lineDynkinIncrement_gridEnergyError m S hS ρ hρ hρ1 p hp hpos L hL hZ F ε hε
    have HE:∀n:ℕ,|E-A*(T:ℝ)|≤ε * |A| *(T:ℝ)+(K*(T:ℝ)^2)/((n:ℝ)+1):=by
      intro n
      let d:NNReal:=T/(n+1:NNReal)
      have hn:0<((n:NNReal)+1):=by positivity
      have hd:(n+1:NNReal)*d=T:=by unfold d;field_simp
      have H:=HK (n+1) d
      rw [Nat.cast_succ,Nat.cast_succ,hd] at H
      change |E-A*((n:ℝ)+1)*(d:ℝ)|≤ε * |A| *((n:ℝ)+1)*(d:ℝ)+K*((n:ℝ)+1)*(d:ℝ)^2 at H
      have hD:(d:ℝ)=(T:ℝ)/((n:ℝ)+1):=by unfold d;push_cast;rfl
      rw [hD] at H
      have hn':((n:ℝ)+1)≠0:=by positivity
      have h1:A*((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))=A*(T:ℝ):=by field_simp
      have h2:ε * |A| *((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))=ε * |A| *(T:ℝ):=by field_simp
      have h3:K*((n:ℝ)+1)*((T:ℝ)/((n:ℝ)+1))^2=(K*(T:ℝ)^2)/((n:ℝ)+1):=by field_simp
      rwa [h1,h2,h3] at H
    have Hlim:Tendsto (fun n:ℕ=>ε * |A| *(T:ℝ)+(K*(T:ℝ)^2)/((n:ℝ)+1)) atTop (𝓝 (ε * |A| *(T:ℝ))) :=by
      have H:Tendsto (fun n:ℕ=>(K*(T:ℝ)^2)/((n:ℝ)+1)) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa only [add_zero] using tendsto_const_nhds.add H
    exact ge_of_tendsto Hlim (Eventually.of_forall HE)
  have h0:|E-A*(T:ℝ)|=0 :=by
    by_contra hn
    have hpos':0 < |E-A*(T:ℝ)| :=lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
    let ε:=|E-A*(T:ℝ)|/(|A| *(T:ℝ)+1)
    have hε:0<ε:=div_pos hpos' (by positivity)
    have H:=hB ε hε
    have H': ε*(|A| *(T:ℝ)+1)=|E-A*(T:ℝ)|:=by dsimp [ε];field_simp
    nlinarith
  change E=A*(T:ℝ)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)
theorem lineDynkinIncrement_arrowEnergy (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (T:NNReal):
    (∫ω,(lineDynkinIncrement m S hS p hp L hL hZ F 0 T ω)^2∂pathLaw S ρ hρ hρ1 p hp)=
      (T:ℝ)*‖lineJumpVector m ρ hρ hρ1 S hS p L hZ F‖^2:=by
  rw [lineDynkinIncrement_exactEnergy m S hS ρ hρ hρ1 p hp hpos L hL hZ F T,lineJumpVector_normSq m ρ hρ hρ1 S hS p hp hpos L hL hZ F]
  ring
#print axioms lineDynkinIncrement_gridEnergyError
#print axioms lineDynkinIncrement_exactEnergy
#print axioms lineDynkinIncrement_arrowEnergy
end
end ASEP1D
