import ASEPActualCutoffGlobalStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def actualPackedCutoff (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (B:Finset Site):ℂ:=
  actualDegreeBoundedCutoff B.card (p B.card) (hp B.card) (hb B.card) g hg B

theorem actualPackedCutoffMass (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    (∑' B:Finset Site,ENNReal.ofReal (‖actualPackedCutoff p hp hb g hg B‖^2))≤
      ∑' B:Finset Site,ENNReal.ofReal (‖g B‖^2):=by
  rw [←actualHomogeneousMassDisintegration,←actualHomogeneousMassDisintegration]
  apply ENNReal.tsum_le_tsum
  intro n
  apply le_trans _ (actualDegreeBoundedCutoffMass n (p n) (hp n) (hb n) g hg)
  unfold homogeneousSqMass
  apply ENNReal.tsum_le_tsum
  intro B
  split_ifs with h
  · subst n;exact le_rfl
  · exact le_rfl

theorem actualPackedCutoff_l2 (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualPackedCutoff p hp hb g hg B‖^2:=by
  have hG:(∑' B:Finset Site,ENNReal.ofReal (‖g B‖^2))≠⊤:=by
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    exact ENNReal.ofReal_ne_top
  have h:=ne_top_of_le_ne_top hG (actualPackedCutoffMass p hp hb g hg)
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h

def actualPackedCutoffLp (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (g:GlobalCloudL2):GlobalCloudL2:=
  let hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  ⟨actualPackedCutoff p hp hb g hg,memℓp_gen (by simpa using actualPackedCutoff_l2 p hp hb g hg)⟩

theorem actualPackedCutoffLpNorm (p:ℕ→UnitTorus2→ℝ) (hp:∀n,Measurable (p n)) (hb:∀n z,0≤p n z∧p n z≤1)
    (g:GlobalCloudL2):‖actualPackedCutoffLp p hp hb g‖≤‖g‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [actualGlobalCloudL2_mass,actualGlobalCloudL2_mass]
  exact actualPackedCutoffMass p hp hb g (by simpa using (lp.memℓp g).summable (by norm_num))

theorem actualPackedCutoffLpStrong (p:ℕ→ℕ→UnitTorus2→ℝ) (hp:∀i n,Measurable (p i n))
    (hb:∀i n z,0≤p i n z∧p i n z≤1)
    (hlim:∀n,∀ᵐ z:UnitTorus2 ∂volume,Tendsto (fun i=>p i n z) atTop (𝓝 1)) (g:GlobalCloudL2):
    Tendsto (fun i=>actualPackedCutoffLp (p i) (hp i) (hb i) g) atTop (𝓝 g):=by
  let hg:Summable fun B=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have hm:(∑'n,homogeneousSqMass n g)≠⊤:=by
    rw [actualHomogeneousMassDisintegration,←actualGlobalCloudL2_mass]
    exact ENNReal.ofReal_ne_top
  have ht:=actualGlobalDegreeBoundedCutoffStrong p hp hb hlim (fun _=>g) (fun _=>hg) hm
  have he:∀ i,ENNReal.ofReal (‖actualPackedCutoffLp (p i) (hp i) (hb i) g-g‖^2)=
      ∑'n,homogeneousSqMass n (fun B=>actualDegreeBoundedCutoff n (p i n) (hp i n) (hb i n) g hg B-g B):=by
    intro i
    rw [actualGlobalCloudL2_mass,←actualHomogeneousMassDisintegration]
    apply tsum_congr
    intro n
    unfold homogeneousSqMass
    apply tsum_congr
    intro B
    split_ifs with h
    · subst n
      rfl
    · rfl
  have hT:Tendsto (fun i=>ENNReal.ofReal (‖actualPackedCutoffLp (p i) (hp i) (hb i) g-g‖^2)) atTop (𝓝 0):=by
    simp_rw [he]
    exact ht
  have hR:Tendsto (fun i=>‖actualPackedCutoffLp (p i) (hp i) (hb i) g-g‖^2) atTop (𝓝 0):=by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using (ENNReal.tendsto_toReal (a:=0) (by simp)).comp hT
  rw [Metric.tendsto_atTop] at hR ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=hR (ε^2) (sq_pos_of_pos hε)
  refine ⟨N,?_⟩
  intro i hi
  have h:=hN i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)] at h
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 h

#print axioms actualPackedCutoffLpNorm
#print axioms actualPackedCutoffLpStrong
end
end ASEPTwoPin
