import IwaniecActualHodgeLpDualAgreement
import IwaniecActualHodgeRealCompactWitness
set_option maxHeartbeats 3300000
noncomputable section
open MeasureTheory Filter Set Complex Real Topology
open scoped ENNReal
namespace IwaniecMartin

theorem actual_Lp_norming_vector_continuous_above {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q:ℝ) (hq:2<q) : Continuous (actualLpNormingVector q (E:=E)) := by
  letI:InnerProductSpace ℝ E:=InnerProductSpace.rclikeToReal ℂ E
  rw [continuous_iff_continuousAt]
  intro x
  exact ((Real.continuousAt_rpow_const ‖x‖ (q-2) (Or.inr (by linarith))).comp continuous_norm.continuousAt).smul continuous_id.continuousAt

variable (m:ℕ) (p q:ℝ) [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal p)] [Fact ((1:ℝ≥0∞)≤ENNReal.ofReal q)]
variable (hpq:p.HolderConjugate q) (hq:2<q)
local notation "J" => Fin (m+2)
local notation "Z" => ActualComplexExteriorSpace J
local notation "U" => EuclideanSpace ℝ J
local notation "L" => Lp Z (ENNReal.ofReal p) (volume : Measure U)

theorem actual_Hodge_Lp_below_real_degree_lower (r:ℕ) (hr:r≤m) (C:ℝ) (hC0:0≤C) (hC:C<q-1) :
    ∃ h:U→Z, ∃ hh:MemLp h (ENNReal.ofReal p) volume,
      Continuous h ∧ HasCompactSupport h ∧ MemLp h 2 volume ∧
      (∀ x,actualComplexExteriorImag (h x)=0) ∧ (∀ x,ActualComplexExteriorDegree (r+1) (h x)) ∧
      0<‖hh.toLp h‖ ∧ C*‖hh.toLp h‖<‖actualHodgeLpBelow p q hpq hq (hh.toLp h)‖ := by
  obtain ⟨f,g,hf,hg,hfc,hgc,hfk,hgk,_,_,hf2,hg2,hfr,hgr,hfd,hgd,hT,hNZ,hRat⟩:=
    actual_Hodge_Lp_real_compact_degree_lower_witness m q hq r hr C hC
  let h:U→Z:=actualLpNormingVector q ∘ g
  have hhc:Continuous h:=(actual_Lp_norming_vector_continuous_above q hq).comp hgc
  have hh0:actualLpNormingVector q (0:Z)=0 := by simp [actualLpNormingVector]
  have hhk:HasCompactSupport h:=hgk.comp_left hh0
  have hh:MemLp h (ENNReal.ofReal p) volume:=hhc.memLp_of_hasCompactSupport hhk
  have hh2:MemLp h 2 volume:=hhc.memLp_of_hasCompactSupport hhk
  let A:ℝ:=∫ x:U,‖g x‖^q
  have hA:0≤A:=integral_nonneg (fun x=>Real.rpow_nonneg (norm_nonneg _) _)
  have hGpos:0<‖hg.toLp g‖:=(mul_nonneg hC0 hNZ.le).trans_lt hRat
  have hGnorm:‖hg.toLp g‖=A^(1/q):=actual_Lp_norm_eq_power_root volume q (by linarith) g hg
  have hApos:0<A:=by
    by_contra hn
    have he:A=0:=le_antisymm (le_of_not_gt hn) hA
    rw [hGnorm,he,Real.zero_rpow (one_div_pos.mpr (by linarith:0<q)).ne'] at hGpos
    exact lt_irrefl _ hGpos
  have hp0:0<p:=lt_trans zero_lt_one (Real.holderConjugate_iff.mp hpq).1
  have hHnorm:‖hh.toLp h‖=A^(1/p) := by
    rw [actual_Lp_norm_eq_power_root volume p hp0 h hh]
    congr 1
    exact integral_congr_ae (Eventually.of_forall (fun x=>actual_Lp_norming_vector_conjugate_power q p hpq.symm (g x)))
  have hHpos:0<‖hh.toLp h‖:=hHnorm ▸ Real.rpow_pos_of_pos hApos _
  have hprod:‖hg.toLp g‖*‖hh.toLp h‖=A := by
    rw [hGnorm,hHnorm,←Real.rpow_add hApos]
    have he:1/q+1/p=1:=by simpa [one_div] using hpq.symm.inv_add_inv_eq_one
    rw [he,Real.rpow_one]
  have hD:=actual_Hodge_Lp_dual_agreement p q hpq hq f h hf hh hf2 hh2
  rw [hT] at hD
  have hInt:(∫ x:U,inner ℂ (hg.toLp g x) (h x))=(A:ℂ) := by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    exact actual_Lp_norming_vector_inner q (by linarith) (g x)
  rw [hInt] at hD
  have hB:=actual_holder_inner_integral_norm f (actualHodgeLpBelow p q hpq hq (hh.toLp h)) q p hpq.symm hf (Lp.memLp _)
  rw [hD,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA,Lp.toLp_coeFn] at hB
  refine ⟨h,hh,hhc,hhk,hh2,?_,?_,hHpos,?_⟩
  · intro x
    apply PiLp.ext
    intro S
    have hz:= congrArg (fun z:ActualExteriorSpace J=>z S) (hgr x)
    change ((h x S).im)=0
    change (((‖g x‖^(q-2):ℝ):ℂ)*g x S).im=0
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    change (g x S).im=0 at hz
    rw [hz]
    ring
  · intro x
    change ActualComplexExteriorDegree (r+1) ((‖g x‖^(q-2):ℝ)•g x)
    rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
    exact actual_complex_degree_smul _ _ (hgd x) _
  · by_contra hbad
    have hbad':‖actualHodgeLpBelow p q hpq hq (hh.toLp h)‖≤C*‖hh.toLp h‖:=le_of_not_gt hbad
    have hb:=mul_le_mul_of_nonneg_left hbad' hNZ.le
    have hr:=mul_lt_mul_of_pos_right hRat hHpos
    rw [hprod] at hr
    nlinarith

theorem actual_Hodge_Lp_below_sharp : ‖(actualHodgeLpBelow (n:=m+1) p q hpq hq:L→L[ℂ]L)‖=q-1 := by
  apply le_antisymm (actual_Hodge_Lp_below_upper p q hpq hq)
  by_contra hn
  obtain ⟨h,hh,_,_,_,_,_,_,hR⟩:=actual_Hodge_Lp_below_real_degree_lower m p q hpq hq 0 (Nat.zero_le m)
    ‖actualHodgeLpBelow (n:=m+1) p q hpq hq‖ (norm_nonneg _) (lt_of_not_ge hn)
  exact (not_lt_of_ge ((actualHodgeLpBelow p q hpq hq).le_opNorm (hh.toLp h))) hR

#print axioms IwaniecMartin.actual_Lp_norming_vector_continuous_above
#print axioms IwaniecMartin.actual_Hodge_Lp_below_real_degree_lower
#print axioms IwaniecMartin.actual_Hodge_Lp_below_sharp
end IwaniecMartin
