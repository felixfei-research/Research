import ASEPActualPalmDetourArrowReadout
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmDetourRawExact (ρ:ℝ) (p:Fin 4→ℝ) (i j:Fin 4) (hi:0<p i) (k:Fin 2):
    actualPalmDetourReadout p i j (actualPalmRawTagArrowField ρ p k)=
      (actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i)):ℂ)*(1-(ρ:ℂ)):=by
  have hi':(Real.sqrt (p i):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hi).ne'
  let e:=actualPalmDirection (actualNearestTagKind i)
  let w:=actualPalmDirection (actualNearestTagKind j)
  unfold actualPalmDetourReadout
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change (Real.sqrt (p i):ℂ)⁻¹*actualPalmRawTagArrowCoeff ρ p k (i,Sum.inr (),∅)+
    (Real.sqrt (p j):ℂ)⁻¹*actualPalmRawTagArrowCoeff ρ p k (j,Sum.inl e,∅)-
    (Real.sqrt (p i):ℂ)⁻¹*actualPalmRawTagArrowCoeff ρ p k (i,Sum.inl w,∅)-
    (Real.sqrt (p i):ℂ)⁻¹*actualPalmRawTagArrowCoeff ρ p k (i,Sum.inl (w-e),∅)-
    (Real.sqrt (p j):ℂ)⁻¹*actualPalmRawTagArrowCoeff ρ p k (j,Sum.inl (-e),∅)=_
  simp [actualPalmRawTagArrowCoeff,←mul_assoc,hi']

theorem actualPalmDetourGradientLimitZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i j:Fin 4)
    (hi:0<p i) (hj:0<p j) (hij:(i.val < 2 ∧ 2 ≤ j.val)∨(j.val < 2 ∧ 2 ≤ i.val))
    (a:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure) (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (a n)) atTop (𝓝 u)):
    actualPalmDetourReadout p i j u=0:=by
  have H:∀n,actualPalmDetourReadout p i j (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (a n))=0:=by
    intro n
    apply actualPalmDetourGradientEmptyCancellation ρ p i j hi hj hij ((a n).1.1:GlobalCloudL2)
    intro d
    rfl
  have HT:=((actualPalmDetourReadout p i j).continuous.tendsto u).comp hU
  change Tendsto (fun n=>actualPalmDetourReadout p i j (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (a n))) atTop (𝓝 (actualPalmDetourReadout p i j u)) at HT
  simp_rw [H] at HT
  exact tendsto_nhds_unique HT tendsto_const_nhds

theorem actualPalmDetourAxisSelect (p:Fin 4→ℝ) (hx:0<p 0+p 1) (hy:0<p 2+p 3):
    ∃i j:Fin 4,0<p i∧0<p j∧i.val < 2∧2 ≤ j.val:=by
  by_cases h0:0<p 0
  · by_cases h2:0<p 2
    · exact ⟨0,2,h0,h2,by decide,by decide⟩
    · exact ⟨0,3,h0,by linarith,by decide,by decide⟩
  · have h1:0<p 1:=by linarith
    by_cases h2:0<p 2
    · exact ⟨1,2,h1,h2,by decide,by decide⟩
    · exact ⟨1,3,h1,by linarith,by decide,by decide⟩

theorem actualPalmDetourAxisNonzero (i j:Fin 4) (hi:i.val < 2) (hj:2 ≤ j.val):
    actualPalmSiteAxis 0 (actualPalmDirection (actualNearestTagKind i))≠0∧
    actualPalmSiteAxis 1 (actualPalmDirection (actualNearestTagKind i))=0∧
    actualPalmSiteAxis 0 (actualPalmDirection (actualNearestTagKind j))=0∧
    actualPalmSiteAxis 1 (actualPalmDirection (actualNearestTagKind j))≠0:=by
  fin_cases i <;> fin_cases j <;> simp [actualPalmSiteAxis,actualNearestTagKind,actualPalmDirection] at hi hj ⊢

theorem actualPalmDetourStrictPositive (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (f g:ℕ→(actualPalmCylinderGraph ρ p).topologicalClosure) (u v:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (f n)) atTop (𝓝 u))
    (hV:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (g n)) atTop (𝓝 v))
    (a b:ℝ) (hab:a≠0∨b≠0):
    let U:=actualPalmRawTagArrowField ρ p 0+u
    let V:=actualPalmRawTagArrowField ρ p 1+v
    0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2:=by
  intro U V
  obtain ⟨i,j,hi,hj,hi2,hj2⟩:=actualPalmDetourAxisSelect p hx hy
  obtain ⟨hix,hiy,hjx,hjy⟩:=actualPalmDetourAxisNonzero i j hi2 hj2
  have H(i j:Fin 4)(hi:0<p i)(hj:0<p j)(hij:(i.val < 2 ∧ 2 ≤ j.val)∨(j.val < 2 ∧ 2 ≤ i.val)):
      actualPalmDetourReadout p i j ((a:ℂ) • U+(b:ℂ) • V)=
       (a:ℂ)*(actualPalmSiteAxis 0 (actualPalmDirection (actualNearestTagKind i)):ℂ)*(1-(ρ:ℂ))+
       (b:ℂ)*(actualPalmSiteAxis 1 (actualPalmDirection (actualNearestTagKind i)):ℂ)*(1-(ρ:ℂ)):=by
    unfold U V
    simp only [map_add,map_smul,smul_eq_mul,actualPalmDetourRawExact ρ p i j hi,
      actualPalmDetourGradientLimitZero ρ hρ hρ1 p hp hpos i j hi hj hij f u hU,
      actualPalmDetourGradientLimitZero ρ hρ hρ1 p hp hpos i j hi hj hij g v hV,add_zero]
    ring
  have hρC:(1:ℂ)-(ρ:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hρ1).ne'
  have hz:(a:ℂ) • U+(b:ℂ) • V≠0:=by
    intro heq
    rcases hab with ha|hb
    · have H1:=H i j hi hj (Or.inl ⟨hi2,hj2⟩)
      rw [heq,map_zero,hiy] at H1
      simp at H1
      exact H1.elim (fun h=>h.elim ha hix) hρC
    · have H1:=H j i hj hi (Or.inr ⟨hi2,hj2⟩)
      rw [heq,map_zero,hjx] at H1
      simp at H1
      exact H1.elim (fun h=>h.elim hb hjy) hρC
  have h:=sq_pos_of_pos (norm_pos_iff.mpr hz)
  simp only [norm_add_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left,inner_smul_right] at h
  change 0<a^2*‖U‖^2+2*((b:ℂ)*(star (a:ℂ)*inner ℂ U V)).re+b^2*‖V‖^2 at h
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero] at h
  linarith only [h]
#print axioms actualPalmDetourRawExact
#print axioms actualPalmDetourGradientLimitZero
#print axioms actualPalmDetourAxisSelect
#print axioms actualPalmDetourAxisNonzero
#print axioms actualPalmDetourStrictPositive
end
end ASEPTwoPin
