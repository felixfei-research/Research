import ASEPActualVacancyHighPlateauGlobal
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualVacancyDegreeScalarCommutator (ρ:ℝ) (a:Site) (c:ℕ→ℂ) (V:ℕ→Finset Site→ℂ) (n:ℕ) (B:Finset Site):
    actualVacancyDegreeOutput ρ a (fun m X=>c m*V m X) n B-c n*actualVacancyDegreeOutput ρ a V n B=
      -(Real.sqrt (ρ*(1-ρ)):ℂ)*(c (n-1)-c n)*actualPinCreation a (V (n-1)) B-
      (Real.sqrt (ρ*(1-ρ)):ℂ)*(c (n+1)-c n)*pinSlice a (V (n+1)) B:=by
  unfold actualVacancyDegreeOutput
  by_cases h:a∈B
  · simp [actualPinCreation,pinSlice,h,Finset.notMem_erase a B,Finset.insert_erase h]
    ring
  · simp [actualPinCreation,pinSlice,h]
    ring

def actualVacancyHighScalarCommutator (ρ:ℝ) (a:Site) (c:ℕ→ℂ) (V:ℕ→Finset Site→ℂ) (n:ℕ):Finset Site→ℂ:=
    fun B=>actualVacancyDegreeOutput ρ a (fun m X=>c m*V m X) n B-c n*actualVacancyDegreeOutput ρ a V n B

theorem actualVacancyHighScalarCommutator_l2 (ρ:ℝ) (a:Site) (c:ℕ→ℂ) (V:ℕ→Finset Site→ℂ)
    (hV:∀n,Summable fun B=>‖V n B‖^2) (n:ℕ):
    Summable fun B=>‖actualVacancyHighScalarCommutator ρ a c V n B‖^2:=
  actualL2_sub _ _ (actualVacancyDegreeOutput_l2 ρ a _ (fun m=>actualL2_scale (c m) _ (hV m)) n)
    (actualL2_scale (c n) _ (actualVacancyDegreeOutput_l2 ρ a V hV n))

theorem actualVacancyHighScalarCommutatorMass (ρ A R:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hA:0≤A) (hR:0<R)
    (c:ℕ→ℂ) (hc:∀ m,‖c m-c (m+1)‖≤A/(R*((m:ℝ)+1)))
    (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2):
    (∑'n:ℕ,homogeneousSqMass n (actualHighDegreeOutput n (r n)
      (actualVacancyHighScalarCommutator ρ a c (actualHighTaggedOutput r j u hu) n)
      (actualVacancyHighScalarCommutator_l2 ρ a c _ (actualHighTaggedOutput_l2 r j u hu) n)))≤
      256*ENNReal.ofReal ((A/R)^2)*(∑'n,complexExchangeEnergy n (u n)):=by
  let H:=actualHighTaggedOutput r j u hu
  let hH:=actualHighTaggedOutput_l2 r j u hu
  let E:=fun n=>complexExchangeEnergy n (u n)
  let Z:=fun n=>actualHighDegreeOutput n (r n) (actualVacancyHighScalarCommutator ρ a c H n)
      (actualVacancyHighScalarCommutator_l2 ρ a c H hH n)
  let f:=fun n=>homogeneousSqMass n (Z n)
  have h0:f 0=0:=by unfold f Z actualHighDegreeOutput homogeneousSqMass;simp
  have hs:Function.support f⊆{n:ℕ|0<n}:=by
    intro n hn
    by_contra he
    have h:n=0:=by simpa using he
    subst n;exact hn h0
  have hbound:∀ m:ℕ,f (m+1)≤128*ENNReal.ofReal ((A/R)^2)*(E m+E (m+2)):=by
    intro m
    let z:=actualVacancyHighPlateauCoeff ρ c m
    let z':=-actualVacancyHighPlateauCoeff ρ c (m+1)
    have he:actualVacancyHighScalarCommutator ρ a c H (m+1)=
      (fun B=>z*actualPinCreation a (H m) B+z'*pinSlice a (H (m+2)) B):=by
      funext B
      unfold actualVacancyHighScalarCommutator
      rw [actualVacancyDegreeScalarCommutator]
      unfold z z' actualVacancyHighPlateauCoeff
      rw [show m+1-1=m by omega]
      ring
    change homogeneousSqMass (m+1) (Z (m+1))≤_
    apply (actualHighDegreeOutput_mass _ _ _ _).trans
    rw [he]
    apply (mul_le_mul_left' (homogeneousSqMass_add _ _ _) 4).trans
    rw [actualHomogeneousMassScale,actualHomogeneousMassScale,norm_neg]
    have h1:ENNReal.ofReal (‖z‖^2)*homogeneousSqMass (m+1) (actualPinCreation a (H m))≤
      16*ENNReal.ofReal ((A/R)^2)*E m:=by
      apply (mul_le_mul_left' (actualPinCreation_mass m a _) _).trans
      apply (mul_le_mul_left' (actualHighTaggedOutputMass j m (r m) (u m) (hu m)) _).trans
      have hh:ENNReal.ofReal (‖z‖^2)*(m:ℝ≥0∞)≤ENNReal.ofReal ((A/R)^2):=by
        apply le_trans _ (actualVacancyHighPlateauCoeffBound ρ A R hρ hρ1 hA hR c hc m)
        gcongr
        exact_mod_cast (show m≤m+1 by omega)
      calc
        _=16*(ENNReal.ofReal (‖z‖^2)*(m:ℝ≥0∞))*E m:=by ring
        _≤_:=mul_le_mul_right' (mul_le_mul_left' hh _) _
    have h2:ENNReal.ofReal (‖actualVacancyHighPlateauCoeff ρ c (m+1)‖^2)*homogeneousSqMass (m+1) (pinSlice a (H (m+2)))≤
      16*ENNReal.ofReal ((A/R)^2)*E (m+2):=by
      apply (mul_le_mul_left' (actualVacancyPinSliceMass (m+1) a _) _).trans
      apply (mul_le_mul_left' (actualHighTaggedOutputMass j (m+2) (r (m+2)) (u (m+2)) (hu (m+2))) _).trans
      have hh:=actualVacancyHighPlateauCoeffBound ρ A R hρ hρ1 hA hR c hc (m+1)
      calc
        _=16*(ENNReal.ofReal (‖actualVacancyHighPlateauCoeff ρ c (m+1)‖^2)*((m+2:ℕ):ℝ≥0∞))*E (m+2):=by ring
        _≤_:=mul_le_mul_right' (mul_le_mul_left' hh _) _
    apply (mul_le_mul_left' (mul_le_mul_left' (add_le_add h1 h2) 2) 4).trans
    ring_nf
    exact le_rfl
  change (∑'n,f n)≤_
  rw [←tsum_subtype_eq_of_support_subset hs]
  let e:ℕ≃{n:ℕ//0<n}:=⟨fun k=>⟨k+1,by omega⟩,fun k=>k.val-1,by intro k;simp,by intro k;apply Subtype.ext;change k.val-1+1=k.val;omega⟩
  change (∑'n:{n:ℕ//0<n},f n.val)≤_
  rw [←e.tsum_eq (fun n=>f n.val)]
  apply (ENNReal.tsum_le_tsum hbound).trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
  have hE2:(∑'m:ℕ,E (m+2))≤(∑'m,E m):=ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) E
  apply (mul_le_mul_left' (add_le_add_left hE2 _) _).trans
  ring_nf
  exact le_rfl

#print axioms actualVacancyDegreeScalarCommutator
#print axioms actualVacancyHighScalarCommutatorMass
end
end ASEPTwoPin
