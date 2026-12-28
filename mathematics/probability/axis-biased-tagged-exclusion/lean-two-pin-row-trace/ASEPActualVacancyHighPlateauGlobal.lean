import ASEPActualVacancyHighPlateau
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualVacancyHHRaise (ρ:ℝ) (c:ℕ→ℂ) (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) :ℕ→Finset Site→ℂ
  | 0=>0
  | m+1=>fun B=>actualVacancyHighPlateauCoeff ρ c m*actualHighDegreeOutput (m+1) (r (m+1))
      (actualPinCreation a (actualHighTaggedOutput r j u hu m))
      (actualPinCreation_l2 a _ (actualHighTaggedOutput_l2 r j u hu m)) B

def actualVacancyHHLower (ρ:ℝ) (c:ℕ→ℂ) (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site)
    (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2) (m:ℕ):Finset Site→ℂ:=
    fun B=>(-actualVacancyHighPlateauCoeff ρ c m)*actualHighDegreeOutput m (r m)
      (pinSlice a (actualHighTaggedOutput r j u hu (m+1)))
      (pinSlice_l2 _ a (actualHighTaggedOutput_l2 r j u hu (m+1))) B

theorem actualVacancyHHGlobalBound (ρ A R:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hA:0≤A) (hR:0<R)
    (c:ℕ→ℂ) (hc:∀ m,‖c m-c (m+1)‖≤A/(R*((m:ℝ)+1)))
    (r:ℕ→ℝ) (j:TaggedShiftKind) (a:Site) (u:ℕ→Finset Site→ℂ) (hu:∀n,Summable fun B=>‖u n B‖^2):
    (∑' n:ℕ,homogeneousSqMass n (fun B=>actualVacancyHHRaise ρ c r j a u hu n B+
      actualVacancyHHLower ρ c r j a u hu n B))≤
        256*ENNReal.ofReal ((A/R)^2)*(∑'n,complexExchangeEnergy n (u n)):=by
  let F:=fun n=>actualVacancyHHRaise ρ c r j a u hu n
  let G:=fun n=>actualVacancyHHLower ρ c r j a u hu n
  let E:=fun n=>complexExchangeEnergy n (u n)
  have hF: (∑' n,homogeneousSqMass n (F n))≤64*ENNReal.ofReal ((A/R)^2)*(∑'n,E n):=by
    have h0:homogeneousSqMass 0 (F 0)=0:=by unfold F actualVacancyHHRaise homogeneousSqMass;simp
    let f:=fun n=>homogeneousSqMass n (F n)
    have hs:Function.support f⊆{n:ℕ|0<n}:=by
      intro n hn
      by_contra he
      have h:n=0:=by simpa using he
      subst n;exact hn h0
    change (∑'n,f n)≤_
    rw [←tsum_subtype_eq_of_support_subset hs]
    let e:ℕ≃{n:ℕ//0<n}:=⟨fun k=>⟨k+1,by omega⟩,fun k=>k.val-1,by intro k;simp,by intro k;apply Subtype.ext;change k.val-1+1=k.val;omega⟩
    change (∑'n:{n:ℕ//0<n},f n.val)≤_
    rw [←e.tsum_eq (fun n=>f n.val),←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro m
    exact actualVacancyHighPlateauRaiseBound ρ A R hρ hρ1 hA hR c hc r j a u hu m
  have hG:(∑'n,homogeneousSqMass n (G n))≤64*ENNReal.ofReal ((A/R)^2)*(∑'n,E n):=by
    calc
      _≤64*ENNReal.ofReal ((A/R)^2)*(∑'n:ℕ,E (n+1)):=by
        rw [←ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro m
        exact actualVacancyHighPlateauLowerBound ρ A R hρ hρ1 hA hR c hc r j a u hu m
      _≤_:=mul_le_mul_left' (ENNReal.tsum_comp_le_tsum_of_injective (fun x y h=>by omega) E) _
  have hsum:=ENNReal.tsum_le_tsum (fun n=>homogeneousSqMass_add n (F n) (G n))
  change (∑'n,homogeneousSqMass n (fun B=>F n B+G n B))≤_
  apply hsum.trans
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_add]
  apply (mul_le_mul_left' (add_le_add hF hG) 2).trans
  ring_nf
  exact le_rfl

#print axioms actualVacancyHHGlobalBound
end
end ASEPTwoPin
