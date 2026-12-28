import ASEPActualPhysicalPairLog
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def tupleCloud {n:ℕ} (x:Fin n→Site):Finset Site:=Finset.univ.image x

theorem tupleCloud_mem {n:ℕ} (x:Fin n→Site) (z:Site):z∈tupleCloud x↔∃ i,x i=z:=by simp [tupleCloud]

theorem tupleCloud_card {n:ℕ} (x:Fin n→Site) (hx:Function.Injective x):(tupleCloud x).card=n:=by
  unfold tupleCloud;rw [Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin]

def tupleOrdering {n:ℕ} (x:Fin n→Site) (hx:Function.Injective x):Fin n≃{z:Site//z∈tupleCloud x}:=
  Equiv.ofBijective (fun i=>⟨x i,(tupleCloud_mem x _).2 ⟨i,rfl⟩⟩)
    ⟨fun _ _ h=>hx (congrArg Subtype.val h),fun z=>by obtain ⟨i,hi⟩:=(tupleCloud_mem x z.val).1 z.property;exact ⟨i,Subtype.ext hi⟩⟩

theorem tupleCloud_ofOrdering {n:ℕ} (B:Finset Site) (e:Fin n≃{z:Site//z∈B}):
    tupleCloud (fun i=>(e i).val)=B:=by
  ext z
  rw [tupleCloud_mem]
  constructor
  · rintro ⟨i,rfl⟩;exact (e i).property
  · intro hz
    obtain ⟨i,hi⟩:=e.surjective ⟨z,hz⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem tupleOrdering_card {n:ℕ} (B:Finset Site) (hc:B.card=n):
    Fintype.card (Fin n≃{z:Site//z∈B})=n.factorial:=by
  classical
  let e:Fin n≃{z:Site//z∈B}:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hc])
  rw [Fintype.card_equiv e,Fintype.card_fin]

def tupleZeroExtension {n:ℕ} (f:Finset Site→ℂ) (x:Fin n→Site):ℂ:=by
  classical exact if Function.Injective x then f (tupleCloud x)/(Real.sqrt (n.factorial:ℝ):ℂ) else 0

theorem tupleZeroExtension_normSq {n:ℕ} (f:Finset Site→ℂ) (x:Fin n→Site)
    (h:Function.Injective x):
    ‖tupleZeroExtension f x‖^2=‖f (tupleCloud x)‖^2/(n.factorial:ℝ):=by
  unfold tupleZeroExtension
  rw [if_pos h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by positivity)]

theorem tupleZeroExtension_orderMass {n:ℕ} (f:Finset Site→ℂ) (B:Finset Site) (hc:B.card=n):
    (∑ e:Fin n≃{z:Site//z∈B},‖tupleZeroExtension f (fun i=>(e i).val)‖^2)=‖f B‖^2:=by
  classical
  have he:∀ e:Fin n≃{z:Site//z∈B},‖tupleZeroExtension f (fun i=>(e i).val)‖^2=‖f B‖^2/(n.factorial:ℝ):=by
    intro e
    rw [tupleZeroExtension_normSq f _ (fun i j h=>e.injective (Subtype.ext h)),tupleCloud_ofOrdering]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,tupleOrdering_card B hc,nsmul_eq_mul]
  have h:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  field_simp

#print axioms tupleOrdering_card
#print axioms tupleZeroExtension_orderMass
end
end ASEPTwoPin
