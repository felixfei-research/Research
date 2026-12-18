import CDBipMomentVector
noncomputable section
namespace CDBipartite
set_option maxHeartbeats 800000

def monom000 : V25 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom000_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom000 (feat x y z) = 1 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = 1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = 1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom001 : V25 := ![0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom001_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom001 (feat x y z) = z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,1,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom002 : V25 := ![1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]
theorem monom002_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom002 (feat x y z) = z^2 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨-1,0,0,0,0,0,0⟩,⟨-1,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = z^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = z^2 - ((1)*(1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom003 : V25 := ![0,0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0]
theorem monom003_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom003 (feat x y z) = z^3 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,1,0,0,0⟩,⟨0,0,0,-1,0,0,0⟩,⟨0,0,0,-1,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = z^3
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = z^3 - ((1)*(z^1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom004 : V25 := ![1,0,0,0,0,0,0,-2,0,0,0,0,0,0,-2,0,0,0,0,0,0,1,2,1,0]
theorem monom004_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom004 (feat x y z) = z^4 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨-2,0,0,0,0,0,0⟩,⟨-2,0,0,0,0,0,0⟩,1,2,1,0⟩ : Coeff).val x y z = z^4
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = z^4 - ((1)*(z^2)+(-1)*(x^2)+(-1)*(y^2)+(3)*(1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom010 : V25 := ![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom010_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom010 (feat x y z) = y^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = y^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom011 : V25 := ![0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom011_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom011 (feat x y z) = y^1*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = y^1*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^1*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom012 : V25 := ![0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0]
theorem monom012_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom012 (feat x y z) = y^1*z^2 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,1,0,0,0,0⟩,⟨0,0,-1,0,0,0,0⟩,⟨0,0,-1,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = y^1*z^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^1*z^2 - ((1)*(y^1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom013 : V25 := ![0,0,0,0,0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0]
theorem monom013_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom013 (feat x y z) = y^1*z^3 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,-1⟩,⟨0,0,0,0,0,0,-1⟩,0,0,0,0⟩ : Coeff).val x y z = y^1*z^3
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^1*z^3 - ((1)*(y^1*z^1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom020 : V25 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0]
theorem monom020_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom020 (feat x y z) = y^2 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = y^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^2 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom021 : V25 := ![0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
theorem monom021_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom021 (feat x y z) = y^2*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,1,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,1,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = y^2*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^2*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom022 : V25 := ![1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0]
theorem monom022_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom022 (feat x y z) = y^2*z^2 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨-1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,-1,-1,0⟩ : Coeff).val x y z = y^2*z^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^2*z^2 - ((1)*(y^2))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom030 : V25 := ![0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]
theorem monom030_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom030 (feat x y z) = y^3 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = y^3
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^3 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom031 : V25 := ![0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]
theorem monom031_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom031 (feat x y z) = y^3*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,1⟩,0,0,0,0⟩ : Coeff).val x y z = y^3*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^3*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom040 : V25 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,1,0]
theorem monom040_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom040 (feat x y z) = y^4 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0⟩,0,0,1,0⟩ : Coeff).val x y z = y^4
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = y^4 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom100 : V25 := ![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom100_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom100 (feat x y z) = x^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom101 : V25 := ![0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom101_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom101 (feat x y z) = x^1*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom102 : V25 := ![0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0]
theorem monom102_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom102 (feat x y z) = x^1*z^2 := by
  rw [paired_is_actual]
  change (⟨⟨0,1,0,0,0,0,0⟩,⟨0,-1,0,0,0,0,0⟩,⟨0,-1,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*z^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*z^2 - ((1)*(x^1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom103 : V25 := ![0,0,0,0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0]
theorem monom103_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom103 (feat x y z) = x^1*z^3 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,-1,0⟩,⟨0,0,0,0,0,-1,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*z^3
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*z^3 - ((1)*(x^1*z^1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom110 : V25 := ![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom110_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom110 (feat x y z) = x^1*y^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*y^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*y^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom111 : V25 := ![-1,-1,-1,-1,-1,-1,-1,0,(1/2),0,(-1/2),(1/2),0,(-1/2),0,0,(1/2),(-1/2),(1/2),(-1/2),0,0,0,0,(1/2)]
theorem monom111_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom111 (feat x y z) = x^1*y^1*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨-1,-1,-1,-1,-1,-1,-1⟩,⟨0,(1/2),0,(-1/2),(1/2),0,(-1/2)⟩,⟨0,0,(1/2),(-1/2),(1/2),(-1/2),0⟩,0,0,0,(1/2)⟩ : Coeff).val x y z = x^1*y^1*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*y^1*z^1 - (((-1/2))*(1)+((-1/2))*(y^1)+((-1/2))*(x^1)+((-1/2))*(x^1*y^1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom112 : V25 := ![0,0,0,0,1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0]
theorem monom112_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom112 (feat x y z) = x^1*y^1*z^2 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,-1,0,0⟩,⟨0,0,0,0,-1,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*y^1*z^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*y^1*z^2 - ((1)*(x^1*y^1))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom120 : V25 := ![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
theorem monom120_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom120 (feat x y z) = x^1*y^2 := by
  rw [paired_is_actual]
  change (⟨⟨0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*y^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*y^2 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom121 : V25 := ![0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0]
theorem monom121_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom121 (feat x y z) = x^1*y^2*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,1,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*y^2*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*y^2*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom130 : V25 := ![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0]
theorem monom130_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom130 (feat x y z) = x^1*y^3 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,1,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^1*y^3
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^1*y^3 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom200 : V25 := ![1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom200_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom200 (feat x y z) = x^2 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^2 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom201 : V25 := ![0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom201_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom201 (feat x y z) = x^2*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,1,0,0,0⟩,⟨0,0,0,1,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^2*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^2*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom202 : V25 := ![1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,-1,0,0]
theorem monom202_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom202 (feat x y z) = x^2*z^2 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨-1,0,0,0,0,0,0⟩,-1,-1,0,0⟩ : Coeff).val x y z = x^2*z^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^2*z^2 - ((1)*(x^2))*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom210 : V25 := ![0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom210_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom210 (feat x y z) = x^2*y^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,1,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^2*y^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^2*y^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom211 : V25 := ![0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]
theorem monom211_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom211 (feat x y z) = x^2*y^1*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,1⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^2*y^1*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^2*y^1*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom220 : V25 := ![1,0,0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0]
theorem monom220_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom220 (feat x y z) = x^2*y^2 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩,0,1,0,0⟩ : Coeff).val x y z = x^2*y^2
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^2*y^2 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom300 : V25 := ![0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom300_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom300 (feat x y z) = x^3 := by
  rw [paired_is_actual]
  change (⟨⟨0,1,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^3
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^3 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom301 : V25 := ![0,0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom301_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom301 (feat x y z) = x^3*z^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,1,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^3*z^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^3*z^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom310 : V25 := ![0,0,0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]
theorem monom310_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom310 (feat x y z) = x^3*y^1 := by
  rw [paired_is_actual]
  change (⟨⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,1,0,0⟩,⟨0,0,0,0,0,0,0⟩,0,0,0,0⟩ : Coeff).val x y z = x^3*y^1
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^3*y^1 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]


def monom400 : V25 := ![1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
theorem monom400_eq (x y z : ℝ) (h : SphereQuartic x y z) :
    pair25 monom400 (feat x y z) = x^4 := by
  rw [paired_is_actual]
  change (⟨⟨1,0,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,1,0,0,0⟩ : Coeff).val x y z = x^4
  have hh : x^2+y^2+z^2-3=0 := sub_eq_zero.mpr h
  calc
    _ = x^4 - (0)*(x^2+y^2+z^2-3) := by
      unfold Coeff.val Base.val q H
      ring
    _ = _ := by rw [hh,mul_zero,sub_zero]

end CDBipartite
