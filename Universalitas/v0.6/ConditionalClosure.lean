import Mathlib
namespace QCAL.UniversalitasV06
structure WeilBalance where
  spectral : ℝ
  archimedean : ℝ
  arithmetic : ℝ
  identity : spectral = archimedean - arithmetic
theorem weil_reorder (W : WeilBalance) :
    W.spectral + W.arithmetic = W.archimedean := by
  linarith [W.identity]
theorem logarithmic_weight (x : ℝ) (hx : 0 < x) :
    Real.exp (-(Real.log x)/2) * Real.exp ((Real.log x)/2) = 1 := by
  rw [← Real.exp_add]
  rw [show -(Real.log x)/2 + Real.log x/2 = 0 by ring, Real.exp_zero]
theorem absorption_balance (rate P D A : ℝ)
    (hb : rate + D ≤ P - A) (ha : P-D ≤ A) : rate ≤ 0 := by
  linarith
theorem critical_confinement (phi z : ℝ) (hp : phi ≠ 0)
    (h : (z*phi)^2 ≤ 0) : z = 0 := by
  have hm : z*phi = 0 := by nlinarith [sq_nonneg (z*phi)]
  exact (mul_eq_zero.mp hm).resolve_right hp
theorem conditional_joint (phi z rate P D A : ℝ)
    (hp : phi ≠ 0) (hz : (z*phi)^2 ≤ 0)
    (hb : rate+D ≤ P-A) (ha : P-D ≤ A) :
    z = 0 ∧ rate ≤ 0 :=
  ⟨critical_confinement phi z hp hz, absorption_balance rate P D A hb ha⟩
theorem cubic_obstruction (P D : ℝ) (hp : 0 < P) (hd : 0 ≤ D) :
    ∃ a : ℝ, 0 < a ∧ a^3*P > a^2*D := by
  let a := D/P+1
  have ha : 0 < a := by
    dsimp [a]
    linarith [div_nonneg hd hp.le]
  have h : a*P-D = P := by
    dsimp [a]
    field_simp [ne_of_gt hp] <;> ring
  refine ⟨a, ha, ?_⟩
  have hh := mul_pos (pow_pos ha 2) hp
  calc
    a^2*D < a^2*D+a^2*P := by linarith
    _ = a^3*P := by linear_combination -a^2*h
end QCAL.UniversalitasV06
