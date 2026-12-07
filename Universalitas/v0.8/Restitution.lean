import Mathlib
namespace QCAL.UniversalitasV08
theorem geometry_core (v x y : ℝ) (hx : x = 1) (hxy : x*y = 1) :
    Real.exp (-v/2) * Real.exp (v/2) = 1 ∧ x = 1 ∧ y = 1 := by
  refine ⟨?_, hx, ?_⟩
  · rw [← Real.exp_add, show -v/2+v/2 = 0 by ring, Real.exp_zero]
  · simpa [hx] using hxy
theorem norm_positive {H : Type*} [NormedAddCommGroup H] (ψ : H) :
    0 ≤ ‖ψ‖ ^ 2 := sq_nonneg _
theorem absorption (d a : ℝ) (ha : 0 ≤ a) (hd : a ≤ d) :
    0 ≤ d-a ∧ d-a ≤ d := by constructor <;> linarith
theorem full_absorption (d a : ℝ) : d-a = 0 ↔ a = d := by
  constructor <;> intro h <;> linarith
theorem transfer (R S c C : ℝ) (hc : 0 < c) (hr : 0 ≤ R)
    (hl : c*R ≤ S) (hu : S ≤ C*R) : R = 0 ↔ S = 0 := by
  constructor
  · intro h; rw [h, mul_zero] at hl hu; linarith
  · intro h
    by_contra hn
    have hp : 0 < R := lt_of_le_of_ne hr (Ne.symm hn)
    have hh := mul_pos hc hp
    linarith
end QCAL.UniversalitasV08
