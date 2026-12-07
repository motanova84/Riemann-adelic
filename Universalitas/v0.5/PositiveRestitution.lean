import Mathlib

namespace QCAL.UniversalitasV05

def spectralDefect (p z : ℝ) : ℝ := (p*z)^2
def dynamicDefect (P D : ℝ) : ℝ := max 0 (P-D)
def jointDefect (p z P D : ℝ) : ℝ :=
  spectralDefect p z + dynamicDefect P D

theorem spectral_nonnegative (p z : ℝ) :
    0 ≤ spectralDefect p z := sq_nonneg _

theorem dynamic_nonnegative (P D : ℝ) :
    0 ≤ dynamicDefect P D := le_max_left _ _

theorem spectral_zero (p z : ℝ) (hp : p ≠ 0) :
    spectralDefect p z = 0 ↔ z = 0 := by
  constructor
  · intro h
    change (p*z)^2 = 0 at h
    have hm : p*z = 0 := by nlinarith
    exact (mul_eq_zero.mp hm).resolve_left hp
  · intro h
    simp [spectralDefect, h]

theorem dynamic_zero (P D : ℝ) :
    dynamicDefect P D = 0 ↔ P ≤ D := by
  unfold dynamicDefect
  constructor
  · intro h
    have hm : P-D ≤ max 0 (P-D) := le_max_right _ _
    linarith
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

theorem joint_zero (p z P D : ℝ) (hp : p ≠ 0) :
    jointDefect p z P D = 0 ↔ z = 0 ∧ P ≤ D := by
  constructor
  · intro h
    unfold jointDefect at h
    have hr := spectral_nonnegative p z
    have hs := dynamic_nonnegative P D
    exact ⟨(spectral_zero p z hp).mp (by linarith),
      (dynamic_zero P D).mp (by linarith)⟩
  · rintro ⟨hz, hPD⟩
    simp [jointDefect, (spectral_zero p z hp).mpr hz,
      (dynamic_zero P D).mpr hPD]

theorem energy_control (dE P D : ℝ)
    (hb : dE + D ≤ P) (hc : P ≤ D) : dE ≤ 0 := by
  linarith

theorem positive_representation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : ℝ) (x : H) (h : W = ‖x‖^2) : 0 ≤ W := by
  rw [h]
  exact sq_nonneg _

theorem independent_bridge_impossible (p : ℝ) (hp : p ≠ 0)
    (P D : ℝ) (h : ∀ z : ℝ, (z*p)^2 ≤ 0 ↔ P ≤ D) :
    False := by
  have hd : P ≤ D := (h 0).mp (by simp)
  have hh := (h 1).mpr hd
  simp at hh
  have hz : p = 0 := by nlinarith
  exact hp hz

end QCAL.UniversalitasV05
