import New.Data.DataExist

/-! Phase 2: transport diagonal existence without rebuilding the host.
    All geometric and prime-window witnesses are retained. -/

open Real Filter Finset

noncomputable section

namespace Data

def increaseArithmeticScale {P} (D : Data P) (X : ℝ)
    (hYX : D.logY ≤ X) (hXY : X ≤ 2 * D.logY)
    (hXX : D.logX ≤ X) (hwindow : 1e6 * X ≤ D.logX₁) : Data P :=
  { D with
    logX := X
    s_le := by linarith [D.s_le]
    scale := ⟨D.scale.1, D.scale.2.1.trans hXX, hwindow,
      D.scale.2.2.2.1, D.scale.2.2.2.2⟩
    geom_scale := ⟨D.geom_scale.1, hYX, hXY⟩ }

end Data

/-- Existence at fixed geometric exponent q in [1/2,1].
    The arithmetic exponent epsilon is fixed independently. -/
lemma exists_data_two_scale (P : Parameters) {ε q : ℝ}
    (e0 : 0 < ε / 6) (qlo : 1 / 2 ≤ q) (qhi : q ≤ 1)
    (e1 : ε / q < 1 / 100) :
    ∀ᶠ x in atTop, ∃ D : Data P,
      D.x = x ∧ D.logY = q * log x ∧
      log D.x₁ = x ^ (ε / 6) ∧ (1e6 * log x) ^ 2 ≤ log D.x₁ ∧
      log (log D.b) = ε * log x ∧ towerDeg D.s / log D.b ≤ #D.thick := by
  have hq : 0 < q := by linarith
  have hε : 0 < ε := by linarith
  have H := exists_data P (ε := ε / q) (by positivity) e1
  rw [← map_exp_atTop, eventually_map] at H ⊢
  have Hq := (tendsto_id.const_mul_atTop (r := q) hq).eventually H
  have E := tendsto_exp_mul_div_rpow_atTop 2 _ e0 (mem_atTop (1e12 : ℝ))
  filter_upwards [Hq, E, mem_atTop (2 : ℝ)] with X
    ⟨D, hx, hy, h1, _, hb, ht⟩ hE hX
  simp only [id_eq] at hx hy h1 hb ht
  have hx' : D.logX = q * X := by
    simpa only [Data.x, log_exp] using congrArg log hx
  have hy' : D.logY = q * X := by simpa only [log_exp] using hy
  have h1' : D.logX₁ = exp (ε / 6 * X) := by
    rw [log_exp, ← exp_mul] at h1
    rw [h1]
    congr 1
    field_simp
  have hb' : log (log D.b) = ε * X := by
    simp only [Data.b, log_exp] at hb ⊢
    rw [hb]
    field_simp
  have hX0 : 0 ≤ X := by linarith
  have hYX : q * X ≤ X := by simpa using mul_le_mul_of_nonneg_right qhi hX0
  have hXY : X ≤ 2 * (q * X) := by
    nlinarith only [mul_le_mul_of_nonneg_right qlo hX0]
  have hX2 : (1e6 * X)^2 ≤ D.logX₁ := by
    rw [h1']
    have hE' : (1e12 : ℝ) ≤ exp (ε / 6 * X) / X ^ (2 : ℕ) := by
      simpa [rpow_natCast, mul_comm X] using hE
    have hh := (le_div_iff₀ (show 0 < X ^ (2 : ℕ) by positivity)).1 hE'
    nlinarith only [hh]
  have hw : 1e6 * X ≤ D.logX₁ := by
    nlinarith only [hX2, hX, mul_nonneg (show 0 ≤ X - 2 by linarith) hX0]
  let D' := D.increaseArithmeticScale X
    (by rw [hy']; exact hYX) (by rw [hy']; exact hXY)
    (by rw [hx']; exact hYX) hw
  refine ⟨D', rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [D', Data.increaseArithmeticScale] using hy'
  · simpa [D', Data.increaseArithmeticScale, ← exp_mul] using (h1'.trans (by rw [mul_comm (ε / 6) X]))
  · simpa [D', Data.increaseArithmeticScale] using hX2
  · simpa [D', Data.increaseArithmeticScale] using hb'
  · simpa [D', Data.increaseArithmeticScale] using ht
