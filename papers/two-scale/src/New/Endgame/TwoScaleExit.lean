import New.Endgame.TwoScaleStar
import New.Data.TwoScaleExist
import New.Endgame.OneSidedCriterion

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

lemma eventually_primeError_two_scale (P : Parameters) {ε q : ℝ}
    (e0 : 0 < ε / 6) (qlo : 1 / 2 ≤ q) (qhi : q ≤ 1)
    (e1 : ε / q < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε - q / 2) := by
  filter_upwards [exists_data_two_scale P e0 qlo qhi e1, tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
    0).coprime_mul_right).exists_window_sub_mul_le (isPolar_primeError PrimeSevenModEight.mod_eight
    P.d.coprime_one_left))] with x ⟨D, _, hy, _, l, e, H'⟩ W
  subst x; simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  -- move `log x₁` to a point `u` of the window where `R_{N₀} - (#tops / #thick) R₁ ≤ x ^ (-10⁶)`
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  calc primeError P.d P.N₀ D.x = D'.m * D'.remainder / D'.m / D'.a / #D.thick + (primeError P.d P.N₀
      D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by simp [remainder_eq, tops,
      card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick + exp
      (-(1e6 * D.logX)) := by grw [star_inequality, w]
    -- the first term is `f log⁵ b / (m #thick) ≤ φ(N₀) log⁶ b / √x`, and `log b = x ^ ε`
    _ ≤ _ := D'.le_of_hasLogBound (by
      have hy' : D'.logY = q * D'.logX := hy
      have he' : log D'.logB = ε * D'.logX := e
      have hq : 0 < q := by linarith
      have hε : ε < 1 / 100 := by
        have h := (div_lt_iff₀ hq).1 e1
        linarith
      grind [D'.geom_scale, D'.scale])

