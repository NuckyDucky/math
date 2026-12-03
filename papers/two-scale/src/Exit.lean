import Scalar
import New.Data.TwoScaleExist
import New.Endgame.OneSidedCriterion

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

lemma eventually_primeError_from_collective (P : Parameters) {ε q : ℝ}
    (e0 : 0 < ε / 6) (qlo : 1 / 2 ≤ q) (qhi : q ≤ 1)
    (e1 : ε / q < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (6 * ε - q / 2) := by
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
    _ ≤ 67 * D'.logB * D'.budget / D'.m / D'.a / #D.thick + exp
      (-(1e6 * D.logX)) := by grw [Data.collective_sixtyseven, w]
    -- Absorb the fixed constants into an extra power of x.
    _ ≤ _ := D'.le_of_hasLogBound (by
      have hy' : D'.logY = q * D'.logX := hy
      have he' : log D'.logB = ε * D'.logX := e
      have hq : 0 < q := by linarith
      have hε : ε < 1 / 100 := by
        have h := (div_lt_iff₀ hq).1 e1
        linarith
      grind [D'.geom_scale, D'.scale])

/-- The sharper scalar comparison holds uniformly along the supplied family. -/
theorem eventually_collective_twenty_three (P : Parameters) {ε q η : ℝ}
    (e0 : 0 < ε / 6) (qlo : 1 / 2 ≤ q) (qhi : q ≤ 1)
    (e1 : ε / q < 1 / 100) (hη : 0 < η) :
    ∀ᶠ x in atTop, ∃ D : Data P,
      D.x = x ∧ D.logY = q * log x ∧ log D.logB = ε * log x ∧
      towerDeg D.s / D.logB ≤ #D.thick ∧
      D.m * D.remainder ≤ (23 + η) * (D.logB * D.budget) := by
  have hε : 0 < ε := by linarith
  have hB : Tendsto (fun x : ℝ => exp (ε * log x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop hε)
  filter_upwards [exists_data_two_scale P e0 qlo qhi e1,
      hB.eventually (Data.eventually_collective_twenty_three P hη)] with x
    ⟨D, hx, hy, _, _, hb, ht⟩ hs
  have hlog : log D.logB = ε * log x := by simpa [Data.b] using hb
  have hBval : D.logB = exp (ε * log x) := by
    rw [← hlog, exp_log (show 0 < D.logB from HasLogBound.pos D)]
  exact ⟨D, hx, hy, hlog, by simpa [Data.b] using ht, hs D hBval⟩

/-- The analytic window transfers the sharp collective bound to prime error. -/
theorem eventually_primeError_twenty_three (P : Parameters) {ε q η : ℝ}
    (e0 : 0 < ε / 6) (qlo : 1 / 2 ≤ q) (qhi : q ≤ 1)
    (e1 : ε / q < 1 / 100) (hη : 0 < η) :
    ∀ᶠ x in atTop, ∃ D : Data P,
      D.x = x ∧ D.logY = q * log x ∧ log D.logB = ε * log x ∧
      towerDeg D.s / D.logB ≤ #D.thick ∧
      primeError P.d P.N₀ x ≤
        (23 + η) * (D.logB * D.budget) / D.m / D.a / #D.thick +
          exp (-(1e6 * log x)) := by
  have hε : 0 < ε := by linarith
  have hB : Tendsto (fun x : ℝ => exp (ε * log x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop hε)
  filter_upwards [exists_data_two_scale P e0 qlo qhi e1,
    hB.eventually (Data.eventually_collective_twenty_three P hη),
    tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
      ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
        0).coprime_mul_right).exists_window_sub_mul_le
        (isPolar_primeError PrimeSevenModEight.mod_eight P.d.coprime_one_left))] with x
      ⟨D, hx, hy, _, l, e, H'⟩ hs W
  subst x
  simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  have hlog : log D'.logB = ε * D'.logX := by simpa [D', Data.b] using e
  have hBval : D'.logB = exp (ε * D.logX) := by
    rw [← hlog, exp_log (show 0 < D'.logB from HasLogBound.pos D')]
  have hsharp := hs D' hBval
  refine ⟨D', rfl, ?_, ?_, ?_, ?_⟩
  · simpa [D', Data.x] using hy
  · simpa [Data.x] using hlog
  · simpa [D', Data.b] using H'
  · calc primeError P.d P.N₀ D'.x = D'.m * D'.remainder / D'.m / D'.a / #D'.thick +
        (primeError P.d P.N₀ D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by
          simp [remainder_eq, tops, card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt]
      _ ≤ _ := by grw [hsharp, w]

/-- Convert the thick-set density and lift-count bounds into the power of x. -/
theorem Data.sharp_scale_bound {P : Parameters} (D : Data P) {ε q : ℝ}
    (hy : D.logY = q * log D.x) (he : log D.logB = ε * log D.x)
    (ht : towerDeg D.s / D.logB ≤ #D.thick) :
    (D.logB * D.budget) / D.m / D.a / #D.thick ≤
      P.N₀.totient * D.x ^ (5 * ε - q / 2) := by
  have hB : 0 < D.logB := HasLogBound.pos D
  have ha : (0 : ℝ) < D.a := HasLogBound.pos D
  have hm : (0 : ℝ) < D.m := HasLogBound.pos D
  have hu : (0 : ℝ) < towerDeg D.s := HasLogBound.pos D
  have hT : (0 : ℝ) < #D.thick := lt_of_lt_of_le (div_pos hu hB) ht
  have hφ : (0 : ℝ) ≤ P.N₀.totient := Nat.cast_nonneg _
  have hx : 0 < D.x := exp_pos _
  have hbeq : D.logB = D.x ^ ε := by
    rw [Real.rpow_def_of_pos hx, mul_comm, ← he, exp_log hB]
  have hmlo : D.x ^ (q / 2) ≤ D.m := by
    have h := D.m_mem.1
    rw [Real.rpow_def_of_pos hx]
    convert h using 2
    rw [hy]
    ring
  have hT' : (towerDeg D.s : ℝ) ≤ (#D.thick : ℝ) * D.logB := (div_le_iff₀ hB).1 ht
  have hf : (D.f : ℝ) = (towerDeg D.s : ℝ) * P.N₀.totient := by
    exact_mod_cast P.card_infinitePlace_E D.s
  have hdensity : (D.f : ℝ) / #D.thick ≤ P.N₀.totient * D.logB := by
    apply (div_le_iff₀ hT).2
    rw [hf]
    nlinarith [mul_nonneg hφ (sub_nonneg.mpr hT')]
  have hfrac : (D.logB * D.budget) / D.m / D.a / #D.thick ≤
      P.N₀.totient * D.logB ^ 5 / D.m := by
    have hfnon : (0 : ℝ) ≤ D.f := Nat.cast_nonneg _
    have hp : 0 ≤ D.logB ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hdensity hp
    unfold Data.budget
    field_simp
    nlinarith
  have hpow : P.N₀.totient * D.logB ^ 5 / D.m ≤
      P.N₀.totient * D.x ^ (5 * ε - q / 2) := by
    have hxp : 0 < D.x ^ (q / 2) := Real.rpow_pos_of_pos hx _
    have heq : D.logB ^ 5 / D.x ^ (q / 2) = D.x ^ (5 * ε - q / 2) := by
      rw [hbeq, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]
      congr 1
      ring
    calc
      _ ≤ P.N₀.totient * (D.logB ^ 5 / D.x ^ (q / 2)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (pow_nonneg hB.le _) hxp hmlo) hφ
      _ = _ := by rw [heq]
  exact hfrac.trans hpow

/-- The sharp one-sided prime-error estimate, in epsilon form. -/
theorem eventually_primeError_sharp (P : Parameters) {ε q η : ℝ}
    (e0 : 0 < ε / 6) (qlo : 1 / 2 ≤ q) (qhi : q ≤ 1)
    (e1 : ε / q < 1 / 100) (hη : 0 < η) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤
      (23 + η) * P.N₀.totient * x ^ (5 * ε - q / 2) + x ^ (-(1e6 : ℝ)) := by
  filter_upwards [eventually_primeError_twenty_three P e0 qlo qhi e1 hη,
    Filter.eventually_gt_atTop (0 : ℝ)] with x ⟨D, hx, hy, he, ht, h⟩ hx0
  have hs := D.sharp_scale_bound (ε := ε) (q := q) (by simpa [hx] using hy)
    (by simpa [hx] using he) ht
  have hcoef : 0 ≤ 23 + η := by linarith
  have hm := mul_le_mul_of_nonneg_left hs hcoef
  have hexp : exp (-(1e6 * log x)) = x ^ (-(1e6 : ℝ)) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  rw [hx] at hm
  rw [hexp] at h
  have heq : (23 + η) * (D.logB * D.budget) / D.m / D.a / #D.thick =
      (23 + η) * ((D.logB * D.budget) / D.m / D.a / #D.thick) := by ring
  rw [heq] at h
  nlinarith
