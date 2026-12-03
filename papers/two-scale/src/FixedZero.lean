import New.Endgame.OneSidedCriterion
import Exit
import Statements

open Complex Filter Nat Real Set MeasureTheory Topology ZMod DirichletCharacter Parameters

set_option maxRecDepth 4096

/-- The paper's geometric and analytic exponents can be chosen after the
    hypothetical zero has been fixed. -/
theorem fixed_zero_exponents (β : ℝ) (hβ : 1 / 2 < β) (hβ1 : β < 1) :
    ∃ α ε θ : ℝ, 1 / 4 < α ∧ 1 - β < α ∧ α < 1 / 2 ∧
      0 < ε ∧ ε < 2 * α / 100 ∧ 6 * ε < α + β - 1 ∧
      1 / 2 < θ ∧ 1 + 6 * ε - α < θ ∧ θ < β := by
  let α : ℝ := (max (1 / 4) (1 - β) + 1 / 2) / 2
  have hmax : max (1 / 4 : ℝ) (1 - β) < 1 / 2 := max_lt (by norm_num) (by linarith)
  have ha1 : 1 / 4 < α := by dsimp [α]; have := le_max_left (1 / 4 : ℝ) (1 - β); linarith
  have ha2 : 1 - β < α := by dsimp [α]; have := le_max_right (1 / 4 : ℝ) (1 - β); linarith
  have ha3 : α < 1 / 2 := by dsimp [α]; linarith
  let ε : ℝ := min (2 * α / 100) ((α + β - 1) / 6) / 2
  have he0 : 0 < ε := by
    have ha : 0 < α := by linarith
    have hs : 0 < α + β - 1 := by linarith
    dsimp [ε]
    positivity
  have he1 : ε < 2 * α / 100 := by
    dsimp [ε]; have := min_le_left (2 * α / 100) ((α + β - 1) / 6); nlinarith
  have he2 : 6 * ε < α + β - 1 := by
    dsimp [ε]; have := min_le_right (2 * α / 100) ((α + β - 1) / 6); nlinarith
  let θ : ℝ := (max (1 / 2) (1 + 6 * ε - α) + β) / 2
  have ht : max (1 / 2 : ℝ) (1 + 6 * ε - α) < β := max_lt hβ (by linarith)
  refine ⟨α, ε, θ, ha1, ha2, ha3, he0, he1, he2, ?_, ?_, ?_⟩
  · dsimp [θ]; have := le_max_left (1 / 2 : ℝ) (1 + 6 * ε - α); linarith
  · dsimp [θ]; have := le_max_right (1 / 2 : ℝ) (1 + 6 * ε - α); linarith
  · dsimp [θ]; linarith

/-- The one-sided criterion for one already chosen auxiliary prime.  The twist
    is required to avoid zeros only up to the height of the specified zero. -/
theorem entireL_ne_zero_of_fixed_prime {M} [NeZero M] {β : ℝ}
    (hβ : 1 / 2 < β) (d : Primes)
    (hd : d.1 % 8 = 7 ∧ M.Coprime d)
    (hbound : ∀ᶠ x in atTop, primeError d M x ≤ x ^ (β - 1))
    (ρ : ℂ) (hρ : β < ρ.re)
    (hZ : ∀ ξ s, β ≤ s.re → |s.im| ≤ |ρ.im| →
      entireL (@quadTwist M ξ d _) s ≠ 0)
    (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  use by_cases (entireL_ne_zero χ) (flip ?_ ((hd.elim isPolar_primeError).landau (by bound)
    (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop hbound) (by simp [exp_mul, mul_comm]))
    hρ)) <;> simp +contextual (maxDischargeDepth := 3) [le_of_lt, div_re,
    (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans',
    ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]; bound

/-- Select the auxiliary prime after the point is fixed; the one-sided bound
    is needed only for primes meeting that point's twist-avoidance condition. -/
theorem entireL_ne_zero_of_zero_first_bound {M} [NeZero M] {a : ZMod M} {β : ℝ}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (hclass : ∀ d : Primes, d = a → d.1 % 8 = 7 ∧ M.Coprime d)
    (ρ : ℂ) (hρ : β < ρ.re)
    (hbound : ∀ d : Primes, d = a →
      (∀ ξ s, β ≤ s.re → |s.im| ≤ |ρ.im| → entireL (@quadTwist M ξ d _) s ≠ 0) →
      ∀ᶠ x in atTop, primeError d M x ≤ x ^ (β - 1))
    (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  obtain ⟨d, hd, hZ⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha hclass
  exact entireL_ne_zero_of_fixed_prime hβ d (hclass d hd) (hbound d hd hZ) ρ hρ hZ χ

/-- The modified geometric construction supplies the one-sided bound for
    the single prime required by the fixed-zero criterion. -/
theorem fixed_zero_from_collective (P : Parameters) {ε q θ : ℝ}
    (e0 : 0 < ε / 6) (qlo : 1 / 2 ≤ q) (qhi : q ≤ 1)
    (e1 : ε / q < 1 / 100) (hθ : 1 / 2 < θ)
    (hexp : 6 * ε - q / 2 ≤ θ - 1)
    (ρ : ℂ) (hρ : θ < ρ.re)
    (hZ : ∀ ξ s, θ ≤ s.re → |s.im| ≤ |ρ.im| →
      entireL (@quadTwist P.N₀ ξ P.d _) s ≠ 0)
    (χ : DirichletCharacter ℂ P.N₀) : entireL χ ρ ≠ 0 := by
  let d : Primes := ⟨P.d, P.instHeegD.1.out⟩
  have hd : d.1 % 8 = 7 ∧ P.N₀.Coprime d :=
    ⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩
  have hb : ∀ᶠ x in atTop, primeError d P.N₀ x ≤ x ^ (θ - 1) := by
    filter_upwards [eventually_primeError_from_collective P e0 qlo qhi e1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    exact hx.trans (Real.rpow_le_rpow_of_exponent_le hx1 hexp)
  exact entireL_ne_zero_of_fixed_prime hθ d hd hb ρ hρ hZ χ

/-- Half-plane nonvanishing obtained from the checked collective estimate and
    the zero-first criterion. -/
theorem two_scale_nonvanishing : DirichletLNonvanishingRightOfHalf := by
  intro q hq χ ρ hρ pole zero
  let ε : ℝ := (min ρ.re 1 - 1 / 2) / 100
  have he : 0 < ε := by dsimp [ε]; have : 1 / 2 < min ρ.re 1 := lt_min hρ (by norm_num); linarith
  have he1 : ε < 1 / 100 := by dsimp [ε]; have := min_le_right ρ.re 1; linarith
  have ht : 1 / 2 < 6 * ε + 1 / 2 := by linarith
  have hθρ : 6 * ε + 1 / 2 < ρ.re := by
    dsimp [ε]; have := min_le_left ρ.re 1; have := min_le_right ρ.re 1; linarith
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  have ha : IsUnit (9240 * q - 1 : ZMod (18480 * q)) :=
    .of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)])
  have hclass : ∀ d : Primes, d = (9240 * q - 1 : ZMod (18480 * q)) →
      d.1 % 8 = 7 ∧ (18480 * q).Coprime d := by
    intro d hd
    let P := Parameters.mk _ d ⟨q, rfl⟩ d.2 (by
      simp [← natCast_eq_zero_iff, hd]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
        mul_dvd_mul_iff_right])
    exact ⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩
  apply (entireL_ne_zero_of_zero_first_bound ht ha hclass ρ hθρ ?_ _) induced
  intro d hd hZ
  let P := Parameters.mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, hd]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  have H := eventually_primeError_from_collective P (q := 1) (ε := ε)
    (by linarith) (by norm_num) (by norm_num) (by simpa using he1)
  convert H using 1 <;> simp [P] <;> ring


/-- Nonvanishing with a strictly reduced geometric exponent selected after the point. -/
theorem reduced_scale_nonvanishing : DirichletLNonvanishingRightOfHalf := by
  intro q hq χ ρ hρ pole zero
  let β : ℝ := min ρ.re (3 / 4)
  have hβ : 1 / 2 < β := by dsimp [β]; exact lt_min hρ (by norm_num)
  have hβ1 : β < 1 := by dsimp [β]; have := min_le_right ρ.re (3 / 4 : ℝ); linarith
  obtain ⟨α, ε, θ, ha1, ha2, ha3, he0, he1, he2, ht, hθ, hθβ⟩ :=
    fixed_zero_exponents β hβ hβ1
  have hθρ : θ < ρ.re := lt_of_lt_of_le hθβ (min_le_left _ _)
  have hqpos : 0 < 2 * α := by linarith
  have heq : ε / (2 * α) < 1 / 100 := (div_lt_iff₀ hqpos).2 (by linarith)
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  have ha : IsUnit (9240 * q - 1 : ZMod (18480 * q)) :=
    .of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)])
  have hclass : ∀ d : Primes, d = (9240 * q - 1 : ZMod (18480 * q)) →
      d.1 % 8 = 7 ∧ (18480 * q).Coprime d := by
    intro d hd
    let P := Parameters.mk _ d ⟨q, rfl⟩ d.2 (by
      simp [← natCast_eq_zero_iff, hd]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
        mul_dvd_mul_iff_right])
    exact ⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩
  apply (entireL_ne_zero_of_zero_first_bound ht ha hclass ρ hθρ ?_ _) induced
  intro d hd hZ
  let P := Parameters.mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, hd]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  have H := eventually_primeError_from_collective P (q := 2 * α) (ε := ε)
    (by linarith) (by linarith) (by linarith) heq
  filter_upwards [H, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hexp : 6 * ε - (2 * α) / 2 ≤ θ - 1 := by linarith
  have hb := Real.rpow_le_rpow_of_exponent_le hx1 hexp
  exact hx.trans hb

/-- The zeta conclusion using strictly reduced geometric scales. -/
theorem reduced_scale_zeta_zeros_on_line : RiemannZetaZerosOnLine := fun s => by
  obtain _ := reduced_scale_nonvanishing 1 1 s, reduced_scale_nonvanishing 1 1 (1 - s),
    @Nat.or_exists_add_one, riemannZeta_zero
  simp_all
  grind [riemannZeta_def_of_ne_zero, completedRiemannZeta_one_sub, Complex.Gammaℝ_eq_zero_iff]

theorem two_scale_zeta_zeros_on_line : RiemannZetaZerosOnLine := fun s => by
  obtain _ := two_scale_nonvanishing 1 1 s, two_scale_nonvanishing 1 1 (1 - s),
    @Nat.or_exists_add_one, riemannZeta_zero
  simp_all
  grind [riemannZeta_def_of_ne_zero, completedRiemannZeta_one_sub, Complex.Gammaℝ_eq_zero_iff]
