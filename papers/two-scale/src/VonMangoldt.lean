import New.Endgame.LongForms
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Sum

open ArithmeticFunction Finset Real

theorem lambdaClass_le_twice_vonMangoldt (d : ℕ) [Fact d.Prime] (n : ℕ) :
    lambdaClass d 1 n ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  simp [lambdaClass, chiK, Set.indicator, quadraticCharFun, sub_ite]
  grind [ArithmeticFunction.vonMangoldt_nonneg]

/-- The weighted von Mangoldt sum is exactly the logarithm of the factorial. -/
theorem weighted_vonMangoldt_factorial (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n * (N / n : ℕ)) =
      Real.log (N.factorial : ℝ) := by
  rw [← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]
  simp only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
  exact Real.sum_log_eq_log_factorial N

/-- For positive n ≤ N, floor(N/n) is at least N/(2n). -/
theorem cast_half_div_le_nat_div {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    (N : ℝ) / (2 * n) ≤ (N / n : ℕ) := by
  have hq : 1 ≤ N / n := Nat.div_pos hN hn
  have hm : N % n < n := Nat.mod_lt _ hn
  have he : N / n * n + N % n = N := by simpa [Nat.mul_comm] using Nat.div_add_mod N n
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hqreal : (1 : ℝ) ≤ (N / n : ℕ) := by exact_mod_cast hq
  have hmreal : ((N % n : ℕ) : ℝ) < n := by exact_mod_cast hm
  have hereal : (N / n : ℕ) * (n : ℝ) + (N % n : ℕ) = N := by exact_mod_cast he
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hqreal) hnreal.le]

theorem vonMangoldt_weighted_le (N : ℕ) (hN : 0 < N) :
    (∑ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n / n) ≤ 2 * Real.log N := by
  have hnreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.sum_log_eq_log_factorial N]
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
        exact Real.log_le_log hn0 (by exact_mod_cast (Finset.mem_Ioc.mp hn).2)
      _ = _ := by simp
  have hw : (N : ℝ) * (∑ n ∈ Ioc 0 N, ArithmeticFunction.vonMangoldt n / n) ≤
      2 * Real.log (N.factorial : ℝ) := by
    rw [← weighted_vonMangoldt_factorial N, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
    have hl := cast_half_div_le_nat_div hn0 hnN
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have h := mul_le_mul_of_nonneg_left hl hΛ
    field_simp at h ⊢
    nlinarith
  nlinarith

/-- The same estimate at a real cutoff. -/
theorem vonMangoldt_weighted_le_real (x : ℝ) (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n) ≤ 2 * Real.log x := by
  have hN : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hfloor : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  linarith [vonMangoldt_weighted_le ⌊x⌋₊ hN]

/-- At or beyond x₁, the ramp in the prime sum vanishes. -/
theorem Data.primeSum_ramp_eq_zero {P} (D : Data P) (σ : D.Φ) (n : ℕ)
    (hn : D.x₁ ≤ n) :
    (D.nominalWeight σ / n - D.nominalWeight (D.placeOfInt (-n) * σ))⁺ = 0 := by
  apply posPart_eq_zero.mpr
  have hy : D.nominalWeight σ ≤ D.a := D.le_of_hasLogBound
  have hmin := (D.nominalWeight_mem_Icc (D.placeOfInt (-n) * σ)).1
  have hx : (0 : ℝ) < D.x₁ := HasLogBound.pos D
  have hdiv : D.nominalWeight σ / n ≤ (D.a : ℝ) / D.x₁ := by
    calc
      _ ≤ (D.a : ℝ) / n := div_le_div_of_nonneg_right hy (by positivity)
      _ ≤ (D.a : ℝ) / D.x₁ := div_le_div_of_nonneg_left (by positivity) hx hn
  linarith

theorem Data.primeSum_le_vonMangoldt {P} (D : Data P) (σ : D.Φ) :
    D.primeSum (D.nominalWeight σ) σ ≤ 2 * D.nominalWeight σ *
      (∑ n ∈ Ioc 0 ⌊D.x₁⌋₊, ArithmeticFunction.vonMangoldt n / n) := by
  let y := D.nominalWeight σ
  let F : ℕ → ℝ := fun n => lambdaClass P.d 1 n *
    (y / n - D.nominalWeight (D.placeOfInt (-n) * σ))⁺
  have ha : ⌊D.x₁⌋₊ ≤ D.a :=
    le_trans (Nat.floor_le_ceil _) (D.nat_le_of_hasLogBound : ⌈D.x₁⌉₊ ≤ D.a)
  have hsubset : Ioc 0 ⌊D.x₁⌋₊ ⊆ Icc 1 D.a := by
    intro n hn
    simp only [mem_Ioc, mem_Icc] at hn ⊢
    omega
  have hout : ∀ n ∈ Icc 1 D.a, n ∉ Ioc 0 ⌊D.x₁⌋₊ → F n = 0 := by
    intro n hn hnot
    have hnat : ⌊D.x₁⌋₊ < n := by
      simp only [mem_Ioc, not_and, not_le] at hnot
      exact hnot (by have := (mem_Icc.mp hn).1; omega)
    have hnx : D.x₁ ≤ n :=
      (Nat.lt_floor_add_one D.x₁).le.trans (by exact_mod_cast hnat)
    simp [F, y, D.primeSum_ramp_eq_zero σ n hnx]
  change (∑ n ∈ Icc 1 D.a, F n) ≤ _
  rw [← Finset.sum_subset hsubset hout, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hy : 0 ≤ y := D.nominalWeight_nonneg σ
  have hw : 0 ≤ D.nominalWeight (D.placeOfInt (-n) * σ) := D.nominalWeight_nonneg _
  have hramp : (y / n - D.nominalWeight (D.placeOfInt (-n) * σ))⁺ ≤ y / n := by
    simp only [posPart, max_le_iff]
    exact ⟨sub_le_self _ hw, div_nonneg hy hn0⟩
  have hl : 0 ≤ lambdaClass P.d 1 n := (lambdaClass_nonneg_and_abs_le P.d 1 n).1
  have hcoef := lambdaClass_le_twice_vonMangoldt P.d n
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  calc
    F n ≤ (2 * ArithmeticFunction.vonMangoldt n) * (y / n) :=
      mul_le_mul hcoef hramp (posPart_nonneg _) (by positivity)
    _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by ring

theorem Data.primeSum_le_twenty_logB {P} (D : Data P) (σ : D.Φ) :
    D.primeSum (D.nominalWeight σ) σ ≤ 20 * D.logB * D.nominalWeight σ := by
  have hx : (1 : ℝ) ≤ D.x₁ := D.le_of_hasLogBound
  have hw := vonMangoldt_weighted_le_real D.x₁ hx
  have hy : 0 ≤ D.nominalWeight σ := D.nominalWeight_nonneg σ
  have hlog : Real.log D.x₁ = D.logX₁ := by simp [Data.x₁]
  have hs : 1e6 * D.logX₁ ≤ D.logB := D.scale.2.2.2.1
  have hp := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2 * D.nominalWeight σ by positivity)
  have hxp : 0 ≤ D.logX₁ := by rw [← hlog]; exact Real.log_nonneg hx
  have hc : 0 ≤ (20 * D.logB - 4 * D.logX₁) * D.nominalWeight σ := by
    apply mul_nonneg _ hy
    linarith
  rw [hlog] at hp
  linarith [D.primeSum_le_vonMangoldt σ]
