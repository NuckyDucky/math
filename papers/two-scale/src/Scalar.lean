import New.Endgame.LongForms
import VonMangoldt

/-! The scalar step of Proposition `star`, with height nonnegativity explicit.
The geometric and height hypotheses still need to be connected to the paper. -/

/-- Lower bound for the jet contribution, using the admissible generator and
    period bounds. -/
theorem Data.jetSize_lower {P} (D : Data P) (j : ℕ) :
    20 * D.logB * j ≤ D.jetSize j := by
  have hlog : 20 * D.logB ≤ - Real.log (P.bigOmega D.s / D.gProd) := by
    rw [← Real.log_inv]
    have hg : Real.exp (20 * D.logB) ≤ D.gProd := by
      simpa using (show D.HasLogLower D.gProd (20 * D.logB) from inferInstance).out
    have ho : |P.bigOmega D.s| ≤ 1 := by
      simpa using (show D.HasLogUpper (P.bigOmega D.s) 0 from inferInstance).out
    have hop : 0 < P.bigOmega D.s := HasLogBound.pos D
    have hb : Real.exp (20 * D.logB) ≤ D.gProd / P.bigOmega D.s := by
      apply (le_div_iff₀ hop).2
      nlinarith [abs_le.mp ho, Real.exp_pos (20 * D.logB),
        mul_nonneg (Real.exp_pos (20 * D.logB)).le (sub_nonneg.mpr (abs_le.mp ho).2)]
    simpa only [inv_div, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hb
  have hf : 0 ≤ Real.log (Nat.factorial j : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos j)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold Data.jetSize
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hj]

theorem collective_scalar_comparison
    (d n H M L δ : ℝ) (hn : 0 < n) (hnd : n ≤ d) (hH : 0 ≤ H)
    (h : d * (H - 3 * L) ≤ n * (H - M + L) + 2 * δ) :
    M ≤ L + (3 * d * L + 2 * δ) / n := by
  have hp : 0 ≤ (d - n) * H := mul_nonneg (sub_nonneg.mpr hnd) hH
  have hs : n * M ≤ n * L + 3 * d * L + 2 * δ := by nlinarith
  have hd : M - L ≤ (3 * d * L + 2 * δ) / n := by
    apply (le_div_iff₀ hn).2
    nlinarith
  linarith

/-- Pointwise control of the prime sum implies nonnegativity of the actual
    main height. The pointwise estimate is a separate arithmetic obligation. -/
theorem Data.mainHeight_nonneg_of_pointwise {P} (D : Data P)
    (h : ∀ σ, D.primeSum (D.nominalWeight σ) σ ≤ D.jetSize (D.w 0 σ)) :
    0 ≤ D.mainHeight := by
  unfold Data.mainHeight Data.dirCost
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun σ _ => sub_nonneg.mpr (h σ)

/-- A prime-sum estimate at the nominal weight supplies the pointwise
    comparison required by the main-height argument. -/
theorem Data.mainHeight_nonneg_of_primeSum_bound {P} (D : Data P)
    (h : ∀ σ, D.primeSum (D.nominalWeight σ) σ ≤
      20 * D.logB * D.nominalWeight σ) : 0 ≤ D.mainHeight := by
  apply D.mainHeight_nonneg_of_pointwise
  intro σ
  have hw : D.nominalWeight σ ≤ (D.w 0 σ : ℝ) := by
    have := D.nominalWeight_le_w_sub 0 σ
    have : (0 : ℝ) ≤ D.h₂ := Nat.cast_nonneg _
    linarith
  have hb : 0 ≤ 20 * D.logB := by
    have hB : 0 < D.logB := HasLogBound.pos D
    positivity
  exact (h σ).trans ((mul_le_mul_of_nonneg_left hw hb).trans (D.jetSize_lower _))

/-- The actual producer supplies a common family and the scalar comparison,
    conditional on nonnegativity of the main height. -/
theorem Data.collective_scalar_of_height {P} (D : Data P)
    (hH : 0 ≤ D.mainHeight) :
    ∃ n : ℕ, ∃ δ : ℝ,
      (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
      δ ≤ 5 * D.rowDim * Real.log (1 + D.b ^ 2) * D.budget ∧
      D.m * D.remainder ≤ D.logB * D.budget +
        (3 * D.rowDim * (D.logB * D.budget) + 2 * δ) / n := by
  obtain ⟨n, y, i, big, ⟨δ, index, I⟩, short⟩ := D.exists_family_covolumeSq_le
  have hb : (3 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb2 : (0 : ℝ) < D.b ^ 2 := by positivity
  have hfraction : 0 < 1 - 4 / D.b ^ 2 := by
    have : 4 / D.b ^ 2 < 1 := (div_lt_one hb2).2 (by nlinarith)
    linarith
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos hfraction d0) big
  have nd : (n : ℝ) ≤ D.rowDim := by
    exact_mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank
  refine ⟨n, δ, big, index, ?_⟩
  exact collective_scalar_comparison _ _ _ _ _ _ n0 nd hH
    (D.integral_forms_long i big I short)

/-- The paper's unrounded bound follows from the pointwise arithmetic
    estimate and the geometric producer. -/
theorem Data.collective_unrounded_of_pointwise {P} (D : Data P)
    (h : ∀ σ, D.primeSum (D.nominalWeight σ) σ ≤ D.jetSize (D.w 0 σ)) :
    D.m * D.remainder ≤ D.logB * D.budget +
      (3 * (D.logB * D.budget) +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2) := by
  obtain ⟨n, δ, hn, hi, hs⟩ := D.collective_scalar_of_height
    (D.mainHeight_nonneg_of_pointwise h)
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  have hb : (3 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb2 : (0 : ℝ) < D.b ^ 2 := by positivity
  have hf : 0 < 1 - 4 / D.b ^ 2 := by
    have : 4 / D.b ^ 2 < 1 := (div_lt_one hb2).2 (by nlinarith)
    linarith
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos hf d0) hn
  have hc : 0 ≤ 3 * (D.logB * D.budget) +
      10 * Real.log (1 + D.b ^ 2) * D.budget := by
    have hL : 0 ≤ D.logB * D.budget := (HasLogBound.pos D).le
    have hbudget : 0 ≤ D.budget := (HasLogBound.pos D).le
    have hlog : 0 ≤ Real.log (1 + D.b ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg D.b])
    positivity
  have hratio : (3 * (D.rowDim : ℝ) * (D.logB * D.budget) + 2 * δ) / n ≤
      (3 * (D.logB * D.budget) + 10 * Real.log (1 + D.b ^ 2) * D.budget) /
        (1 - 4 / D.b ^ 2) := by
    apply (div_le_iff₀ n0).2
    have hh : 0 ≤ (3 * (D.logB * D.budget) +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2) :=
      div_nonneg hc hf.le
    have ht := mul_le_mul_of_nonneg_left hn hh
    have heq : ((3 * (D.logB * D.budget) +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2)) *
        ((1 - 4 / D.b ^ 2) * (D.rowDim : ℝ)) =
        (D.rowDim : ℝ) * (3 * (D.logB * D.budget) +
        10 * Real.log (1 + D.b ^ 2) * D.budget) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hf.ne']
      ring
    rw [heq] at ht
    nlinarith
  linarith

/-- The paper's exact collective bound for the modified admissible data. -/
theorem Data.collective_unrounded {P} (D : Data P) :
    D.m * D.remainder ≤ D.logB * D.budget +
      (3 * (D.logB * D.budget) +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2) := by
  apply D.collective_unrounded_of_pointwise
  intro σ
  have hw : D.nominalWeight σ ≤ (D.w 0 σ : ℝ) := by
    have := D.nominalWeight_le_w_sub 0 σ
    have : (0 : ℝ) ≤ D.h₂ := Nat.cast_nonneg _
    linarith
  have hb : 0 ≤ 20 * D.logB := by
    have hB : 0 < D.logB := HasLogBound.pos D
    positivity
  exact (D.primeSum_le_twenty_logB σ).trans
    ((mul_le_mul_of_nonneg_left hw hb).trans (D.jetSize_lower _))


/-- The height certificates retain the completion allowance `b`. -/
theorem Data.integral_forms_long_sharp {P} {D : Data P} {n : ℕ}
    {y : Fin n → D.rows} {δ V : ℝ} (i : LinearIndependent ℂ y)
    (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n)
    (I : D.IndexLe y δ)
    (hV : ∀ σ, LevelPlaces.LevelForm.covolumeSq (D.Θ 1 ∘ y) σ ≤ Real.exp V) :
    D.rowDim * (D.mainHeight - 2 * (D.logB * D.budget) - D.b) ≤ V + 2 * δ := by
  obtain ⟨⟨θ, o⟩, _, -, Z⟩ := exists_isFitFamily D, D.volume_iota_eq_prod_liftVolume
  have formula : 0 ≤ 2 * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight) :=
    ((((Data.heightLe_volume_rows i hn I hV o).pow 2).mul
      (Data.heightLe_volume_ratio_sq o)).mono le_rfl (by simp [field]; simp [(Z _).1])).nonneg
  linarith

/-- The sharpened exact collective bound, retaining the completion allowance. -/
theorem Data.collective_unrounded_sharp {P} (D : Data P) :
    D.m * D.remainder ≤ D.logB * D.budget +
      (2 * (D.logB * D.budget) + D.b +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2) := by
  obtain ⟨n, y, i, hn, ⟨δ, hi, I⟩, short⟩ := D.exists_family_covolumeSq_le
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  have hb : (3 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb2 : (0 : ℝ) < D.b ^ 2 := by positivity
  have hf : 0 < 1 - 4 / D.b ^ 2 := by
    have : 4 / D.b ^ 2 < 1 := (div_lt_one hb2).2 (by nlinarith)
    linarith
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos hf d0) hn
  have nd : (n : ℝ) ≤ D.rowDim := by
    exact_mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank
  have hH : 0 ≤ D.mainHeight := D.mainHeight_nonneg_of_primeSum_bound D.primeSum_le_twenty_logB
  have hp : 0 ≤ ((D.rowDim : ℝ) - n) * D.mainHeight :=
    mul_nonneg (sub_nonneg.mpr nd) hH
  have hl := D.integral_forms_long_sharp i hn I short
  have hc : 0 ≤ 2 * (D.logB * D.budget) + D.b +
      10 * Real.log (1 + D.b ^ 2) * D.budget := by
    have hL : 0 ≤ D.logB * D.budget := (HasLogBound.pos D).le
    have hbudget : 0 ≤ D.budget := (HasLogBound.pos D).le
    have hlog : 0 ≤ Real.log (1 + D.b ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg D.b])
    positivity
  have hratio : ((D.rowDim : ℝ) * (2 * (D.logB * D.budget) + D.b) + 2 * δ) / n ≤
      (2 * (D.logB * D.budget) + D.b +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2) := by
    apply (div_le_iff₀ n0).2
    have hh : 0 ≤ (2 * (D.logB * D.budget) + D.b +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2) :=
      div_nonneg hc hf.le
    have ht := mul_le_mul_of_nonneg_left hn hh
    have heq : ((2 * (D.logB * D.budget) + D.b +
        10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2)) *
        ((1 - 4 / D.b ^ 2) * (D.rowDim : ℝ)) =
        (D.rowDim : ℝ) * (2 * (D.logB * D.budget) + D.b +
        10 * Real.log (1 + D.b ^ 2) * D.budget) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hf.ne']
      ring
    rw [heq] at ht
    nlinarith
  have hs : D.m * D.remainder ≤ D.logB * D.budget +
      ((D.rowDim : ℝ) * (2 * (D.logB * D.budget) + D.b) + 2 * δ) / n := by
    have hh : (n : ℝ) * (D.m * D.remainder - D.logB * D.budget) ≤
        (D.rowDim : ℝ) * (2 * (D.logB * D.budget) + D.b) + 2 * δ := by nlinarith
    have hh' : (D.m * D.remainder - D.logB * D.budget) * n ≤
        (D.rowDim : ℝ) * (2 * (D.logB * D.budget) + D.b) + 2 * δ := by nlinarith
    have := (le_div_iff₀ n0).2 hh'
    linarith
  linarith



/-- Normalize the exact inequality by the positive per-row error scale. -/
theorem Data.collective_normalized_sharp {P} (D : Data P) :
    (D.m * D.remainder) / (D.logB * D.budget) ≤
      1 + (2 + D.b / (D.logB * D.budget) +
        10 * (Real.log (1 + D.b ^ 2) / D.logB)) / (1 - 4 / D.b ^ 2) := by
  have hB : 0 < D.logB := HasLogBound.pos D
  have hbudget : 0 < D.budget := HasLogBound.pos D
  have hL : 0 < D.logB * D.budget := mul_pos hB hbudget
  have hb : (3 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb2 : (0 : ℝ) < D.b ^ 2 := by positivity
  have hf : 0 < 1 - 4 / D.b ^ 2 := by
    have : 4 / D.b ^ 2 < 1 := (div_lt_one hb2).2 (by nlinarith)
    linarith
  have h := div_le_div_of_nonneg_right D.collective_unrounded_sharp hL.le
  convert h using 1
  have ha : (D.a : ℝ) ≠ 0 := ne_of_gt (HasLogBound.pos D)
  field_simp [ha]

/-- The normalized right-hand side of the sharpened bound tends to 23 when
    the three elementary error ratios have their expected limits. -/
theorem sharp_constant_limit {α : Type*} (l : Filter α)
    (logRatio completion missing : α → ℝ)
    (hlog : Filter.Tendsto logRatio l (nhds 2))
    (hcompletion : Filter.Tendsto completion l (nhds 0))
    (hmissing : Filter.Tendsto missing l (nhds 0)) :
    Filter.Tendsto (fun z => 1 + (2 + completion z + 10 * logRatio z) /
      (1 - missing z)) l (nhds 23) := by
  have hden : Filter.Tendsto (fun z => 1 - missing z) l (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hmissing
  have hnum : Filter.Tendsto (fun z => 2 + completion z + 10 * logRatio z) l
      (nhds (2 + 0 + 10 * 2)) :=
    (tendsto_const_nhds.add hcompletion).add (tendsto_const_nhds.mul hlog)
  convert tendsto_const_nhds.add (hnum.div hden (by norm_num)) using 1
  norm_num

/-- The ratio limits follow uniformly for any admissible family with log B growing. -/
theorem Data.sharp_ratios {P} {α : Type*} (l : Filter α) (fam : α → Data P)
    (hB : Filter.Tendsto (fun z => (fam z).logB) l Filter.atTop) :
    Filter.Tendsto (fun z => Real.log (1 + (fam z).b ^ 2) / (fam z).logB) l (nhds 2) ∧
    Filter.Tendsto (fun z => (fam z).b / ((fam z).logB * (fam z).budget)) l (nhds 0) ∧
    Filter.Tendsto (fun z => 4 / (fam z).b ^ 2) l (nhds 0) := by
  have hinv : Filter.Tendsto (fun z => 1 / (fam z).logB) l (nhds 0) := by
    simpa using hB.const_div_atTop (1 : ℝ)
  have hlog : Filter.Tendsto (fun z => Real.log (1 + (fam z).b ^ 2) / (fam z).logB) l (nhds 2) := by
    have hu : Filter.Tendsto (fun z => 2 + Real.log 2 / (fam z).logB) l (nhds 2) := by
      simpa using (tendsto_const_nhds.add (hB.const_div_atTop (Real.log 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro z
      have hpos : 0 < (fam z).logB := HasLogBound.pos (fam z)
      have hb : (1 : ℝ) ≤ (fam z).b := Real.one_le_exp hpos.le
      have hh := Real.log_le_log (show 0 < (fam z).b ^ 2 by positivity)
        (show (fam z).b ^ 2 ≤ 1 + (fam z).b ^ 2 by linarith)
      rw [Real.log_pow, show Real.log (fam z).b = (fam z).logB by simp [Data.b]] at hh
      dsimp
      exact (le_div_iff₀ hpos).2 (by norm_num at hh ⊢; linarith)
    · intro z
      have hpos : 0 < (fam z).logB := HasLogBound.pos (fam z)
      have hb : (1 : ℝ) ≤ (fam z).b := Real.one_le_exp hpos.le
      have hh := Real.log_le_log (show 0 < 1 + (fam z).b ^ 2 by positivity)
        (show 1 + (fam z).b ^ 2 ≤ 2 * (fam z).b ^ 2 by nlinarith)
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity), Real.log_pow,
        show Real.log (fam z).b = (fam z).logB by simp [Data.b]] at hh
      dsimp
      apply (div_le_iff₀ hpos).2
      have : Real.log 2 / (fam z).logB * (fam z).logB = Real.log 2 := div_mul_cancel₀ _ hpos.ne'
      norm_num at hh ⊢
      nlinarith
  have hcompletion : Filter.Tendsto (fun z => (fam z).b / ((fam z).logB * (fam z).budget)) l (nhds 0) := by
    refine squeeze_zero (fun z => ?_) (fun z => ?_) hinv
    · have : 0 < (fam z).logB * (fam z).budget := HasLogBound.pos (fam z)
      positivity
    · have hpos : 0 < (fam z).logB := HasLogBound.pos (fam z)
      have hbudget : 0 < (fam z).budget := HasLogBound.pos (fam z)
      have hb : (fam z).b ≤ (fam z).budget := by
        let D := fam z
        exact D.le_of_hasLogBound
      apply (div_le_div_iff₀ (mul_pos hpos hbudget) hpos).2
      nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hb)]
  have hmissing : Filter.Tendsto (fun z => 4 / (fam z).b ^ 2) l (nhds 0) := by
    have hb : Filter.Tendsto (fun z => (fam z).b) l Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun z => ?_) hB
      have := Real.add_one_le_exp (fam z).logB
      change (fam z).logB ≤ Real.exp (fam z).logB
      linarith
    have hb2 : Filter.Tendsto (fun z => (fam z).b ^ 2) l Filter.atTop := by simpa [pow_two] using hb.atTop_mul_atTop₀ hb
    simpa using hb2.const_div_atTop (4 : ℝ)
  exact ⟨hlog, hcompletion, hmissing⟩

/-- The normalized coefficient tends to 23 for every supplied family. -/
theorem Data.sharp_coefficient_tendsto {P} {α : Type*} (l : Filter α) (fam : α → Data P)
    (hB : Filter.Tendsto (fun z => (fam z).logB) l Filter.atTop) :
    Filter.Tendsto (fun z => 1 + (2 + (fam z).b / ((fam z).logB * (fam z).budget) +
      10 * (Real.log (1 + (fam z).b ^ 2) / (fam z).logB)) /
      (1 - 4 / (fam z).b ^ 2)) l (nhds 23) := by
  obtain ⟨hlog, hcompletion, hmissing⟩ := Data.sharp_ratios l fam hB
  exact sharp_constant_limit l _ _ _ hlog hcompletion hmissing


/-- Uniform form of the asymptotic 23 bound for admissible data. -/
theorem Data.eventually_collective_twenty_three (P : Parameters) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B : ℝ in Filter.atTop, ∀ D : Data P, D.logB = B →
      D.m * D.remainder ≤ (23 + η) * (D.logB * D.budget) := by
  let l : Filter (Data P) := Filter.comap (fun D : Data P => D.logB) Filter.atTop
  have ht := Data.sharp_coefficient_tendsto l (fun D : Data P => D) (by
    exact Filter.tendsto_comap)
  have he : ∀ᶠ D : Data P in l,
      1 + (2 + D.b / (D.logB * D.budget) +
        10 * (Real.log (1 + D.b ^ 2) / D.logB)) /
        (1 - 4 / D.b ^ 2) < 23 + η :=
    ht.eventually (eventually_lt_nhds (by linarith))
  change ∀ᶠ D : Data P in Filter.comap (fun D : Data P => D.logB) Filter.atTop, _ at he
  rw [Filter.eventually_comap] at he
  filter_upwards [he] with B h D hD
  have hL : 0 < D.logB * D.budget := HasLogBound.pos D
  have hs := D.collective_normalized_sharp
  have hc := h D hD
  exact (div_le_iff₀ hL).1 (hs.trans hc.le)

/-- A convenient polynomial consequence of the exact bound. -/
theorem Data.collective_sixtyseven {P} (D : Data P) :
    D.m * D.remainder ≤ 67 * D.logB * D.budget := by
  have hb : (4 : ℝ) ≤ D.b := D.le_of_hasLogBound
  have hb2 : (0 : ℝ) < D.b ^ 2 := by positivity
  have hden : (1 / 2 : ℝ) ≤ 1 - 4 / D.b ^ 2 := by
    have : 4 / D.b ^ 2 ≤ (1 / 2 : ℝ) := (div_le_iff₀ hb2).2 (by nlinarith)
    linarith
  have hlog : Real.log (1 + D.b ^ 2) ≤ 3 * D.logB := by
    have hpow : 1 + D.b ^ 2 ≤ D.b ^ 3 := by nlinarith
    have hpos : (0 : ℝ) < 1 + D.b ^ 2 := by positivity
    have h := Real.log_le_log hpos hpow
    simpa [Real.log_pow, Data.b] using h
  have hB : 0 < D.logB := HasLogBound.pos D
  have hbudget : 0 < D.budget := HasLogBound.pos D
  have hnum : 3 * (D.logB * D.budget) +
      10 * Real.log (1 + D.b ^ 2) * D.budget ≤ 33 * D.logB * D.budget := by
    nlinarith [mul_le_mul_of_nonneg_right hlog hbudget.le]
  have hfrac : (3 * (D.logB * D.budget) +
      10 * Real.log (1 + D.b ^ 2) * D.budget) / (1 - 4 / D.b ^ 2) ≤
      66 * D.logB * D.budget := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - 4 / D.b ^ 2)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hden) (mul_nonneg hB.le hbudget.le)]
  linarith [D.collective_unrounded]

theorem Data.collective_polynomial {P} (D : Data P) :
    D.m * D.remainder ≤ D.logB ^ 2 * D.budget := by
  have hB : 0 < D.logB := HasLogBound.pos D
  have hbudget : 0 < D.budget := HasLogBound.pos D
  have hbig : (67 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hlast : 67 * D.logB * D.budget ≤ D.logB ^ 2 * D.budget := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbig) (mul_nonneg hB.le hbudget.le)]
  linarith [D.collective_sixtyseven]
