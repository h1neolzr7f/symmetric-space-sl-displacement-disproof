import OMAStatements.S_mo_460923

-- Problem: A property of the Riemannian metric on the symmetric space $X_\textsf{d}=\textsf{SL}(d,\Bbb R)/\textsf{SO}(d)$
-- Upstream: formal-conjectures statements/mo-460923.lean:0 (declaration OMA.S_mo_460923.main)
-- Credit: @h1neolzr7f (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main) := by
  intro h
  let A : OMA.S_mo_460923.Mat 2 := !![1, 1; 0, 1]
  let M : OMA.S_mo_460923.Mat 2 := Matrix.diagonal ![((6 : ℝ) / 5), (5 / 6)]
  have hA : A.det = 1 := by
    simp [A, Matrix.det_fin_two]
  have hM : OMA.S_mo_460923.InSymmetricSpace M := by
    refine ⟨?_, ?_⟩
    · exact Matrix.posDef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num
    · simp [M, Matrix.det_diagonal, Fin.prod_univ_two]
  have hle := h 2 A M hA hM
  unfold OMA.S_mo_460923.distance at hle
  -- Compute B₁ = 1⁻¹ * (A * 1 * Aᵀ) = !![2, 1; 1, 1]
  set B₁ : OMA.S_mo_460923.Mat 2 := (1 : OMA.S_mo_460923.Mat 2)⁻¹ * (A * 1 * A.transpose)
  have hB₁_eq : B₁ = !![2, 1; 1, 1] := by
    have h1inv : (1 : OMA.S_mo_460923.Mat 2)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (mul_one _)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₁, h1inv, A, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  have hB₁_tr : B₁.trace = 3 := by
    rw [hB₁_eq, Matrix.trace_fin_two]
    norm_num
  have hB₁_det : B₁.det = 1 := by
    rw [hB₁_eq, Matrix.det_fin_two]
    norm_num
  set r₁ : ℝ := (3 + Real.sqrt 5) / 2
  set r₂ : ℝ := (3 - Real.sqrt 5) / 2
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_add : r₁ + r₂ = 3 := by
    simp [r₁, r₂]
    ring
  have hr_mul : r₁ * r₂ = 1 := by
    simp [r₁, r₂]
    nlinarith [hsq5]
  have hB₁_cp : B₁.charpoly = (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [Matrix.charpoly_fin_two, hB₁_tr, hB₁_det]
    have h1 : (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) =
        Polynomial.X ^ 2 - Polynomial.C (r₁ + r₂) * Polynomial.X + Polynomial.C (r₁ * r₂) := by
      simp [Polynomial.C_add, Polynomial.C_mul]
      ring
    rw [h1, hr_add, hr_mul]
  have hB₁_roots : B₁.charpoly.roots = {r₁} + {r₂} := by
    rw [hB₁_cp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hr2_eq : r₂ = r₁⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hr_mul
  have hB₁_sum : (B₁.charpoly.roots.map (fun t => (Real.log t) ^ 2)).sum = 2 * (Real.log r₁) ^ 2 := by
    rw [hB₁_roots]
    simp [hr2_eq, Real.log_inv]
    ring
  -- Compute B₂ = M⁻¹ * (A * M * Aᵀ) = !![61/36, 25/36; 1, 1]
  have hMinv : M⁻¹ = Matrix.diagonal ![((5 : ℝ) / 6), (6 / 5)] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  set B₂ : OMA.S_mo_460923.Mat 2 := M⁻¹ * (A * M * A.transpose)
  have hB₂_eq : B₂ = !![(61 : ℝ) / 36, 25 / 36; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₂, hMinv, M, A, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hB₂_tr : B₂.trace = 97 / 36 := by
    rw [hB₂_eq, Matrix.trace_fin_two]
    norm_num
  have hB₂_det : B₂.det = 1 := by
    rw [hB₂_eq, Matrix.det_fin_two]
    norm_num
  have hB₂_cp : B₂.charpoly = (Polynomial.X - Polynomial.C ((9 : ℝ) / 4)) * (Polynomial.X - Polynomial.C (4 / 9)) := by
    rw [Matrix.charpoly_fin_two, hB₂_tr, hB₂_det]
    have h1 : (Polynomial.X - Polynomial.C ((9 : ℝ) / 4)) * (Polynomial.X - Polynomial.C (4 / 9)) =
        Polynomial.X ^ 2 - Polynomial.C ((9 : ℝ) / 4 + 4 / 9) * Polynomial.X + Polynomial.C ((9 : ℝ) / 4 * (4 / 9)) := by
      rw [Polynomial.C_add, Polynomial.C_mul]
      ring
    rw [h1]
    norm_num
  have hB₂_roots : B₂.charpoly.roots = {(9 : ℝ) / 4} + {4 / 9} := by
    rw [hB₂_cp, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hB₂_sum : (B₂.charpoly.roots.map (fun t => (Real.log t) ^ 2)).sum = 2 * (Real.log (9 / 4)) ^ 2 := by
    rw [hB₂_roots]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
    have hinv : (4 : ℝ) / 9 = ((9 : ℝ) / 4)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
    ring
  -- Compare sums
  rw [hB₁_sum, hB₂_sum] at hle
  have hlt_r : (9 : ℝ) / 4 < r₁ := by
    have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hgt : (3 : ℝ) / 2 < Real.sqrt 5 := by nlinarith [hsq5]
    linarith [show r₁ = (3 + Real.sqrt 5) / 2 from rfl]
  have hlog_pos : 0 < Real.log (9 / 4) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (9 / 4) < Real.log r₁ := Real.log_lt_log (by norm_num) hlt_r
  have hsq_lt : 2 * (Real.log (9 / 4)) ^ 2 < 2 * (Real.log r₁) ^ 2 := by nlinarith
  have hsqrt_lt : Real.sqrt (2 * (Real.log (9 / 4)) ^ 2) < Real.sqrt (2 * (Real.log r₁) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hsq_lt
  linarith
