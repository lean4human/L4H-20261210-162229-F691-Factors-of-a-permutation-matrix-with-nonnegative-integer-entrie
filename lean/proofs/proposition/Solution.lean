import Target

open Matrix Finset

private theorem perm_of_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j)
    (h : pwIsPermMatrix (A * B)) : pwIsPermMatrix A ∧ pwIsPermMatrix B := by
  classical
  obtain ⟨σ, hσ⟩ := h
  have hnonneg (i j k : Fin n) : 0 ≤ A i j * B j k :=
    mul_nonneg (hA i j) (hB j k)
  have hle (i j k : Fin n) : A i j * B j k ≤ (A * B) i k := by
    rw [Matrix.mul_apply]
    exact single_le_sum (fun t _ => hnonneg i t k) (mem_univ j)
  have hoff (i j k : Fin n) (hik : i ≠ σ k) : A i j * B j k = 0 := by
    have hh := hle i j k
    rw [hσ, ite_eq_right hik] at hh
    exact le_antisymm hh (hnonneg i j k)
  have hrow (i : Fin n) : ∃ j, A i j = 1 ∧ B j (σ.symm i) = 1 := by
    let k := σ.symm i
    have hdiag : (A * B) i k = 1 := by simp [hσ, k]
    obtain ⟨j, _, hj⟩ :=
      (sum_pos_iff_of_nonneg (fun t _ => hnonneg i t k)).mp
        (show 0 < ∑ t, A i t * B t k by rw [← Matrix.mul_apply, hdiag]; decide)
    have hbound := hle i j k
    rw [hdiag] at hbound
    have hu : 1 ≤ A i j := by
      by_contra h'
      have hz : A i j = 0 := by have := hA i j; omega
      simp [hz] at hj
    have hv : 1 ≤ B j k := by
      by_contra h'
      have hz : B j k = 0 := by have := hB j k; omega
      simp [hz] at hj
    have ha := mul_le_mul_of_nonneg_left hv (hA i j)
    have hb := mul_le_mul_of_nonneg_right hu (hB j k)
    simp only [mul_one, one_mul] at ha hb
    exact ⟨j, by omega, show B j k = 1 by omega⟩
  choose f hf using hrow
  have hf_inj : Function.Injective f := by
    intro i i' hff
    by_contra hne
    have hi : i ≠ σ (σ.symm i') := by simpa
    have hz := hoff i (f i) (σ.symm i') hi
    rw [(hf i).1, hff, (hf i').2] at hz
    omega
  let e : Fin n ≃ Fin n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  constructor
  · refine ⟨e.symm, ?_⟩
    intro i j
    obtain ⟨i', rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    by_cases h' : i = i'
    · subst i'
      simpa [e] using (hf i).1
    · have hi : i ≠ σ (σ.symm i') := by simpa
      have hz := hoff i (f i') (σ.symm i') hi
      rw [(hf i').2, mul_one] at hz
      simp [e, h', hz]
  · refine ⟨σ.trans e, ?_⟩
    intro i j
    obtain ⟨i', rfl⟩ := e.surjective i
    change B (f i') j = if e i' = e (σ j) then 1 else 0
    simp only [e.injective.eq_iff]
    by_cases h' : i' = σ j
    · subst i'
      simpa [e] using (hf (σ j)).2
    · have hz := hoff i' (f i') j h'
      rw [(hf i').1, one_mul] at hz
      simpa [h', hz]

private theorem prod_entries_nonneg {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℤ))
    (hL : ∀ A ∈ L, ∀ i j, 0 ≤ A i j) : ∀ i j, 0 ≤ L.prod i j := by
  induction L with
  | nil =>
    intro i j
    simp only [List.prod_nil, Matrix.one_apply]
    split <;> decide
  | cons A L ih =>
    intro i j
    rw [List.prod_cons, Matrix.mul_apply]
    apply sum_nonneg
    intro k _
    exact mul_nonneg (hL A (by simp) i k) (ih (fun B hB => hL B (by simp [hB])) k j)

private theorem list_perm_of_prod {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℤ))
    (hL : ∀ A ∈ L, ∀ i j, 0 ≤ A i j)
    (h : pwIsPermMatrix L.prod) : ∀ A ∈ L, pwIsPermMatrix A := by
  induction L with
  | nil => simp
  | cons B L ih =>
    have hB : ∀ i j, 0 ≤ B i j := hL B (by simp)
    have hTail (A) (hA : A ∈ L) : ∀ i j, 0 ≤ A i j := hL A (by simp [hA])
    have hp := perm_of_mul hB (prod_entries_nonneg L hTail)
      (show pwIsPermMatrix (B * L.prod) from by simpa using h)
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact hp.1
    · exact ih hTail hp.2 A hA

theorem wishpool_solution : wishpool_target_prop := by
  intro n m M hM hP j
  have hL (A) (hA : A ∈ (List.ofFn M).reverse) : ∀ i k, 0 ≤ A i k := by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' M A).mp (List.mem_reverse.mp hA)
    exact hM i
  exact list_perm_of_prod (List.ofFn M).reverse hL hP (M j)
    (List.mem_reverse.mpr ((List.mem_ofFn' M (M j)).mpr ⟨j, rfl⟩))
