import Mathlib

/-!
# Two quadratic readers sharing squares: a spectral obstruction and an exact instance

Two readers of one layer have quadratic laws `xᵀAx` and `xᵀBx` (`A`, `B` real symmetric
`n × n`). A *shared realization with `r` squares* is a matrix `L` with `r` rows (the linear
forms `ℓ_j`) and two weight vectors `α`, `β` with
`A = Lᵀ diag(α) L` and `B = Lᵀ diag(β) L`, i.e. `xᵀAx = Σ α_j ℓ_j(x)²` and
`xᵀBx = Σ β_j ℓ_j(x)²`.

* `eigenpair_eq_zero` (**spectral obstruction**): with a square `L` and `A` invertible, the
  pencil has no non-real eigenpair. If `(B - sA)u + tAv = 0`, `(B - sA)v - tAu = 0` and
  `t ≠ 0`, then `u = v = 0`.
* `lower_bound`: hence, if `A` is invertible and `A⁻¹B` has a non-real eigenvalue `s + it`
  (witnessed by real vectors `u`, `v` not both zero), every shared realization uses at least
  `n + 1` squares.
* `minimum_five`: the four-variable pair `x₀² - x₁² + x₂² - x₃²`, `2x₀x₁ + 4x₂x₃` (two rotation
  blocks with distinct speeds `1` and `2`) is realized by exactly five shared squares
  (`five_squares` gives explicit integer forms), while `blockwise_cost` shows that realizing the
  two blocks separately costs at least `3 + 3 = 6`.

The general upper bound (one extra square suffices whenever `A⁻¹B` has `n` distinct
eigenvalues, real or not) is a written proof by bordering; it is not formalized here.
-/

noncomputable section

namespace SharedSquarePencil

open Matrix

/-- `r` shared weighted squares realize the pair of symmetric laws `(A, B)`. -/
def Realizes {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ (L : Matrix (Fin r) (Fin n) ℝ) (α β : Fin r → ℝ),
    A = Lᵀ * diagonal α * L ∧ B = Lᵀ * diagonal β * L

/-- `(Lᵀ diag(γ) L) u = Lᵀ (γ ⊙ L u)`. -/
theorem factored_mulVec {n r : ℕ} (L : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → ℝ)
    (u : Fin n → ℝ) :
    (Lᵀ * diagonal γ * L) *ᵥ u = Lᵀ *ᵥ (fun i => γ i * (L *ᵥ u) i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec_diagonal]

/-- **Spectral obstruction.** A pair realized by `n` shared squares, with `A` invertible, has no
non-real eigenpair: `(B - sA)u + tAv = 0`, `(B - sA)v - tAu = 0`, `t ≠ 0` force `u = v = 0`. -/
theorem eigenpair_eq_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (hA : (Lᵀ * diagonal α * L).det ≠ 0) {s t : ℝ} (ht : t ≠ 0) {u v : Fin n → ℝ}
    (h₁ : (Lᵀ * diagonal β * L - s • (Lᵀ * diagonal α * L)) *ᵥ u
        + t • ((Lᵀ * diagonal α * L) *ᵥ v) = 0)
    (h₂ : (Lᵀ * diagonal β * L - s • (Lᵀ * diagonal α * L)) *ᵥ v
        - t • ((Lᵀ * diagonal α * L) *ᵥ u) = 0) :
    u = 0 ∧ v = 0 := by
  have hprod : L.det * (∏ i, α i) * L.det ≠ 0 := by
    simpa [det_mul, det_transpose, det_diagonal] using hA
  have hL : L.det ≠ 0 := fun h => hprod (by rw [h]; ring)
  have hLt : Lᵀ.det ≠ 0 := by rwa [det_transpose]
  have hα : ∀ i, α i ≠ 0 := by
    have hp : ∏ i, α i ≠ 0 := fun h => hprod (by rw [h]; ring)
    exact fun i => (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
  set p := L *ᵥ u with hp
  set q := L *ᵥ v with hq
  -- push both equations through `Lᵀ`
  have e₁ : Lᵀ *ᵥ (fun i => (β i - s * α i) * p i + t * (α i * q i)) = 0 := by
    rw [← h₁, sub_mulVec, smul_mulVec, factored_mulVec, factored_mulVec, factored_mulVec]
    rw [← mulVec_smul, ← mulVec_smul, ← mulVec_sub, ← mulVec_add]
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e₂ : Lᵀ *ᵥ (fun i => (β i - s * α i) * q i - t * (α i * p i)) = 0 := by
    rw [← h₂, sub_mulVec, smul_mulVec, factored_mulVec, factored_mulVec, factored_mulVec]
    rw [← mulVec_smul, ← mulVec_smul, ← mulVec_sub, ← mulVec_sub]
    congr 1
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have z₁ := eq_zero_of_mulVec_eq_zero hLt e₁
  have z₂ := eq_zero_of_mulVec_eq_zero hLt e₂
  have hpq : ∀ i, p i = 0 ∧ q i = 0 := by
    intro i
    have a₁ := congrFun z₁ i
    have a₂ := congrFun z₂ i
    simp only [Pi.zero_apply] at a₁ a₂
    have hpos : 0 < (β i - s * α i) ^ 2 + t ^ 2 * α i ^ 2 := by
      have : 0 < t ^ 2 * α i ^ 2 :=
        mul_pos (lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht)))
          (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hα i))))
      nlinarith [sq_nonneg (β i - s * α i)]
    have hp0 : ((β i - s * α i) ^ 2 + t ^ 2 * α i ^ 2) * p i = 0 := by
      linear_combination (β i - s * α i) * a₁ - (t * α i) * a₂
    have hq0 : ((β i - s * α i) ^ 2 + t ^ 2 * α i ^ 2) * q i = 0 := by
      linear_combination (t * α i) * a₁ + (β i - s * α i) * a₂
    exact ⟨(mul_eq_zero.mp hp0).resolve_left hpos.ne',
      (mul_eq_zero.mp hq0).resolve_left hpos.ne'⟩
  have hp' : L *ᵥ u = 0 := by ext i; exact (hpq i).1
  have hq' : L *ᵥ v = 0 := by ext i; exact (hpq i).2
  exact ⟨eq_zero_of_mulVec_eq_zero hL hp', eq_zero_of_mulVec_eq_zero hL hq'⟩

/-- **Lower bound.** If `A` is invertible and `(A, B)` has a non-real eigenpair, every shared
realization needs at least `n + 1` squares. -/
theorem lower_bound {n r : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    {s t : ℝ} (ht : t ≠ 0) {u v : Fin n → ℝ} (huv : u ≠ 0 ∨ v ≠ 0)
    (h₁ : (B - s • A) *ᵥ u + t • (A *ᵥ v) = 0) (h₂ : (B - s • A) *ᵥ v - t • (A *ᵥ u) = 0)
    (hr : Realizes A B r) : n + 1 ≤ r := by
  obtain ⟨L, α, β, rfl, rfl⟩ := hr
  have hunit : IsUnit (Lᵀ * diagonal α * L) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA)
  have hn : n ≤ r := by
    have h := rank_of_isUnit _ hunit
    rw [Fintype.card_fin] at h
    calc n = (Lᵀ * diagonal α * L).rank := h.symm
      _ ≤ L.rank := rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin r) := rank_le_card_height _
      _ = r := Fintype.card_fin r
  rcases Nat.lt_or_ge n r with h | h
  · omega
  · have hrn : r = n := le_antisymm h hn
    subst hrn
    have := eigenpair_eq_zero L α β hA ht h₁ h₂
    rcases huv with hu | hv
    · exact absurd this.1 hu
    · exact absurd this.2 hv

/-! ## Two rotation blocks with distinct speeds -/

/-- `x₀² - x₁² + x₂² - x₃²`. -/
def A₀ : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]

/-- `2x₀x₁ + 4x₂x₃`. -/
def B₀ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 2; 0, 0, 2, 0]

theorem A₀_det : A₀.det ≠ 0 := by
  simp [A₀, det_diagonal, Fin.prod_univ_four]

/-- The eigenvalue `i` of the first block, as a real eigenpair `u + iv`. -/
theorem A₀B₀_eigenpair :
    (B₀ - (0 : ℝ) • A₀) *ᵥ ![1, 0, 0, 0] + (1 : ℝ) • (A₀ *ᵥ ![0, 1, 0, 0]) = 0 ∧
    (B₀ - (0 : ℝ) • A₀) *ᵥ ![0, 1, 0, 0] - (1 : ℝ) • (A₀ *ᵥ ![1, 0, 0, 0]) = 0 := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [A₀, B₀, mulVec, dotProduct, diagonal_apply]

/-- Explicit integer forms: `ℓ₁ = -2x₀ - 4x₁ - 5x₂ + 5x₃`, `ℓ₂ = 5x₀ + 5x₁ + 4x₂ - 8x₃`,
`ℓ₃ = -x₀ + x₃`, `ℓ₄ = 5x₀ - 5x₁ - 4x₂ - 8x₃`, `ℓ₅ = -2x₀ + 4x₁ + 5x₂ + 5x₃`. -/
def L₀ : Matrix (Fin 5) (Fin 4) ℝ :=
  !![-2, -4, -5, 5; 5, 5, 4, -8; -1, 0, 0, 1; 5, -5, -4, -8; -2, 4, 5, 5]

def α₀ : Fin 5 → ℝ := ![1 / 18, -1 / 18, 10 / 3, -1 / 18, 1 / 18]

def β₀ : Fin 5 → ℝ := ![-1 / 9, 1 / 18, 0, -1 / 18, 1 / 9]

/-- **Five shared squares**, as polynomial identities:
`18(x₀² - x₁² + x₂² - x₃²) = ℓ₁² - ℓ₂² + 60ℓ₃² - ℓ₄² + ℓ₅²` and
`18(2x₀x₁ + 4x₂x₃) = -2ℓ₁² + ℓ₂² - ℓ₄² + 2ℓ₅²`. -/
theorem five_squares (x₀ x₁ x₂ x₃ : ℝ) :
    18 * (x₀ ^ 2 - x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2) =
      (-2 * x₀ - 4 * x₁ - 5 * x₂ + 5 * x₃) ^ 2 - (5 * x₀ + 5 * x₁ + 4 * x₂ - 8 * x₃) ^ 2
      + 60 * (-x₀ + x₃) ^ 2 - (5 * x₀ - 5 * x₁ - 4 * x₂ - 8 * x₃) ^ 2
      + (-2 * x₀ + 4 * x₁ + 5 * x₂ + 5 * x₃) ^ 2 ∧
    18 * (2 * x₀ * x₁ + 4 * x₂ * x₃) =
      -2 * (-2 * x₀ - 4 * x₁ - 5 * x₂ + 5 * x₃) ^ 2 + (5 * x₀ + 5 * x₁ + 4 * x₂ - 8 * x₃) ^ 2
      - (5 * x₀ - 5 * x₁ - 4 * x₂ - 8 * x₃) ^ 2
      + 2 * (-2 * x₀ + 4 * x₁ + 5 * x₂ + 5 * x₃) ^ 2 := by
  constructor <;> ring

/-- The same certificate at the matrix level. -/
theorem realizes_five : Realizes A₀ B₀ 5 := by
  refine ⟨L₀, α₀, β₀, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [A₀, B₀, L₀, α₀, β₀, mul_apply, Fin.sum_univ_five, diagonal_apply] <;> norm_num

/-- **Exact minimum: five.** Five shared squares realize the pair and four do not. -/
theorem minimum_five : Realizes A₀ B₀ 5 ∧ ∀ r, Realizes A₀ B₀ r → 5 ≤ r := by
  refine ⟨realizes_five, fun r hr => ?_⟩
  have h := lower_bound (u := ![1, 0, 0, 0]) (v := ![0, 1, 0, 0]) A₀_det one_ne_zero
    (Or.inl (by intro h; have := congrFun h 0; simp at this))
    A₀B₀_eigenpair.1 A₀B₀_eigenpair.2 hr
  simpa using h

/-! ## Realizing the blocks separately costs six -/

/-- `x² - y²`. -/
def A₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]

/-- `2σxy`, the second block law with speed `σ`. -/
def Bσ (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, σ; σ, 0]

/-- Each rotation block with nonzero speed needs three squares on its own. -/
theorem block_needs_three {σ : ℝ} (hσ : σ ≠ 0) {r : ℕ} (hr : Realizes A₁ (Bσ σ) r) : 3 ≤ r := by
  have hdet : A₁.det ≠ 0 := by simp [A₁, det_diagonal]
  have h := lower_bound (s := 0) (t := σ) (u := ![1, 0]) (v := ![0, 1]) hdet hσ
    (Or.inl (by intro h; have := congrFun h 0; simp at this))
    (by ext i; fin_cases i <;> simp [A₁, Bσ])
    (by ext i; fin_cases i <;> simp [A₁, Bσ]) hr
  simpa using h

/-- **Blockwise realizations cost at least `3 + 3`**, one more than the shared minimum. -/
theorem blockwise_cost {r₁ r₂ : ℕ} (h₁ : Realizes A₁ (Bσ 1) r₁) (h₂ : Realizes A₁ (Bσ 2) r₂) :
    6 ≤ r₁ + r₂ := by
  have := block_needs_three one_ne_zero h₁
  have := block_needs_three two_ne_zero h₂
  omega

end SharedSquarePencil

end
