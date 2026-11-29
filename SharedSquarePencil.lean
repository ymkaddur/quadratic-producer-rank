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

/-! ## Multiplicity: the extra squares count the largest complex eigenspace

The real form of the eigenspace of `s + it` is the space of pairs `(u, v)` with `u + iv` in the
kernel of `B - (s + it)A`, i.e. `(B - sA)u + tAv = 0` and `(B - sA)v - tAu = 0`. If the
eigenvalue has geometric multiplicity `g`, this real space has dimension `2g`. -/

/-- The linear map whose kernel is the real form of the eigenspace of `s + it`. -/
def eigenpairMap {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ((B - s • A).mulVecLin ∘ₗ LinearMap.fst ℝ _ _ + t • (A.mulVecLin ∘ₗ LinearMap.snd ℝ _ _)).prod
    ((B - s • A).mulVecLin ∘ₗ LinearMap.snd ℝ _ _ - t • (A.mulVecLin ∘ₗ LinearMap.fst ℝ _ _))

/-- The real form of the eigenspace of `s + it`. -/
def eigenpairSpace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  LinearMap.ker (eigenpairMap A B s t)

theorem mem_eigenpairSpace {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {s t : ℝ}
    {x : (Fin n → ℝ) × (Fin n → ℝ)} :
    x ∈ eigenpairSpace A B s t ↔
      (B - s • A) *ᵥ x.1 + t • (A *ᵥ x.2) = 0 ∧ (B - s • A) *ᵥ x.2 - t • (A *ᵥ x.1) = 0 := by
  simp [eigenpairSpace, eigenpairMap, sub_mulVec, smul_mulVec]

/-- `Lᵀ diag(β) L - s Lᵀ diag(α) L = Lᵀ diag(β - sα) L`. -/
theorem factored_sub_smul {n r : ℕ} (L : Matrix (Fin r) (Fin n) ℝ) (α β : Fin r → ℝ) (s : ℝ) :
    Lᵀ * diagonal β * L - s • (Lᵀ * diagonal α * L) =
      Lᵀ * diagonal (fun j => β j - s * α j) * L := by
  have hd : diagonal (fun j => β j - s * α j) = diagonal β - s • diagonal α := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Multiplicity lower bound.** If `A = Lᵀ diag(α) L` is invertible and `B = Lᵀ diag(β) L`, with
`r` rows in `L`, then the real form of every eigenspace of a non-real eigenvalue `s + it` has
dimension at most `2(r - n)`: a non-real eigenvalue of geometric multiplicity `g` forces at
least `n + g` shared squares. -/
theorem multiplicity_lower_bound {n r : ℕ} (L : Matrix (Fin r) (Fin n) ℝ) (α β : Fin r → ℝ)
    (hA : (Lᵀ * diagonal α * L).det ≠ 0) {s t : ℝ} (ht : t ≠ 0) :
    Module.finrank ℝ (eigenpairSpace (Lᵀ * diagonal α * L) (Lᵀ * diagonal β * L) s t) + 2 * n ≤
      2 * r := by
  classical
  set A := Lᵀ * diagonal α * L with hAdef
  set B := Lᵀ * diagonal β * L with hBdef
  set c : Fin r → ℝ := fun j => β j - s * α j with hc
  set S := eigenpairSpace A B s t with hSdef
  set K := LinearMap.ker Lᵀ.mulVecLin with hK
  -- the transported map
  let Φ : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin r → ℝ) × (Fin r → ℝ)) :=
    ((diagonal c).mulVecLin ∘ₗ L.mulVecLin ∘ₗ LinearMap.fst ℝ _ _ +
        t • ((diagonal α).mulVecLin ∘ₗ L.mulVecLin ∘ₗ LinearMap.snd ℝ _ _)).prod
      ((diagonal c).mulVecLin ∘ₗ L.mulVecLin ∘ₗ LinearMap.snd ℝ _ _ -
        t • ((diagonal α).mulVecLin ∘ₗ L.mulVecLin ∘ₗ LinearMap.fst ℝ _ _))
  have hBA : B - s • A = Lᵀ * diagonal c * L := factored_sub_smul L α β s
  have hfac : ∀ (γ : Fin r → ℝ) (u : Fin n → ℝ),
      (Lᵀ * diagonal γ * L) *ᵥ u = Lᵀ *ᵥ (diagonal γ *ᵥ (L *ᵥ u)) := by
    intro γ u
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hΦ : ∀ x, Φ x = (diagonal c *ᵥ (L *ᵥ x.1) + t • (diagonal α *ᵥ (L *ᵥ x.2)),
      diagonal c *ᵥ (L *ᵥ x.2) - t • (diagonal α *ᵥ (L *ᵥ x.1))) := fun x => rfl
  have hΦ₁ : ∀ x, Lᵀ *ᵥ (Φ x).1 = (B - s • A) *ᵥ x.1 + t • (A *ᵥ x.2) := by
    intro x
    rw [hΦ x, hBA, hfac, hAdef, hfac, mulVec_add, mulVec_smul]
  have hΦ₂ : ∀ x, Lᵀ *ᵥ (Φ x).2 = (B - s • A) *ᵥ x.2 - t • (A *ᵥ x.1) := by
    intro x
    rw [hΦ x, hBA, hfac, hAdef, hfac, mulVec_sub, mulVec_smul]
  -- Φ is injective
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    set p := L *ᵥ x.1
    set q := L *ᵥ x.2
    have e₁ : ∀ j, c j * p j + t * (α j * q j) = 0 := by
      intro j
      have h := congrFun (congrArg Prod.fst hx) j
      rw [hΦ x] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Prod.fst_zero,
        Pi.zero_apply] at h
      exact h
    have e₂ : ∀ j, c j * q j - t * (α j * p j) = 0 := by
      intro j
      have h := congrFun (congrArg Prod.snd hx) j
      rw [hΦ x] at h
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Prod.snd_zero,
        Pi.zero_apply] at h
      exact h
    have hz : ∀ j, α j * p j = 0 ∧ α j * q j = 0 := by
      intro j
      by_cases hαj : α j = 0
      · simp [hαj]
      · have hpos : 0 < c j ^ 2 + t ^ 2 * α j ^ 2 := by
          have : 0 < t ^ 2 * α j ^ 2 :=
            mul_pos (lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht)))
              (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hαj)))
          nlinarith [sq_nonneg (c j)]
        have hp : (c j ^ 2 + t ^ 2 * α j ^ 2) * p j = 0 := by
          linear_combination c j * e₁ j - (t * α j) * e₂ j
        have hq : (c j ^ 2 + t ^ 2 * α j ^ 2) * q j = 0 := by
          linear_combination (t * α j) * e₁ j + c j * e₂ j
        rw [(mul_eq_zero.mp hp).resolve_left hpos.ne', (mul_eq_zero.mp hq).resolve_left hpos.ne']
        simp
    have hu : A *ᵥ x.1 = 0 := by
      rw [hAdef, hfac]
      have : diagonal α *ᵥ p = 0 := by
        ext j; simp [mulVec_diagonal, (hz j).1]
      rw [this, mulVec_zero]
    have hv : A *ᵥ x.2 = 0 := by
      rw [hAdef, hfac]
      have : diagonal α *ᵥ q = 0 := by
        ext j; simp [mulVec_diagonal, (hz j).2]
      rw [this, mulVec_zero]
    exact Prod.ext (eq_zero_of_mulVec_eq_zero hA hu) (eq_zero_of_mulVec_eq_zero hA hv)
  -- Φ sends the eigenspace into ker Lᵀ × ker Lᵀ
  have hmem₁ : ∀ x : S, (Φ x).1 ∈ K := by
    intro x
    have hx := (mem_eigenpairSpace.mp x.2).1
    simp only [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [hΦ₁]; exact hx
  have hmem₂ : ∀ x : S, (Φ x).2 ∈ K := by
    intro x
    have hx := (mem_eigenpairSpace.mp x.2).2
    simp only [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    rw [hΦ₂]; exact hx
  let Ψ : S →ₗ[ℝ] (K × K) :=
    (LinearMap.codRestrict K ((LinearMap.fst ℝ _ _ ∘ₗ Φ) ∘ₗ S.subtype) hmem₁).prod
      (LinearMap.codRestrict K ((LinearMap.snd ℝ _ _ ∘ₗ Φ) ∘ₗ S.subtype) hmem₂)
  have hΨ : Function.Injective Ψ := by
    intro x y hxy
    apply Subtype.ext
    apply hinj
    have h1 : (Φ x).1 = (Φ y).1 := congrArg (fun z : K × K => ((z.1 : K) : Fin r → ℝ)) hxy
    have h2 : (Φ x).2 = (Φ y).2 := congrArg (fun z : K × K => ((z.2 : K) : Fin r → ℝ)) hxy
    exact Prod.ext h1 h2
  have hle : Module.finrank ℝ S ≤ Module.finrank ℝ (K × K) :=
    LinearMap.finrank_le_finrank_of_injective hΨ
  rw [Module.finrank_prod] at hle
  -- rank-nullity for Lᵀ
  have hrankL : L.rank = n := by
    apply le_antisymm
    · simpa using rank_le_card_width L
    · have h := rank_of_isUnit A ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA))
      rw [Fintype.card_fin] at h
      calc n = A.rank := h.symm
        _ ≤ L.rank := rank_mul_le_right _ _
  have hnull := LinearMap.finrank_range_add_finrank_ker Lᵀ.mulVecLin
  have hrange : Module.finrank ℝ (LinearMap.range Lᵀ.mulVecLin) = n :=
    (rank_transpose L).trans hrankL
  rw [hrange, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hK] at hnull
  omega

theorem realizes_multiplicity_bound {n r : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    {s t : ℝ} (ht : t ≠ 0) (hr : Realizes A B r) :
    Module.finrank ℝ (eigenpairSpace A B s t) + 2 * n ≤ 2 * r := by
  obtain ⟨L, α, β, rfl, rfl⟩ := hr
  exact multiplicity_lower_bound L α β hA ht

/-! ## Two rotation blocks with equal speeds need six -/

/-- `2x₀x₁ + 2x₂x₃`: two rotation blocks with the same speed. -/
def B₂ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- The eigenvalue `i` has a two-dimensional eigenspace: four real independent vectors. -/
theorem four_le_finrank_eigenpairSpace : 4 ≤ Module.finrank ℝ (eigenpairSpace A₀ B₂ 0 1) := by
  let w : Fin 4 → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    ![(![1, 0, 0, 0], ![0, 1, 0, 0]), (![0, -1, 0, 0], ![1, 0, 0, 0]),
      (![0, 0, 1, 0], ![0, 0, 0, 1]), (![0, 0, 0, -1], ![0, 0, 1, 0])]
  have hw : ∀ i, w i ∈ eigenpairSpace A₀ B₂ 0 1 := by
    intro i
    rw [mem_eigenpairSpace]
    fin_cases i <;> constructor <;> ext j <;> fin_cases j <;>
      simp [w, A₀, B₂, mulVec, dotProduct, diagonal_apply]
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun (congrArg Prod.fst hg) 0
    have h1 := congrFun (congrArg Prod.fst hg) 1
    have h2 := congrFun (congrArg Prod.fst hg) 2
    have h3 := congrFun (congrArg Prod.fst hg) 3
    simp [w, Fin.sum_univ_four] at h0 h1 h2 h3
    fin_cases i <;> simp <;> linarith
  have h := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h
  calc 4 = Module.finrank ℝ (Submodule.span ℝ (Set.range w)) := h.symm
    _ ≤ Module.finrank ℝ (eigenpairSpace A₀ B₂ 0 1) := by
      apply Submodule.finrank_mono
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hw i

/-- Six blockwise squares: `x₀², x₁², (x₀+x₁)², x₂², x₃², (x₂+x₃)²`. -/
def L₂ : Matrix (Fin 6) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 1, 1]

theorem realizes_six : Realizes A₀ B₂ 6 := by
  refine ⟨L₂, ![1, -1, 0, 1, -1, 0], ![-1, -1, 1, -1, -1, 1], ?_, ?_⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [A₀, B₂, L₂, mul_apply, Fin.sum_univ_succ, diagonal_apply]

/-- **Exact minimum six for equal speeds.** With speeds `1` and `1` no square can be shared:
the minimum is `6 = 3 + 3`, against `5` for the distinct speeds `1` and `2` (`minimum_five`). -/
theorem minimum_six : Realizes A₀ B₂ 6 ∧ ∀ r, Realizes A₀ B₂ r → 6 ≤ r := by
  refine ⟨realizes_six, fun r hr => ?_⟩
  have h := realizes_multiplicity_bound A₀_det one_ne_zero hr (s := 0)
  have h4 := four_le_finrank_eigenpairSpace
  omega

end SharedSquarePencil

end
