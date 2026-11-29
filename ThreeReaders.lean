import Mathlib

/-!
# Three quadratic readers: the Koszul lower bound

Three readers of one layer have symmetric laws `A`, `B`, `C`. A shared realization with `r`
squares is `A = Lᵀ diag(α) L`, `B = Lᵀ diag(β) L`, `C = Lᵀ diag(γ) L` for one `L` with `r` rows.

* `koszul_lower_bound`: if `A` is invertible, every shared realization satisfies
  `rank(B A⁻¹ C - C A⁻¹ B) + 2n ≤ 2r`. This is Strassen's commutator bound (1983), proved here
  through the Koszul flattening `[[0, C, -B], [-C, 0, A], [B, -A, 0]]`, whose rank is at most
  `2r` for every realization (each shared square contributes rank two) and at least
  `2n + rank(B A⁻¹ C - C A⁻¹ B)` (its kernel embeds in the kernel of the commutator).
  No hypothesis on the weights is needed.
* `minimum_six_three`: the readers `Σ xᵢ²`, `Σ (i+1) xᵢ²` and `2x₀x₁ + 2x₂x₃` on `ℝ⁴` need exactly
  six shared squares, although each pair of them is served by four.
-/

noncomputable section

namespace ThreeReaders

open Matrix
open scoped Kronecker

/-- `r` shared weighted squares realize three symmetric laws. -/
def Realizes3 {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ (L : Matrix (Fin r) (Fin n) ℝ) (α β γ : Fin r → ℝ),
    A = Lᵀ * diagonal α * L ∧ B = Lᵀ * diagonal β * L ∧ C = Lᵀ * diagonal γ * L

/-- Coefficient patterns of the Koszul flattening. -/
def JA : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, -1, 0]
def JB : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, -1; 0, 0, 0; 1, 0, 0]
def JC : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- The Koszul flattening `[[0, C, -B], [-C, 0, A], [B, -A, 0]]`. -/
def koszul {k : ℕ} (A B C : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℝ :=
  JA ⊗ₖ A + JB ⊗ₖ B + JC ⊗ₖ C

/-- The flattening is natural under congruence by `L`. -/
theorem koszul_congr {n r : ℕ} (L : Matrix (Fin r) (Fin n) ℝ) (X Y Z : Matrix (Fin r) (Fin r) ℝ) :
    koszul (Lᵀ * X * L) (Lᵀ * Y * L) (Lᵀ * Z * L) =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ L)ᵀ * koszul X Y Z *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ L) := by
  have ht : ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ L)ᵀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ Lᵀ := by
    rw [← kroneckerMap_transpose, transpose_one]
  have key : ∀ (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin r) (Fin r) ℝ),
      J ⊗ₖ (Lᵀ * M * L) = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ Lᵀ * (J ⊗ₖ M) *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ L) := by
    intro J M
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [ht]
  simp only [koszul, Matrix.add_mul, Matrix.mul_add, key]

/-- Entries of the flattening of diagonal laws. -/
theorem koszul_diagonal_apply {r : ℕ} (α β γ : Fin r → ℝ) (a b : Fin 3) (i k : Fin r) :
    koszul (diagonal α) (diagonal β) (diagonal γ) (a, i) (b, k) =
      if i = k then JA a b * α i + JB a b * β i + JC a b * γ i else 0 := by
  by_cases h : i = k
  · subst h; simp [koszul, kroneckerMap_apply]
  · simp [koszul, kroneckerMap_apply, h]

/-- **Each shared square contributes rank two**: the flattening of three diagonal laws of size
`r` has rank at most `2r`. -/
theorem rank_koszul_diagonal_le {r : ℕ} (α β γ : Fin r → ℝ) :
    (koszul (diagonal α) (diagonal β) (diagonal γ)).rank ≤ 2 * r := by
  classical
  set α' : Fin r → ℝ := fun j => if α j = 0 ∧ β j = 0 ∧ γ j = 0 then 1 else α j with hα'
  let w : Fin 3 → Fin r → ℝ := ![α', β, γ]
  let U : Matrix (Fin 3 × Fin r) (Fin r) ℝ := Matrix.of fun p j => if p.2 = j then w p.1 j else 0
  have hKU : koszul (diagonal α) (diagonal β) (diagonal γ) * U = 0 := by
    ext ⟨a, i⟩ j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [koszul_diagonal_apply, U, Matrix.of_apply, Matrix.zero_apply]
    rw [Fin.sum_univ_three]
    by_cases hij : i = j
    · subst hij
      by_cases hz : α i = 0 ∧ β i = 0 ∧ γ i = 0
      · fin_cases a <;> simp [w, hα', hz, JA, JB, JC]
      · fin_cases a <;> simp [w, hα', hz, JA, JB, JC] <;> ring
    · fin_cases a <;> simp [w, hij, JA, JB, JC]
  have hUU : Uᵀ * U = diagonal (fun j => α' j ^ 2 + β j ^ 2 + γ j ^ 2) := by
    ext j j'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    by_cases hjj : j = j'
    · subst hjj; simp [U, w, sq, transpose_apply, Matrix.of_apply]
    · have hjj' : ¬ j' = j := fun h => hjj h.symm
      simp [U, w, hjj, hjj', transpose_apply, Matrix.of_apply]
  have hpos : ∀ j, α' j ^ 2 + β j ^ 2 + γ j ^ 2 ≠ 0 := by
    intro j
    by_cases hz : α j = 0 ∧ β j = 0 ∧ γ j = 0
    · simp [hα', hz]
    · have : α' j = α j := by simp [hα', hz]
      rw [this]
      intro h0
      apply hz
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (α j), sq_nonneg (β j), sq_nonneg (γ j)]
  have hrankUU : (Uᵀ * U).rank = r := by
    rw [hUU, rank_diagonal]
    simp [hpos]
  have hU : r ≤ U.rank := by
    calc r = (Uᵀ * U).rank := hrankUU.symm
      _ ≤ U.rank := rank_mul_le_right _ _
  have h := rank_add_rank_le_card_of_mul_eq_zero hKU
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- Block form of the flattening applied to a vector `(x, y, z)`. -/
theorem koszul_mulVec {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) (v : Fin 3 × Fin n → ℝ) (i : Fin n) :
    (koszul A B C *ᵥ v) (0, i) = (C *ᵥ fun k => v (1, k)) i - (B *ᵥ fun k => v (2, k)) i ∧
    (koszul A B C *ᵥ v) (1, i) = (A *ᵥ fun k => v (2, k)) i - (C *ᵥ fun k => v (0, k)) i ∧
    (koszul A B C *ᵥ v) (2, i) = (B *ᵥ fun k => v (0, k)) i - (A *ᵥ fun k => v (1, k)) i := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [mulVec, dotProduct, koszul, Matrix.add_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [JA, JB, JC]
    ring

/-- **The flattening sees the commutator**: if `A` is invertible, the kernel of the flattening
embeds in the kernel of `B A⁻¹ C - C A⁻¹ B`, so its rank is at least `2n + rank`. -/
theorem rank_koszul_ge {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    (B * A⁻¹ * C - C * A⁻¹ * B).rank + 2 * n ≤ (koszul A B C).rank := by
  classical
  set K := B * A⁻¹ * C - C * A⁻¹ * B with hK
  set M := koszul A B C with hM
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hinv : A⁻¹ * A = 1 := nonsing_inv_mul A hu
  -- the projection v ↦ v(0, ·)
  let π : (Fin 3 × Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ (fun i => (0, i))
  have hmaps : ∀ v ∈ LinearMap.ker M.mulVecLin, π v ∈ LinearMap.ker K.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    set x : Fin n → ℝ := fun k => v (0, k)
    set y : Fin n → ℝ := fun k => v (1, k)
    set z : Fin n → ℝ := fun k => v (2, k)
    have e : ∀ i, (C *ᵥ y) i - (B *ᵥ z) i = 0 ∧ (A *ᵥ z) i - (C *ᵥ x) i = 0 ∧
        (B *ᵥ x) i - (A *ᵥ y) i = 0 := by
      intro i
      obtain ⟨h0, h1, h2⟩ := koszul_mulVec A B C v i
      refine ⟨?_, ?_, ?_⟩
      · rw [← h0]; exact congrFun hv (0, i)
      · rw [← h1]; exact congrFun hv (1, i)
      · rw [← h2]; exact congrFun hv (2, i)
    have hz : A *ᵥ z = C *ᵥ x := funext fun i => sub_eq_zero.mp (e i).2.1
    have hy : A *ᵥ y = B *ᵥ x := funext fun i => (sub_eq_zero.mp (e i).2.2).symm
    have hz' : z = A⁻¹ *ᵥ (C *ᵥ x) := by rw [← hz, mulVec_mulVec, hinv, one_mulVec]
    have hy' : y = A⁻¹ *ᵥ (B *ᵥ x) := by rw [← hy, mulVec_mulVec, hinv, one_mulVec]
    have hcy : C *ᵥ y = B *ᵥ z := funext fun i => sub_eq_zero.mp (e i).1
    show K *ᵥ x = 0
    rw [hK, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      ← hz', ← hy', hcy, sub_self]
  have hinj : ∀ v ∈ LinearMap.ker M.mulVecLin, π v = 0 → v = 0 := by
    intro v hv h0
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hx : (fun k => v (0, k)) = 0 := h0
    have e : ∀ i, (A *ᵥ fun k => v (2, k)) i - (C *ᵥ fun k => v (0, k)) i = 0 ∧
        (B *ᵥ fun k => v (0, k)) i - (A *ᵥ fun k => v (1, k)) i = 0 := by
      intro i
      obtain ⟨-, h1, h2⟩ := koszul_mulVec A B C v i
      exact ⟨by rw [← h1]; exact congrFun hv (1, i), by rw [← h2]; exact congrFun hv (2, i)⟩
    have hz : A *ᵥ (fun k => v (2, k)) = 0 := by
      funext i; have := (e i).1; rw [hx, mulVec_zero] at this; simpa using this
    have hy : A *ᵥ (fun k => v (1, k)) = 0 := by
      funext i; have := (e i).2; rw [hx, mulVec_zero] at this; simpa using this
    have hz0 := eq_zero_of_mulVec_eq_zero hA hz
    have hy0 := eq_zero_of_mulVec_eq_zero hA hy
    funext ⟨a, k⟩
    fin_cases a
    · exact congrFun hx k
    · exact congrFun hy0 k
    · exact congrFun hz0 k
  -- dimension count
  let ψ : LinearMap.ker M.mulVecLin →ₗ[ℝ] LinearMap.ker K.mulVecLin :=
    LinearMap.codRestrict _ (π ∘ₗ (LinearMap.ker M.mulVecLin).subtype) fun v => hmaps v v.2
  have hψ : Function.Injective ψ := by
    intro v w hvw
    have h : π (v : Fin 3 × Fin n → ℝ) = π w := congrArg Subtype.val hvw
    apply Subtype.ext
    have hd : π ((v : Fin 3 × Fin n → ℝ) - w) = 0 := by rw [map_sub, h, sub_self]
    have hmem : (v : Fin 3 × Fin n → ℝ) - w ∈ LinearMap.ker M.mulVecLin :=
      Submodule.sub_mem _ v.2 w.2
    exact sub_eq_zero.mp (hinj _ hmem hd)
  have hle := LinearMap.finrank_le_finrank_of_injective hψ
  have hM' := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hK' := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hM'
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hK'
  have hrM : M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) := rfl
  have hrK : K.rank = Module.finrank ℝ (LinearMap.range K.mulVecLin) := rfl
  omega

/-- **Koszul (Strassen) lower bound for three readers.** -/
theorem koszul_lower_bound {n r : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (h : Realizes3 A B C r) : (B * A⁻¹ * C - C * A⁻¹ * B).rank + 2 * n ≤ 2 * r := by
  obtain ⟨L, α, β, γ, rfl, rfl, rfl⟩ := h
  have h1 := rank_koszul_ge (Lᵀ * diagonal α * L) (Lᵀ * diagonal β * L) (Lᵀ * diagonal γ * L) hA
  have h2 : (koszul (Lᵀ * diagonal α * L) (Lᵀ * diagonal β * L)
      (Lᵀ * diagonal γ * L)).rank ≤ 2 * r := by
    rw [koszul_congr]
    calc _ ≤ (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ L)ᵀ *
            koszul (diagonal α) (diagonal β) (diagonal γ)).rank := rank_mul_le_left _ _
      _ ≤ (koszul (diagonal α) (diagonal β) (diagonal γ)).rank := rank_mul_le_right _ _
      _ ≤ 2 * r := rank_koszul_diagonal_le α β γ
  omega

/-! ## Three readers on `ℝ⁴` that need six squares -/

def A₃ : Matrix (Fin 4) (Fin 4) ℝ := 1

def B₃ : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 2, 3, 4]

def C₃ : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- The commutator `B₃ C₃ - C₃ B₃`, computed. -/
def K₃ : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

theorem commutator_eq : B₃ * A₃⁻¹ * C₃ - C₃ * A₃⁻¹ * B₃ = K₃ := by
  have hA : A₃⁻¹ = 1 := by simp [A₃]
  rw [hA, Matrix.mul_one, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, B₃, diagonal_mul, mul_diagonal]
  fin_cases i <;> fin_cases j <;> norm_num [C₃, K₃]

/-- `K₃` squares to `-1`, so it has full rank four. -/
theorem commutator_rank : (B₃ * A₃⁻¹ * C₃ - C₃ * A₃⁻¹ * B₃).rank = 4 := by
  rw [commutator_eq]
  have hsq : K₃ * (-K₃) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K₃, mul_apply, Fin.sum_univ_four, one_apply]
  have hu : IsUnit K₃ := (isUnit_iff_isUnit_det K₃).mpr (isUnit_det_of_right_inverse hsq)
  simpa using rank_of_isUnit K₃ hu

def L₃ : Matrix (Fin 6) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 1, 1]

theorem realizes_six : Realizes3 A₃ B₃ C₃ 6 := by
  refine ⟨L₃, ![1, 1, 0, 1, 1, 0], ![1, 2, 0, 3, 4, 0], ![-1, -1, 1, -1, -1, 1], ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [A₃, B₃, C₃, L₃, mul_apply, Fin.sum_univ_succ, diagonal_apply, one_apply]

/-- Two shared readers: `r` squares realize `(A, B)`. -/
def Realizes2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) : Prop :=
  ∃ (L : Matrix (Fin r) (Fin n) ℝ) (α β : Fin r → ℝ),
    A = Lᵀ * diagonal α * L ∧ B = Lᵀ * diagonal β * L

/-- `Σ xᵢ²` and `Σ (i+1) xᵢ²` share the four squares `xᵢ²`. -/
theorem pair_AB : Realizes2 A₃ B₃ 4 := by
  refine ⟨1, ![1, 1, 1, 1], ![1, 2, 3, 4], ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [A₃, B₃]

/-- `Σ xᵢ²` and `2x₀x₁ + 2x₂x₃` share `(x₀ ± x₁)²`, `(x₂ ± x₃)²`. -/
theorem pair_AC : Realizes2 A₃ C₃ 4 := by
  refine ⟨!![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1], ![1 / 2, 1 / 2, 1 / 2, 1 / 2],
    ![1 / 2, -1 / 2, 1 / 2, -1 / 2], ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [A₃, C₃, mul_apply, Fin.sum_univ_four, diagonal_apply] <;> norm_num

/-- **Exactly six.** The pairs `(A₃, B₃)` and `(A₃, C₃)` are each served by four squares
(`pair_AB`, `pair_AC`), and so is `(B₃, C₃)` since `B₃⁻¹C₃` has real distinct eigenvalues `±1/√2`
(irrational forms, not formalized here); the three readers together need six. -/
theorem minimum_six_three : Realizes3 A₃ B₃ C₃ 6 ∧ ∀ r, Realizes3 A₃ B₃ C₃ r → 6 ≤ r := by
  refine ⟨realizes_six, fun r hr => ?_⟩
  have hdet : A₃.det ≠ 0 := by simp [A₃]
  have h := koszul_lower_bound hdet hr
  rw [commutator_rank] at h
  omega

end ThreeReaders

end
