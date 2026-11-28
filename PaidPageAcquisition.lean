import Mathlib

/-!
# Exact acquisition with paid observations

A prepared homomorphism is available when a demand is revealed. A deterministic
reader may then inspect cold homomorphisms and choose its next address from the
answers. Feasibility is a predicate on the entire ordered list of addresses.
-/

namespace PaidPageAcquisition

inductive Plan (I V Y : Type*) where
  | done (value : Y)
  | ask (address : I) (next : V → Plan I V Y)

variable {I V Y : Type*}

def Plan.run : Plan I V Y → (I → V) → Y
  | .done y, _ => y
  | .ask i next, read => (next (read i)).run read

def Plan.route : Plan I V Y → (I → V) → List I
  | .done _, _ => []
  | .ask i next, read => i :: (next (read i)).route read

/-- Agreement on the addresses seen on one run forces the same output. -/
theorem run_eq_of_agree (t : Plan I V Y) (f g : I → V)
    (h : ∀ i ∈ t.route f, g i = f i) : t.run g = t.run f := by
  induction t with
  | done => rfl
  | ask i next ih =>
    have hi : g i = f i := h i (by simp [Plan.route])
    simp only [Plan.run, hi]
    exact ih (f i) (fun j hj => h j (List.mem_cons_of_mem _ hj))

def scheduled : List I → (List V → Y) → Plan I V Y
  | [], decode => .done (decode [])
  | i :: rest, decode => .ask i (fun v => scheduled rest (fun vs => decode (v :: vs)))

theorem scheduled_run (s : List I) (decode : List V → Y) (f : I → V) :
    (scheduled s decode).run f = decode (s.map f) := by
  induction s generalizing decode with
  | nil => rfl
  | cons i rest ih => exact ih (fun vs => decode (f i :: vs))

theorem scheduled_route (s : List I) (decode : List V → Y) (f : I → V) :
    (scheduled s decode).route f = s := by
  induction s generalizing decode with
  | nil => rfl
  | cons i rest ih =>
    exact congrArg (List.cons i) (ih (fun vs => decode (f i :: vs)))

variable {X S : Type*} [AddGroup X] [AddGroup S] [AddGroup V] [AddGroup Y]

def Sufficient (a : X →+ S) (p : I → X →+ V) (d : X →+ Y) (s : List I) : Prop :=
  ∀ x, a x = 0 → (∀ i ∈ s, p i x = 0) → d x = 0

/-- The kernel inclusion supplies an output decoder on every attainable observation. -/
theorem sufficient_decoder (a : X →+ S) (p : I → X →+ V) (d : X →+ Y)
    (s : List I) (h : Sufficient a p d s) :
    ∃ dec : S → List V → Y, ∀ x, dec (a x) (s.map (fun i => p i x)) = d x := by
  classical
  let obs (x : X) := (a x, s.map (fun i => p i x))
  have same {x y : X} (he : obs x = obs y) : d x = d y := by
    have ha : a x = a y := congrArg Prod.fst he
    have hp : s.map (fun i => p i x) = s.map (fun i => p i y) := congrArg Prod.snd he
    have hz := h (x - y) (by rw [map_sub, ha, sub_self]) (by
      intro i hi
      have hi' := (List.map_inj_left.mp hp) i hi
      simpa only [map_sub, sub_eq_zero] using hi')
    simpa only [map_sub, sub_eq_zero] using hz
  refine ⟨fun v ys => if hobs : ∃ x, obs x = (v, ys) then d hobs.choose else 0, ?_⟩
  intro x
  have hx : ∃ y, obs y = (a x, s.map (fun i => p i x)) := ⟨x, rfl⟩
  simpa only [dif_pos hx] using same (x := hx.choose) (y := x) hx.choose_spec

/-- Adaptive acquisition and a single admissible separating list are equivalent.
The groups need not be commutative and feasibility need not be closed under deletion. -/
theorem adaptive_iff_schedule (a : X →+ S) (p : I → X →+ V) (d : X →+ Y)
    (allowed : List I → Prop) :
    (∃ plan : S → Plan I V Y, ∀ x,
      (plan (a x)).run (fun i => p i x) = d x ∧
      allowed ((plan (a x)).route (fun i => p i x))) ↔
    ∃ s, allowed s ∧ Sufficient a p d s := by
  constructor
  · rintro ⟨plan, correct⟩
    let t := plan (a 0)
    let f := fun i => p i 0
    refine ⟨t.route f, (correct 0).2, ?_⟩
    intro x ha hp
    have hax : a x = a 0 := ha.trans a.map_zero.symm
    have hr := run_eq_of_agree t f (fun i => p i x)
      (fun i hi => (hp i hi).trans (p i).map_zero.symm)
    calc
      d x = (plan (a x)).run (fun i => p i x) := (correct x).1.symm
      _ = t.run (fun i => p i x) := by rw [hax]
      _ = t.run f := hr
      _ = d 0 := (correct 0).1
      _ = 0 := d.map_zero
  · rintro ⟨s, hs, h⟩
    obtain ⟨dec, hd⟩ := sufficient_decoder a p d s h
    refine ⟨fun v => scheduled s (dec v), fun x => ⟨?_, ?_⟩⟩
    · exact (scheduled_run _ _ _).trans (hd x)
    · simpa only [scheduled_route] using hs

/-- Two scalar demands can each be recovered from one paid coordinate, while their
joint demand cannot. The initial message is constant. -/
theorem joint_requires_two :
    ¬ ∃ s : List Bool, s.length ≤ 1 ∧
      ∀ x : Bool → ZMod 2, (∀ i ∈ s, x i = 0) → x = 0 := by
  rintro ⟨s, hs, h⟩
  have missing : ∃ j : Bool, j ∉ s := by
    cases s with
    | nil => exact ⟨false, by simp⟩
    | cons i rest =>
      have hr : rest = [] := List.length_eq_zero_iff.mp (by simpa using hs)
      subst rest
      cases i <;> simp
  obtain ⟨j, hj⟩ := missing
  let x : Bool → ZMod 2 := fun i => if i = j then 1 else 0
  have hx := congrFun (h x (fun i hi => by
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    simp [x, hij])) j
  simp [x] at hx

/-- At least as many distinct late decay settings as coefficients force even a
nonlinear early message to distinguish all attainable histories. Histories are
represented by their response polynomials (Horner order). -/
theorem late_decay_injective {K J M : Type*} [Field K] [Fintype J]
    (rate : J → K) (hr : Function.Injective rate)
    (send : {p : Polynomial K // p.natDegree < Fintype.card J} → M)
    (decode : M → J → K)
    (correct : ∀ p j, decode (send p) j = p.val.eval (rate j)) :
    Function.Injective send := by
  intro p q he
  apply Subtype.ext
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hr
  · intro i
    rw [← correct p i, ← correct q i, he]
  · exact max_lt p.property q.property

/-- Once order has been discarded, the two histories with one event in two
slots give output values a and 1. Every common estimate incurs this loss. -/
theorem order_loss_lower (a estimate : ℝ) :
    (1 - a) / 2 ≤ max |a - estimate| |1 - estimate| := by
  have ha := neg_le_abs (a - estimate)
  have hb := le_abs_self (1 - estimate)
  have hc := le_max_left |a - estimate| |1 - estimate|
  have hd := le_max_right |a - estimate| |1 - estimate|
  linarith

theorem order_loss_attained (a : ℝ) (ha : a ≤ 1) :
    max |a - (1 + a) / 2| |1 - (1 + a) / 2| = (1 - a) / 2 := by
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  have h₁ : -(a - (1 + a) / 2) = (1 - a) / 2 := by ring
  have h₂ : 1 - (1 + a) / 2 = (1 - a) / 2 := by ring
  rw [h₁, h₂, max_self]

end PaidPageAcquisition
