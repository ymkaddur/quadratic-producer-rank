import PaidPageAcquisition

open PaidPageAcquisition

/-- An independent signature spells out the kernel condition without using
the implementation predicate. Feasibility is imposed for every actual input. -/
example {X S V Y I : Type*} [AddGroup X] [AddGroup S] [AddGroup V] [AddGroup Y]
    (prepared : X →+ S) (page : I → X →+ V) (demand : X →+ Y) (fits : List I → Prop) :
    (∃ reader : S → Plan I V Y, ∀ x,
        (reader (prepared x)).run (fun i => page i x) = demand x ∧
        fits ((reader (prepared x)).route (fun i => page i x))) ↔
      ∃ path, fits path ∧ ∀ x, prepared x = 0 →
        (∀ i ∈ path, page i x = 0) → demand x = 0 :=
  adaptive_iff_schedule prepared page demand fits

/-- A one-dimensional setting selected after preparation is enough to force a
lossless early encoding. The encoder and decoder are unrestricted functions. -/
example {K J M : Type*} [Field K] [Fintype J] (k : J → K) (distinct : Function.Injective k)
    (e : {p : Polynomial K // p.natDegree < Fintype.card J} → M) (f : M → J → K)
    (h : ∀ p j, f (e p) j = p.val.eval (k j)) :
    ∀ p q, e p = e q → p = q := fun _ _ eq => late_decay_injective k distinct e f h eq
