import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (c : (Fin n → Fin 2) → ℂ),
    let advance : Fin n → ℕ → Fin n :=
      fun i steps => ⟨(i.val + steps) % n, Nat.mod_lt _ hn⟩
    (∀ w, c (fun i => w (advance i 1)) = c w) →
    ((∃ (d : ℕ) (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
          (b : Fin 2) (i j : Fin d) (scale : ℂ),
        i ≠ j ∧ scale ≠ 0 ∧
        (∀ r s, A b r s = if r = i ∧ s = j then scale else 0) ∧
        (∀ w, Matrix.trace (List.ofFn fun k => A (w k)).prod = c w)) ↔
      (∃ b : Fin 2,
        let gapCount : (Fin n → Fin 2) → Fin n → ℕ := fun w p => by
          classical
          exact (Finset.univ.filter fun i : Fin n =>
            w i = b ∧ w (advance i (p.val + 1)) = b ∧
              ∀ t : Fin n, t.val < p.val → w (advance i (t.val + 1)) ≠ b).card
        let containsLetter : (Fin n → Fin 2) → Prop := fun w => ∃ i, w i = b
        let occursInSupport : Fin n → Prop := fun p =>
          ∃ w, containsLetter w ∧ c w ≠ 0 ∧ 0 < gapCount w p
        (∀ w, 0 < gapCount w ⟨0, hn⟩ → c w = 0) ∧
        (∀ w, containsLetter w → gapCount w ⟨0, hn⟩ = 0 → c w = 0 →
          ∃ p, 0 < gapCount w p ∧ ¬ occursInSupport p) ∧
        (∀ u v : (Fin n → Fin 2) → ℕ,
          (∀ w, 0 < u w + v w → containsLetter w ∧ c w ≠ 0) →
          (∀ p : Fin n, (Finset.univ.sum fun w => u w * gapCount w p) =
            (Finset.univ.sum fun w => v w * gapCount w p)) →
          (Finset.univ.prod fun w => c w ^ u w) =
            (Finset.univ.prod fun w => c w ^ v w))))
