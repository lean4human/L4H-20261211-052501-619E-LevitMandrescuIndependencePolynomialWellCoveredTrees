import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let independent (k : ℕ) (H : SimpleGraph (Fin k)) (S : Finset (Fin k)) : Prop :=
      ∀ v ∈ S, ∀ w ∈ S, ¬ H.Adj v w
    let maximalIndependent (k : ℕ) (H : SimpleGraph (Fin k)) (S : Finset (Fin k)) : Prop :=
      independent k H S ∧
        ∀ U : Finset (Fin k), S ⊆ U → independent k H U → U = S
    let wellCovered (k : ℕ) (H : SimpleGraph (Fin k)) : Prop :=
      ∀ S U : Finset (Fin k),
        maximalIndependent k H S → maximalIndependent k H U → S.card = U.card
    let coefficient (k : ℕ) (H : SimpleGraph (Fin k)) (j : ℕ) : ℕ :=
      (((Finset.univ : Finset (Fin k)).powerset).filter
        (fun S => independent k H S ∧ S.card = j)).card
    ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (T : SimpleGraph (Fin n)),
      G.Connected → T.IsTree → wellCovered n T →
      (∀ j : ℕ, coefficient m G j = coefficient n T j) →
      G.IsTree ∧ wellCovered m G
