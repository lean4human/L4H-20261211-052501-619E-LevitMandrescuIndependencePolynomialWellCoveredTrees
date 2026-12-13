import Counterexample

private noncomputable def targetCoeff (k : ℕ) (H : SimpleGraph (Fin k)) (j : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin k)).powerset.filter fun S =>
    (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) ∧ S.card = j).card

private theorem count_eq (es : List (V × V)) (j : ℕ) :
    targetCoeff 10 (graph es) j = Coeff es j := by
  unfold targetCoeff Coeff
  apply congrArg (fun sets : Finset (Finset V) => sets.card)
  ext S
  simp only [Finset.mem_filter] <;> rfl

attribute [local irreducible] Coeff

private theorem polynomial_eq (j : ℕ) :
    targetCoeff 10 (graph edgesG) j = targetCoeff 10 (graph edgesT) j := by
  calc
    targetCoeff 10 (graph edgesG) j = Coeff edgesG j := count_eq edgesG j
    _ = Coeff edgesT j := coeffEq j
    _ = targetCoeff 10 (graph edgesT) j := Eq.symm (count_eq edgesT j)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hG := (SimpleGraph.connected_iff_exists_forall_reachable (graph edgesG)).mpr ⟨0, pathG⟩
  unfold wishpool_target_prop at h
  change ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (T : SimpleGraph (Fin n)),
    G.Connected → T.IsTree → _ →
      (∀ j : ℕ, targetCoeff m G j = targetCoeff n T j) → _ at h
  have h := h 10 10 (graph edgesG) (graph edgesT) hG treeT
  have hT : ∀ S U : Finset V,
      (Indep edgesT S ∧ ∀ W : Finset V, S ⊆ W → Indep edgesT W → W = S) →
      (Indep edgesT U ∧ ∀ W : Finset V, U ⊆ W → Indep edgesT W → W = U) →
      S.card = U.card := by
    intro S U hS hU
    obtain ⟨hSi, hSd⟩ := (levit_maximal_iff _ _).mp hS
    obtain ⟨hUi, hUd⟩ := (levit_maximal_iff _ _).mp hU
    rw [allMaxT S hSi hSd, allMaxT U hUi hUd]
  have hGwc := (h hT polynomial_eq).2
  obtain ⟨S, U, hS, hU, hne⟩ := notWellCoveredG
  exact hne (hGwc S U ((levit_maximal_iff _ _).mpr hS) ((levit_maximal_iff _ _).mpr hU))
