import Target

abbrev V := Fin 10

def edgesG : List (V × V) :=
  [(0,1),(1,2),(0,3),(3,4),(4,5),(4,6),(6,7),(4,8),(8,9)]

def edgesT : List (V × V) :=
  [(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(3,8),(4,9)]

def graph (es : List (V × V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x,y) ∈ es ∨ (y,x) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (es : List (V × V)) : DecidableRel (graph es).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ((x,y) ∈ es ∨ (y,x) ∈ es)))

theorem pathG (v : V) : (graph edgesG).Reachable 0 v := by
  have path1 : (graph edgesG).Reachable 0 1 := ⟨.cons (by decide) .nil⟩
  have path3 : (graph edgesG).Reachable 0 3 := ⟨.cons (by decide) .nil⟩
  have path4 : (graph edgesG).Reachable 0 4 := path3.trans ⟨.cons (by decide) .nil⟩
  have path6 : (graph edgesG).Reachable 0 6 := path4.trans ⟨.cons (by decide) .nil⟩
  have path8 : (graph edgesG).Reachable 0 8 := path4.trans ⟨.cons (by decide) .nil⟩
  fin_cases v
  · exact .refl _
  · exact path1
  · exact path1.trans ⟨.cons (by decide) .nil⟩
  · exact path3
  · exact path4
  · exact path4.trans ⟨.cons (by decide) .nil⟩
  · exact path6
  · exact path6.trans ⟨.cons (by decide) .nil⟩
  · exact path8
  · exact path8.trans ⟨.cons (by decide) .nil⟩

theorem pathT (v : V) : (graph edgesT).Reachable 0 v := by
  have p1 : (graph edgesT).Reachable 0 1 := ⟨.cons (by decide) .nil⟩
  have p2 : (graph edgesT).Reachable 0 2 := p1.trans ⟨.cons (by decide) .nil⟩
  have p3 : (graph edgesT).Reachable 0 3 := p2.trans ⟨.cons (by decide) .nil⟩
  have p4 : (graph edgesT).Reachable 0 4 := p3.trans ⟨.cons (by decide) .nil⟩
  fin_cases v
  · exact .refl _
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact ⟨.cons (by decide) .nil⟩
  · exact p1.trans ⟨.cons (by decide) .nil⟩
  · exact p2.trans ⟨.cons (by decide) .nil⟩
  · exact p3.trans ⟨.cons (by decide) .nil⟩
  · exact p4.trans ⟨.cons (by decide) .nil⟩

theorem treeT : (graph edgesT).IsTree := by
  have hc := (graph edgesT).sum_degrees_eq_twice_card_edges
  have hd : (∑ v, (graph edgesT).degree v) = 18 := by decide
  rw [hd] at hc
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable (graph edgesT)).mpr ⟨0, pathT⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin]
  omega

def Indep (es : List (V × V)) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ (graph es).Adj x y

def Dom (es : List (V × V)) (S : Finset V) : Prop :=
  ∀ v : V, v ∉ S → ∃ w ∈ S, (graph es).Adj v w

theorem levit_maximal_iff (es : List (V × V)) (S : Finset V) :
    (Indep es S ∧ ∀ U : Finset V, S ⊆ U → Indep es U → U = S) ↔
      Indep es S ∧ Dom es S := by
  constructor
  · rintro ⟨hI, hM⟩
    refine ⟨hI, ?_⟩
    intro v hv
    by_contra h
    have hi : Indep es (insert v S) := by
      intro a hia b hib hab
      rcases Finset.mem_insert.mp hia with rfl | ha
      · rcases Finset.mem_insert.mp hib with rfl | hb
        · exact (graph es).loopless.irrefl _ hab
        · exact h ⟨b, hb, hab⟩
      · rcases Finset.mem_insert.mp hib with rfl | hb
        · exact h ⟨a, ha, hab.symm⟩
        · exact hI a ha b hb hab
    exact hv (hM _ (Finset.subset_insert _ _) hi ▸ Finset.mem_insert_self _ _)
  · rintro ⟨hI, hD⟩
    refine ⟨hI, fun U hSU hU => Finset.Subset.antisymm ?_ hSU⟩
    intro v hv
    by_contra hn
    obtain ⟨w, hw, hwv⟩ := hD v hn
    exact hU v hv w (hSU hw) hwv

theorem edge_iff (es : List (V × V)) (S : Finset V) :
    (∀ e ∈ es, e.1 ≠ e.2 → ¬ (e.1 ∈ S ∧ e.2 ∈ S)) ↔ Indep es S := by
  constructor
  · intro h x hx y hy hadj
    rcases hadj.2 with hxy | hyx
    · exact h (x,y) hxy hadj.1 ⟨hx,hy⟩
    · exact h (y,x) hyx hadj.1.symm ⟨hy,hx⟩
  · intro h e he hne hmem
    exact h e.1 hmem.1 e.2 hmem.2 ⟨hne, Or.inl he⟩

instance (es : List (V × V)) (S : Finset V) : Decidable (Indep es S) :=
  decidable_of_iff (∀ e ∈ es, e.1 ≠ e.2 → ¬ (e.1 ∈ S ∧ e.2 ∈ S)) (edge_iff es S)

instance (es : List (V × V)) (S : Finset V) : Decidable (Dom es S) := by
  unfold Dom
  infer_instance

def Coeff (es : List (V × V)) (j : ℕ) : ℕ :=
  ((Finset.univ : Finset V).powerset.filter fun S => Indep es S ∧ S.card = j).card

theorem coeffCase0 : Coeff edgesG 0 = Coeff edgesT 0 := by
  decide +kernel

theorem coeffCase1 : Coeff edgesG 1 = Coeff edgesT 1 := by
  decide +kernel

theorem coeffCase2 : Coeff edgesG 2 = Coeff edgesT 2 := by
  decide +kernel

theorem coeffCase3 : Coeff edgesG 3 = Coeff edgesT 3 := by
  decide +kernel

theorem coeffCase4 : Coeff edgesG 4 = Coeff edgesT 4 := by
  decide +kernel

theorem coeffCase5 : Coeff edgesG 5 = Coeff edgesT 5 := by
  decide +kernel

theorem coeffCase6 : Coeff edgesG 6 = Coeff edgesT 6 := by
  decide +kernel

theorem coeffCase7 : Coeff edgesG 7 = Coeff edgesT 7 := by
  decide +kernel

theorem coeffCase8 : Coeff edgesG 8 = Coeff edgesT 8 := by
  decide +kernel

theorem coeffCase9 : Coeff edgesG 9 = Coeff edgesT 9 := by
  decide +kernel

theorem coeffCase10 : Coeff edgesG 10 = Coeff edgesT 10 := by
  decide +kernel

theorem coeffEq (j : ℕ) : Coeff edgesG j = Coeff edgesT j := by
  by_cases h : j ≤ 10
  · interval_cases j
    · exact coeffCase0
    · exact coeffCase1
    · exact coeffCase2
    · exact coeffCase3
    · exact coeffCase4
    · exact coeffCase5
    · exact coeffCase6
    · exact coeffCase7
    · exact coeffCase8
    · exact coeffCase9
    · exact coeffCase10
  · have zeroCount (es : List (V × V)) : Coeff es j = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro S hS hTest
      have hc : S.card ≤ 10 := by simpa using (Finset.card_le_univ S)
      exact h (hTest.2 ▸ hc)
    rw [zeroCount, zeroCount]

theorem allMaxT : ∀ S : Finset V, Indep edgesT S → Dom edgesT S → S.card = 5 := by
  decide +kernel

theorem notWellCoveredG :
    ∃ S U : Finset V, (Indep edgesG S ∧ Dom edgesG S) ∧
      (Indep edgesG U ∧ Dom edgesG U) ∧ S.card ≠ U.card := by
  refine ⟨{1,4,7,9}, {0,2,4,7,9}, ?_⟩
  decide +kernel
