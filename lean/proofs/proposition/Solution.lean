import Target


private lemma s3ba3_weight_mul_label_sum {n : ℕ} (arc : Fin n → Fin n → Prop) :
    ∑ v : Fin n, DDMOGConnectedMinimum.weight arc v * DDMOGConnectedMinimum.label v = 0 := by
  classical
  simp only [DDMOGConnectedMinimum.weight, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  split_ifs <;> ring

private lemma s3ba3_sum_label_pos {n : ℕ} (hn : 0 < n) :
    (0 : ℤ) < ∑ v : Fin n, DDMOGConnectedMinimum.label v := by
  refine Finset.sum_pos (fun v _ => ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  unfold DDMOGConnectedMinimum.label
  omega

private lemma s3ba3_magic_eq_zero {n : ℕ} (hn : 0 < n) (arc : Fin n → Fin n → Prop)
    (magic : ℤ) (hw : ∀ v, DDMOGConnectedMinimum.weight arc v = magic) :
    magic = 0 := by
  have h0 := s3ba3_weight_mul_label_sum arc
  simp only [hw, ← Finset.mul_sum] at h0
  rcases mul_eq_zero.mp h0 with hm | hs
  · exact hm
  · linarith [s3ba3_sum_label_pos hn]


private def s3ba3_allPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun pair => pair.1 < pair.2

private def s3ba3_dirTerm {n : ℕ} (e : Fin n × Fin n) (c : Fin 3) : ℕ × (Fin n → ℤ) :=
  match c.val with
  | 0 => (0, 0)
  | 1 => (1, DDMOGConnectedMinimum.weightStep e.1 e.2)
  | _ => (1, -DDMOGConnectedMinimum.weightStep e.1 e.2)

private lemma s3ba3_pairFactor_eq_sum {n : ℕ} (e : Fin n × Fin n) :
    DDMOGConnectedMinimum.pairFactor e.1 e.2 =
      ∑ c : Fin 3, AddMonoidAlgebra.single (s3ba3_dirTerm e c) (1 : ℤ) := by
  rw [Fin.sum_univ_three]
  unfold DDMOGConnectedMinimum.pairFactor s3ba3_dirTerm
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have h1 : (1 : DDMOGConnectedMinimum.LaurentPolynomial n) =
      AddMonoidAlgebra.single ((0 : ℕ), (0 : Fin n → ℤ)) (1 : ℤ) := rfl
  rw [h1]

private def s3ba3_orientsOn {n : ℕ} (S : Finset (Fin n × Fin n)) :
    Finset (Fin n × Fin n → Fin 3) :=
  Finset.univ.filter fun g => ∀ e, e ∉ S → g e = 0

private lemma s3ba3_prod_pairFactor {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∏ e ∈ S, DDMOGConnectedMinimum.pairFactor e.1 e.2 =
      ∑ g ∈ s3ba3_orientsOn S,
        AddMonoidAlgebra.single (∑ e ∈ S, s3ba3_dirTerm e (g e)) (1 : ℤ) := by
  induction S using Finset.induction_on with
  | empty =>
    have hset : s3ba3_orientsOn (∅ : Finset (Fin n × Fin n)) = {fun _ => 0} := by
      ext g
      simp only [s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton]
      exact ⟨fun h => funext h, fun h e => congr_fun h e⟩
    rw [Finset.prod_empty, hset, Finset.sum_singleton, Finset.sum_empty]
    rfl
  | @insert a0 s ha ih =>
    rw [Finset.prod_insert ha, ih, s3ba3_pairFactor_eq_sum]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, mul_one]
    rw [← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun cg : Fin 3 × (Fin n × Fin n → Fin 3) => Function.update cg.2 a0 cg.1)
      (fun g => (g a0, Function.update g a0 0)) ?_ ?_ ?_ ?_ ?_
    · intro cg hcg
      rw [Finset.mem_product] at hcg
      rcases hcg with ⟨_, hg⟩
      simp only [s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro e he
      have hea : e ≠ a0 := fun h => he (h ▸ Finset.mem_insert_self a0 s)
      have hes : e ∉ s := fun h => he (Finset.mem_insert_of_mem h)
      rw [Function.update_of_ne hea]
      exact hg e hes
    · intro g hg
      simp only [s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and]
      intro e he
      by_cases hea : e = a0
      · subst hea; simp
      · rw [Function.update_of_ne hea]
        exact hg e (by simp [hea, he])
    · intro cg hcg
      rw [Finset.mem_product] at hcg
      rcases hcg with ⟨_, hg⟩
      simp only [s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      apply Prod.ext
      · simp
      · funext e
        by_cases hea : e = a0
        · rw [hea]; simp [hg a0 ha]
        · simp [Function.update_of_ne hea]
    · intro g _
      funext e
      by_cases hea : e = a0
      · subst hea; simp
      · simp [Function.update_of_ne hea]
    · intro cg _
      rw [Finset.sum_insert ha, Function.update_self]
      congr 2
      refine Finset.sum_congr rfl fun e he => ?_
      have hea : e ≠ a0 := fun h => ha (h ▸ he)
      rw [Function.update_of_ne hea]

private def s3ba3_partPairs {n : ℕ} (p : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset (Fin n × Fin n) :=
  p.parts.biUnion fun block => (block ×ˢ block).filter fun pair => pair.1 < pair.2

private lemma s3ba3_partitionPolynomial_eq {n : ℕ}
    (p : Finpartition (Finset.univ : Finset (Fin n))) :
    DDMOGConnectedMinimum.partitionPolynomial p =
      ∏ pair ∈ s3ba3_partPairs p, DDMOGConnectedMinimum.pairFactor pair.1 pair.2 := by
  unfold DDMOGConnectedMinimum.partitionPolynomial s3ba3_partPairs
  rw [Finset.prod_biUnion]
  intro b1 hb1 b2 hb2 hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro pair hp1 hp2
  simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
  exact Finset.disjoint_left.mp (p.disjoint hb1 hb2 hne) hp1.1.1 hp2.1.1

private abbrev s3ba3_respects {n : ℕ} (p : Finpartition (Finset.univ : Finset (Fin n)))
    (g : Fin n × Fin n → Fin 3) : Prop :=
  ∀ e : Fin n × Fin n, g e ≠ 0 → ∃ b ∈ p.parts, e.1 ∈ b ∧ e.2 ∈ b

private def s3ba3_validOrients (n m : ℕ) : Finset (Fin n × Fin n → Fin 3) :=
  (s3ba3_orientsOn (s3ba3_allPairs n)).filter fun g =>
    ∑ e ∈ s3ba3_allPairs n, s3ba3_dirTerm e (g e) = (m, 0)

private lemma s3ba3_partitionPolynomial_coeff {n m : ℕ}
    (p : Finpartition (Finset.univ : Finset (Fin n))) :
    (DDMOGConnectedMinimum.partitionPolynomial p).coeff (m, 0) =
      (((s3ba3_validOrients n m).filter (fun g => s3ba3_respects p g)).card : ℤ) := by
  rw [s3ba3_partitionPolynomial_eq, s3ba3_prod_pairFactor]
  have hcoeff_sum : ∀ (S : Finset (Fin n × Fin n → Fin 3)) (f : (Fin n × Fin n → Fin 3) → DDMOGConnectedMinimum.LaurentPolynomial n),
      (∑ g ∈ S, f g).coeff (m, 0) = ∑ g ∈ S, (f g).coeff (m, 0) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a0 t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  rw [hcoeff_sum]
  have hsub : s3ba3_partPairs p ⊆ s3ba3_allPairs n := by
    intro e he
    simp only [s3ba3_partPairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product] at he
    rcases he with ⟨_, _, _, hlt⟩
    simp [s3ba3_allPairs, hlt]
  have hsum_eq : ∀ g ∈ s3ba3_orientsOn (s3ba3_partPairs p),
      ∑ e ∈ s3ba3_partPairs p, s3ba3_dirTerm e (g e) =
        ∑ e ∈ s3ba3_allPairs n, s3ba3_dirTerm e (g e) := by
    intro g hg
    simp only [s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine Finset.sum_subset hsub fun e _ he => ?_
    rw [hg e he]
    rfl
  trans (∑ g ∈ s3ba3_orientsOn (s3ba3_partPairs p),
      (if ∑ e ∈ s3ba3_allPairs n, s3ba3_dirTerm e (g e) = (m, (0 : Fin n → ℤ)) then (1 : ℤ) else 0) : ℤ)
  · refine Finset.sum_congr rfl fun g hg => ?_
    simp only [AddMonoidAlgebra.coeff_single, hsum_eq g hg, Finsupp.single_apply]
  · rw [Finset.sum_boole]
    congr 1
    congr 1
    ext g
    simp only [s3ba3_validOrients, s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg, hsum⟩
      refine ⟨⟨fun e he => hg e (fun h => he (hsub h)), hsum⟩, ?_⟩
      intro e hne
      have he : e ∈ s3ba3_partPairs p := by
        by_contra hnot
        exact hne (hg e hnot)
      simp only [s3ba3_partPairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product] at he
      rcases he with ⟨b, hb, ⟨h1, h2⟩, _⟩
      exact ⟨b, hb, h1, h2⟩
    · rintro ⟨⟨hg, hsum⟩, hresp⟩
      refine ⟨?_, hsum⟩
      intro e he
      by_contra hne
      have hlt : e.1 < e.2 := by
        by_contra hnot
        exact hne (hg e (by simp [s3ba3_allPairs, hnot]))
      rcases hresp e hne with ⟨b, hb, h1, h2⟩
      exact he (Finset.mem_biUnion.mpr ⟨b, hb, by simp [h1, h2, hlt]⟩)


private def s3ba3_restrictPart {α : Type*} [DecidableEq α] {S : Finset α}
    (x : α) (hx : x ∈ S) (p : Finpartition S) : Finpartition (S.erase x) where
  parts := (p.parts.image fun b => b.erase x).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image] at ha hb
    rcases ha.2 with ⟨a0, ha0, rfl⟩
    rcases hb.2 with ⟨b0, hb0, rfl⟩
    have hne0 : a0 ≠ b0 := fun h => hab (by rw [h])
    exact (p.disjoint ha0 hb0 hne0).mono (Finset.erase_subset x a0) (Finset.erase_subset x b0)
  sup_parts := by
    ext y
    simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨b, ⟨_, b0, hb0, rfl⟩, hy⟩
      simp only [Finset.mem_erase] at hy
      exact ⟨hy.1, p.le hb0 hy.2⟩
    · rintro ⟨hyx, hyS⟩
      rcases p.exists_mem hyS with ⟨b0, hb0, hyb0⟩
      refine ⟨b0.erase x, ⟨?_, b0, hb0, rfl⟩, Finset.mem_erase.mpr ⟨hyx, hyb0⟩⟩
      exact Finset.Nonempty.ne_empty ⟨y, Finset.mem_erase.mpr ⟨hyx, hyb0⟩⟩
  bot_notMem := Finset.notMem_erase ∅ _

private lemma s3ba3_restrictPart_singleton {α : Type*} [DecidableEq α] {S : Finset α}
    (x : α) (hx : x ∈ S) (p : Finpartition S) (hsing : {x} ∈ p.parts) :
    (s3ba3_restrictPart x hx p).parts = p.parts.erase {x} := by
  ext b
  simp only [s3ba3_restrictPart, Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hbne, b0, hb0, rfl⟩
    have hne0 : b0 ≠ {x} := fun h => hbne (by simp [h])
    have hxnot : x ∉ b0 := fun hxin =>
      Finset.disjoint_left.mp (p.disjoint hsing hb0 hne0.symm) (Finset.mem_singleton_self x) hxin
    rw [Finset.erase_eq_of_notMem hxnot]
    exact ⟨hne0, hb0⟩
  · rintro ⟨hne, hb⟩
    have hxnot : x ∉ b := fun hxin =>
      Finset.disjoint_left.mp (p.disjoint hsing hb hne.symm) (Finset.mem_singleton_self x) hxin
    exact ⟨p.ne_bot hb, b, hb, Finset.erase_eq_of_notMem hxnot⟩

private lemma s3ba3_restrictPart_nonSingleton {α : Type*} [DecidableEq α] {S : Finset α}
    (x : α) (hx : x ∈ S) (p : Finpartition S) (b0 : Finset α) (hb0 : b0 ∈ p.parts)
    (hxb0 : x ∈ b0) (hne : b0 ≠ {x}) :
    (s3ba3_restrictPart x hx p).parts = insert (b0.erase x) (p.parts.erase b0) := by
  have hb0ne : b0.erase x ≠ ∅ := by
    intro hem
    apply hne
    ext y
    simp only [Finset.mem_singleton]
    constructor
    · intro hy
      by_contra hyx
      have : y ∈ b0.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
      rw [hem] at this
      exact Finset.notMem_empty y this
    · rintro rfl; exact hxb0
  ext b
  simp only [s3ba3_restrictPart, Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨_, c, hc, rfl⟩
    by_cases hcb : c = b0
    · left; rw [hcb]
    · right
      have hxc : x ∉ c := fun hxin =>
        Finset.disjoint_left.mp (p.disjoint hb0 hc (Ne.symm hcb)) hxb0 hxin
      rw [Finset.erase_eq_of_notMem hxc]
      exact ⟨hcb, hc⟩
  · rintro (rfl | ⟨hcb, hc⟩)
    · exact ⟨hb0ne, b0, hb0, rfl⟩
    · have hxc : x ∉ b := fun hxin =>
        Finset.disjoint_left.mp (p.disjoint hb0 hc (Ne.symm hcb)) hxb0 hxin
      exact ⟨p.ne_bot hc, b, hc, Finset.erase_eq_of_notMem hxc⟩

private def s3ba3_addSingleton {α : Type*} [DecidableEq α] {S : Finset α}
    (x : α) (hx : x ∈ S) (q : Finpartition (S.erase x)) : Finpartition S where
  parts := insert {x} q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · change Disjoint {x} b
      rw [Finset.disjoint_singleton_left]
      intro hxin
      exact (Finset.mem_erase.mp (q.le hb hxin)).1 rfl
    · change Disjoint a {x}
      rw [Finset.disjoint_singleton_right]
      intro hxin
      exact (Finset.mem_erase.mp (q.le ha hxin)).1 rfl
    · exact q.disjoint ha hb hab
  sup_parts := by
    ext y
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert]
    constructor
    · rintro ⟨b, rfl | hb, hy⟩
      · rw [Finset.mem_singleton] at hy; exact hy ▸ hx
      · exact (Finset.mem_erase.mp (q.le hb hy)).2
    · intro hyS
      by_cases hyx : y = x
      · subst hyx; exact ⟨{y}, Or.inl rfl, Finset.mem_singleton_self y⟩
      · rcases q.exists_mem (Finset.mem_erase.mpr ⟨hyx, hyS⟩) with ⟨b, hb, hyb⟩
        exact ⟨b, Or.inr hb, hyb⟩
  bot_notMem := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨(Finset.singleton_ne_empty x).symm, q.bot_notMem⟩

private def s3ba3_insertInto {α : Type*} [DecidableEq α] {S : Finset α}
    (x : α) (hx : x ∈ S) (q : Finpartition (S.erase x))
    (c : Finset α) (hc : c ∈ q.parts) : Finpartition S where
  parts := insert (insert x c) (q.parts.erase c)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at ha hb
    rcases ha with rfl | ⟨hac, ha⟩ <;> rcases hb with rfl | ⟨hbc, hb⟩
    · exact absurd rfl hab
    · change Disjoint (insert x c) b
      rw [Finset.disjoint_insert_left]
      exact ⟨fun hxin => (Finset.mem_erase.mp (q.le hb hxin)).1 rfl, q.disjoint hc hb (Ne.symm hbc)⟩
    · change Disjoint a (insert x c)
      rw [Finset.disjoint_insert_right]
      exact ⟨fun hxin => (Finset.mem_erase.mp (q.le ha hxin)).1 rfl, q.disjoint ha hc hac⟩
    · exact q.disjoint ha hb hab
  sup_parts := by
    ext y
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨b, rfl | ⟨_, hb⟩, hy⟩
      · simp only [Finset.mem_insert] at hy
        rcases hy with rfl | hyc
        · exact hx
        · exact (Finset.mem_erase.mp (q.le hc hyc)).2
      · exact (Finset.mem_erase.mp (q.le hb hy)).2
    · intro hyS
      by_cases hyx : y = x
      · subst hyx
        exact ⟨insert y c, Or.inl rfl, Finset.mem_insert_self y c⟩
      · rcases q.exists_mem (Finset.mem_erase.mpr ⟨hyx, hyS⟩) with ⟨b, hb, hyb⟩
        by_cases hbc : b = c
        · subst hbc
          exact ⟨insert x b, Or.inl rfl, Finset.mem_insert_of_mem hyb⟩
        · exact ⟨b, Or.inr ⟨hbc, hb⟩, hyb⟩
  bot_notMem := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨(Finset.insert_ne_empty x c).symm, fun h => q.bot_notMem h.2⟩

private lemma s3ba3_mobius_weight_cancel (r : ℕ) (hr : 1 ≤ r) :
    (-1 : ℤ) ^ r * (r.factorial : ℤ) +
      (r : ℤ) * ((-1 : ℤ) ^ (r - 1) * ((r - 1).factorial : ℤ)) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

private lemma s3ba3_mobius_sum {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    ∑ p : Finpartition S, (-1 : ℤ) ^ (p.parts.card - 1) * ((p.parts.card - 1).factorial : ℤ) =
      if S.card = 1 then 1 else 0 := by
  classical
  by_cases h1 : S.card = 1
  · simp only [h1, ite_true]
    rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
    have huniq : ∀ p : Finpartition ({x} : Finset α),
        p = Finpartition.indiscrete (Finset.singleton_ne_empty x) := by
      intro p
      ext b
      simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
      constructor
      · intro hb
        have hsub : b ⊆ {x} := p.le hb
        rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
        · exact absurd hb p.bot_notMem
        · rfl
      · rintro rfl
        rcases p.exists_mem (Finset.mem_singleton_self x) with ⟨c, hc, hxc⟩
        have hcsub : c ⊆ {x} := p.le hc
        rcases Finset.subset_singleton_iff.mp hcsub with rfl | rfl
        · exact absurd hxc (Finset.notMem_empty x)
        · exact hc
    rw [Finset.sum_eq_single (Finpartition.indiscrete (Finset.singleton_ne_empty x))]
    · simp [Finpartition.indiscrete_parts]
    · intro p _ hne; exact absurd (huniq p) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [h1, ite_false]
    rcases hS with ⟨x, hx⟩
    have hTne : (S.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := s3ba3_restrictPart x hx)
      (t := (Finset.univ : Finset (Finpartition (S.erase x)))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun q _ => ?_
    let fib := Finset.univ.filter fun p : Finpartition S => s3ba3_restrictPart x hx p = q
    have hsing_mem : s3ba3_addSingleton x hx q ∈ fib := by
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
      ext b
      rw [s3ba3_restrictPart_singleton x hx _ (Finset.mem_insert_self _ _)]
      simp only [s3ba3_addSingleton, Finset.erase_insert_eq_erase]
      have hnot : ({x} : Finset α) ∉ q.parts := fun h =>
        (Finset.mem_erase.mp (q.le h (Finset.mem_singleton_self x))).1 rfl
      rw [Finset.erase_eq_of_notMem hnot]
    have hsing_card : (s3ba3_addSingleton x hx q).parts.card = q.parts.card + 1 := by
      have hnot : ({x} : Finset α) ∉ q.parts := fun h =>
        (Finset.mem_erase.mp (q.le h (Finset.mem_singleton_self x))).1 rfl
      simp [s3ba3_addSingleton, Finset.card_insert_of_notMem hnot]
    have hsplit : fib = insert (s3ba3_addSingleton x hx q)
        (q.parts.attach.image fun c => s3ba3_insertInto x hx q c.1 c.2) := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hp
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p.exists_mem hx with ⟨b0, hb0, hxb0⟩
        by_cases hsing : b0 = {x}
        · left
          subst hsing
          ext b
          have hres := congr_arg Finpartition.parts hp
          rw [s3ba3_restrictPart_singleton x hx p hb0] at hres
          simp only [s3ba3_addSingleton, ← hres, Finset.mem_insert, Finset.mem_erase]
          by_cases hbx : b = {x}
          · subst hbx; simp [hb0]
          · simp [hbx]
        · right
          have hres := congr_arg Finpartition.parts hp
          rw [s3ba3_restrictPart_nonSingleton x hx p b0 hb0 hxb0 hsing] at hres
          have hc_mem : b0.erase x ∈ q.parts := by
            rw [← hres]; exact Finset.mem_insert_self _ _
          refine ⟨b0.erase x, hc_mem, ?_⟩
          ext b
          have hnot : b0.erase x ∉ p.parts.erase b0 := by
            intro hmem
            have hmem' := (Finset.mem_erase.mp hmem).2
            have hdisj := p.disjoint hb0 hmem' (Ne.symm (Finset.mem_erase.mp hmem).1)
            have hne' : (b0.erase x).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hem
              apply hsing
              ext y
              simp only [Finset.mem_singleton]
              constructor
              · intro hy
                by_contra hyx
                have : y ∈ b0.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
                rw [hem] at this; exact Finset.notMem_empty y this
              · rintro rfl; exact hxb0
            rcases hne' with ⟨y, hy⟩
            exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hy).2 hy
          change b ∈ insert (insert x (b0.erase x)) (q.parts.erase (b0.erase x)) ↔ b ∈ p.parts
          rw [← hres, Finset.insert_erase hxb0, Finset.erase_insert hnot, Finset.insert_erase hb0]
      · rintro (rfl | ⟨c, hc, rfl⟩)
        · exact hsing_mem
        · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
          have hxc : x ∉ c := fun hxin => (Finset.mem_erase.mp (q.le hc hxin)).1 rfl
          have hne : insert x c ≠ {x} := by
            intro heq
            rcases Finset.nonempty_iff_ne_empty.mpr (q.ne_bot hc) with ⟨y, hy⟩
            have hy1 : y ∈ ({x} : Finset α) := heq ▸ Finset.mem_insert_of_mem hy
            rw [Finset.mem_singleton] at hy1
            exact hxc (hy1 ▸ hy)
          ext b
          rw [s3ba3_restrictPart_nonSingleton x hx _ (insert x c) (Finset.mem_insert_self _ _)
            (Finset.mem_insert_self _ _) hne]
          simp only [s3ba3_insertInto, Finset.erase_insert hxc]
          have hnot : insert x c ∉ q.parts.erase c := fun h =>
            (Finset.mem_erase.mp (q.le (Finset.mem_erase.mp h).2 (Finset.mem_insert_self _ _))).1 rfl
          rw [Finset.erase_insert hnot, Finset.insert_erase hc]
    have hnot_in_img : s3ba3_addSingleton x hx q ∉
        q.parts.attach.image (fun c => s3ba3_insertInto x hx q c.1 c.2) := by
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
      intro c hc heq
      have hparts := congr_arg Finpartition.parts heq
      have hmem : {x} ∈ (s3ba3_insertInto x hx q c hc).parts := by
        rw [hparts]; exact Finset.mem_insert_self _ _
      simp only [s3ba3_insertInto, Finset.mem_insert, Finset.mem_erase] at hmem
      rcases hmem with h1 | ⟨_, h2⟩
      · rcases Finset.nonempty_iff_ne_empty.mpr (q.ne_bot hc) with ⟨y, hy⟩
        have hy1 : y ∈ ({x} : Finset α) := h1 ▸ Finset.mem_insert_of_mem hy
        rw [Finset.mem_singleton] at hy1
        exact (Finset.mem_erase.mp (q.le hc (hy1 ▸ hy))).1 rfl
      · exact (Finset.mem_erase.mp (q.le h2 (Finset.mem_singleton_self x))).1 rfl
    change ∑ p ∈ fib, _ = 0
    rw [hsplit, Finset.sum_insert hnot_in_img, hsing_card, Nat.add_sub_cancel]
    have hinj : Set.InjOn (fun c : {c // c ∈ q.parts} => s3ba3_insertInto x hx q c.1 c.2)
        (q.parts.attach : Set {c // c ∈ q.parts}) := by
      intro c1 _ c2 _ heq
      have hparts := congr_arg Finpartition.parts heq
      have hmem : insert x c1.1 ∈ (s3ba3_insertInto x hx q c2.1 c2.2).parts := by
        rw [← hparts]; exact Finset.mem_insert_self _ _
      simp only [s3ba3_insertInto, Finset.mem_insert, Finset.mem_erase] at hmem
      rcases hmem with h1 | ⟨_, h2⟩
      · apply Subtype.ext
        have h1' := congr_arg (fun s => s.erase x) h1
        have hx1 : x ∉ c1.1 := fun h => (Finset.mem_erase.mp (q.le c1.2 h)).1 rfl
        have hx2 : x ∉ c2.1 := fun h => (Finset.mem_erase.mp (q.le c2.2 h)).1 rfl
        simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1'
      · exact absurd (Finset.mem_insert_self x c1.1)
          (fun h => (Finset.mem_erase.mp (q.le h2 h)).1 rfl)
    rw [Finset.sum_image hinj]
    have hcard_ins : ∀ c : {c // c ∈ q.parts},
        (s3ba3_insertInto x hx q c.1 c.2).parts.card = q.parts.card := by
      intro c
      have hnot : insert x c.1 ∉ q.parts.erase c.1 := fun h =>
        (Finset.mem_erase.mp (q.le (Finset.mem_erase.mp h).2 (Finset.mem_insert_self _ _))).1 rfl
      simp only [s3ba3_insertInto, Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem c.2]
      have hpos : 1 ≤ q.parts.card := Finset.card_pos.mpr ⟨c.1, c.2⟩
      omega
    have hsum_ins : ∑ c ∈ q.parts.attach,
        (-1 : ℤ) ^ ((s3ba3_insertInto x hx q c.1 c.2).parts.card - 1) *
          (((s3ba3_insertInto x hx q c.1 c.2).parts.card - 1).factorial : ℤ) =
        (q.parts.card : ℤ) * ((-1 : ℤ) ^ (q.parts.card - 1) * ((q.parts.card - 1).factorial : ℤ)) := by
      trans ∑ _c ∈ q.parts.attach,
          (-1 : ℤ) ^ (q.parts.card - 1) * ((q.parts.card - 1).factorial : ℤ)
      · refine Finset.sum_congr rfl fun c _ => by rw [hcard_ins c]
      · simp
    rw [hsum_ins]
    have hqpos : 1 ≤ q.parts.card := by
      rcases hTne with ⟨y, hy⟩
      rcases q.exists_mem hy with ⟨b, hb, _⟩
      exact Finset.card_pos.mpr ⟨b, hb⟩
    exact s3ba3_mobius_weight_cancel q.parts.card hqpos


private def s3ba3_arcOf {n : ℕ} (g : Fin n × Fin n → Fin 3) (u v : Fin n) : Prop :=
  (u < v ∧ g (u, v) = 1) ∨ (v < u ∧ g (v, u) = 2)

private noncomputable def s3ba3_compOf {n : ℕ} (g : Fin n × Fin n → Fin 3) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => (SimpleGraph.fromRel (s3ba3_arcOf g)).Reachable v u

private noncomputable def s3ba3_compSet {n : ℕ} (g : Fin n × Fin n → Fin 3) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.image (s3ba3_compOf g)

private lemma s3ba3_mem_compOf {n : ℕ} (g : Fin n × Fin n → Fin 3) (u v : Fin n) :
    u ∈ s3ba3_compOf g v ↔ (SimpleGraph.fromRel (s3ba3_arcOf g)).Reachable v u := by
  classical
  simp [s3ba3_compOf]

private lemma s3ba3_compOf_eq_of_mem {n : ℕ} (g : Fin n × Fin n → Fin 3) {u v : Fin n}
    (h : u ∈ s3ba3_compOf g v) : s3ba3_compOf g u = s3ba3_compOf g v := by
  rw [s3ba3_mem_compOf] at h
  ext w
  rw [s3ba3_mem_compOf, s3ba3_mem_compOf]
  exact ⟨fun hw => h.trans hw, fun hw => h.symm.trans hw⟩

private lemma s3ba3_compOf_self {n : ℕ} (g : Fin n × Fin n → Fin 3) (v : Fin n) :
    v ∈ s3ba3_compOf g v := by
  rw [s3ba3_mem_compOf]

private lemma s3ba3_adj_same_block {n : ℕ}
    (p : Finpartition (Finset.univ : Finset (Fin n)))
    (g : Fin n × Fin n → Fin 3) (hresp : s3ba3_respects p g)
    {b : Finset (Fin n)} (hb : b ∈ p.parts) {x y : Fin n}
    (hxb : x ∈ b) (hadj : (SimpleGraph.fromRel (s3ba3_arcOf g)).Adj x y) : y ∈ b := by
  have hpair : ∃ b' ∈ p.parts, x ∈ b' ∧ y ∈ b' := by
    rcases hadj.2 with hxy | hyx
    · rcases hxy with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hresp (x, y) (by rw [h1]; decide)
      · rcases hresp (y, x) (by rw [h2]; decide) with ⟨b', hb', hy', hx'⟩
        exact ⟨b', hb', hx', hy'⟩
    · rcases hyx with ⟨_, h1⟩ | ⟨_, h2⟩
      · rcases hresp (y, x) (by rw [h1]; decide) with ⟨b', hb', hy', hx'⟩
        exact ⟨b', hb', hx', hy'⟩
      · exact hresp (x, y) (by rw [h2]; decide)
  rcases hpair with ⟨b', hb', hxb', hyb'⟩
  have hbb' : b = b' := by
    by_contra hne
    exact Finset.disjoint_left.mp (p.disjoint hb hb' hne) hxb hxb'
  exact hbb' ▸ hyb'

private lemma s3ba3_walk_same_block {n : ℕ}
    (p : Finpartition (Finset.univ : Finset (Fin n)))
    (g : Fin n × Fin n → Fin 3) (hresp : s3ba3_respects p g)
    {b : Finset (Fin n)} (hb : b ∈ p.parts) {x y : Fin n}
    (w : (SimpleGraph.fromRel (s3ba3_arcOf g)).Walk x y) : x ∈ b → y ∈ b := by
  induction w with
  | nil => exact id
  | cons hadj _ ih =>
    intro hxb
    exact ih (s3ba3_adj_same_block p g hresp hb hxb hadj)

private lemma s3ba3_fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases this with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private lemma s3ba3_respects_iff_comp_subset {n : ℕ}
    (p : Finpartition (Finset.univ : Finset (Fin n)))
    (g : Fin n × Fin n → Fin 3) (hg : ∀ e, ¬ e.1 < e.2 → g e = 0) :
    s3ba3_respects p g ↔ ∀ c ∈ s3ba3_compSet g, ∃ b ∈ p.parts, c ⊆ b := by
  constructor
  · intro hresp c hc
    classical
    simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨v, rfl⟩
    rcases p.exists_mem (Finset.mem_univ v) with ⟨b, hb, hvb⟩
    refine ⟨b, hb, fun u hu => ?_⟩
    rw [s3ba3_mem_compOf] at hu
    rcases hu with ⟨w⟩
    exact s3ba3_walk_same_block p g hresp hb w hvb
  · intro hcomp e hne
    have hlt : e.1 < e.2 := by
      by_contra hnot; exact hne (hg e hnot)
    have hadj : (SimpleGraph.fromRel (s3ba3_arcOf g)).Adj e.1 e.2 := by
      refine ⟨ne_of_lt hlt, ?_⟩
      rcases s3ba3_fin3_cases (g e) with h0 | h1 | h2
      · exact absurd h0 hne
      · left; left; exact ⟨hlt, h1⟩
      · right; right; exact ⟨hlt, h2⟩
    have hc : s3ba3_compOf g e.1 ∈ s3ba3_compSet g := by
      classical
      exact Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩
    rcases hcomp _ hc with ⟨b, hb, hsub⟩
    refine ⟨b, hb, hsub (s3ba3_compOf_self g e.1), hsub ?_⟩
    rw [s3ba3_mem_compOf]
    exact hadj.reachable

private noncomputable def s3ba3_liftPart {n : ℕ} (g : Fin n × Fin n → Fin 3)
    (q : Finpartition (s3ba3_compSet g)) : Finpartition (Finset.univ : Finset (Fin n)) where
  parts := q.parts.image fun B => B.biUnion id
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with ⟨A, hA, rfl⟩
    rcases hb with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h => hab (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [Finset.mem_biUnion, id_eq] at hvA hvB
    rcases hvA with ⟨cA, hcA, hvcA⟩
    rcases hvB with ⟨cB, hcB, hvcB⟩
    have hcA' := q.le hA hcA
    have hcB' := q.le hB hcB
    classical
    simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and] at hcA' hcB'
    rcases hcA' with ⟨uA, rfl⟩
    rcases hcB' with ⟨uB, rfl⟩
    have heq : s3ba3_compOf g uA = s3ba3_compOf g uB := by
      rw [← s3ba3_compOf_eq_of_mem g hvcA, s3ba3_compOf_eq_of_mem g hvcB]
    exact Finset.disjoint_left.mp (q.disjoint hA hB hAB) hcA (heq ▸ hcB)
  sup_parts := by
    ext v
    simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
    have hcv : s3ba3_compOf g v ∈ s3ba3_compSet g := by
      classical
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    rcases q.exists_mem hcv with ⟨B, hB, hcB⟩
    exact ⟨B.biUnion id, ⟨B, hB, rfl⟩, Finset.mem_biUnion.mpr ⟨s3ba3_compOf g v, hcB, s3ba3_compOf_self g v⟩⟩
  bot_notMem := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro B hB hem
    rcases Finset.nonempty_iff_ne_empty.mpr (q.ne_bot hB) with ⟨c, hc⟩
    have hc' := q.le hB hc
    classical
    simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and] at hc'
    rcases hc' with ⟨v, rfl⟩
    have hvin : v ∈ B.biUnion id := Finset.mem_biUnion.mpr ⟨s3ba3_compOf g v, hc, s3ba3_compOf_self g v⟩
    rw [hem] at hvin
    exact Finset.notMem_empty v hvin

private noncomputable def s3ba3_quotPart {n : ℕ} (g : Fin n × Fin n → Fin 3)
    (p : Finpartition (Finset.univ : Finset (Fin n)))
    (hp : ∀ c ∈ s3ba3_compSet g, ∃ b ∈ p.parts, c ⊆ b) :
    Finpartition (s3ba3_compSet g) where
  parts := by
    classical
    exact p.parts.image fun b => (s3ba3_compSet g).filter fun c => c ⊆ b
  supIndep := by
    classical
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_image] at hA hB
    rcases hA with ⟨a, ha, rfl⟩
    rcases hB with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hAB (by rw [h])
    change Disjoint ((s3ba3_compSet g).filter fun c => c ⊆ a) ((s3ba3_compSet g).filter fun c => c ⊆ b)
    rw [Finset.disjoint_left]
    intro c hcA hcB
    simp only [Finset.mem_filter] at hcA hcB
    have hc' := hcA.1
    have hc'' : c ∈ Finset.univ.image (s3ba3_compOf g) := hc'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc''
    rcases hc'' with ⟨v, rfl⟩
    exact Finset.disjoint_left.mp (p.disjoint ha hb hab)
      (hcA.2 (s3ba3_compOf_self g v)) (hcB.2 (s3ba3_compOf_self g v))
  sup_parts := by
    classical
    ext c
    simp only [Finset.mem_sup, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hc⟩; exact (Finset.mem_filter.mp hc).1
    · intro hc
      rcases hp c hc with ⟨b, hb, hsub⟩
      exact ⟨(s3ba3_compSet g).filter fun c' => c' ⊆ b, ⟨b, hb, rfl⟩, Finset.mem_filter.mpr ⟨hc, hsub⟩⟩
  bot_notMem := by
    classical
    simp only [Finset.mem_image, not_exists, not_and]
    intro b hb hem
    rcases Finset.nonempty_iff_ne_empty.mpr (p.ne_bot hb) with ⟨v, hv⟩
    have hcv : s3ba3_compOf g v ∈ s3ba3_compSet g := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    rcases hp _ hcv with ⟨b', hb', hsub⟩
    have hbb' : b = b' := by
      by_contra hne
      exact Finset.disjoint_left.mp (p.disjoint hb hb' hne) hv (hsub (s3ba3_compOf_self g v))
    have hmem : s3ba3_compOf g v ∈ (s3ba3_compSet g).filter fun c => c ⊆ b := by
      rw [Finset.mem_filter]; exact ⟨hcv, hbb' ▸ hsub⟩
    rw [hem] at hmem
    exact Finset.notMem_empty _ hmem

private lemma s3ba3_connectedCoefficient_eq_card {n m : ℕ} (hn : 0 < n) :
    DDMOGConnectedMinimum.connectedCoefficient n m =
      (((s3ba3_validOrients n m).filter fun g => (s3ba3_compSet g).card = 1).card : ℤ) := by
  classical
  unfold DDMOGConnectedMinimum.connectedCoefficient
  have hcard_mul : ∀ (w : ℤ) (S : Finset (Fin n × Fin n → Fin 3)), w * (S.card : ℤ) = ∑ _g ∈ S, w := by
    intro w S; simp [mul_comm]
  simp_rw [s3ba3_partitionPolynomial_coeff, hcard_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_filter]
  trans ∑ g ∈ s3ba3_validOrients n m, (if (s3ba3_compSet g).card = 1 then (1 : ℤ) else 0)
  · refine Finset.sum_congr rfl fun g hg => ?_
    have hg0 : ∀ e, ¬ e.1 < e.2 → g e = 0 := by
      simp only [s3ba3_validOrients, s3ba3_orientsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      intro e hnot
      exact hg.1 e (by simp [s3ba3_allPairs, hnot])
    have hne : (s3ba3_compSet g).Nonempty :=
      ⟨s3ba3_compOf g ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
    rw [← s3ba3_mobius_sum (s3ba3_compSet g) hne]
    refine Finset.sum_nbij'
      (fun p => if hp : ∀ c ∈ s3ba3_compSet g, ∃ b ∈ p.parts, c ⊆ b then s3ba3_quotPart g p hp
        else Finpartition.indiscrete hne.ne_empty)
      (fun q => s3ba3_liftPart g q) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [s3ba3_respects_iff_comp_subset _ g hg0]
      intro c hc
      rcases q.exists_mem hc with ⟨B, hB, hcB⟩
      refine ⟨B.biUnion id, Finset.mem_image.mpr ⟨B, hB, rfl⟩, fun v hv => ?_⟩
      exact Finset.mem_biUnion.mpr ⟨c, hcB, hv⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hcomp := (s3ba3_respects_iff_comp_subset p g hg0).mp hp
      rw [dif_pos hcomp]
      ext b
      simp only [s3ba3_liftPart, s3ba3_quotPart, Finset.mem_image]
      constructor
      · rintro ⟨B, ⟨b0, hb0, rfl⟩, rfl⟩
        have heq : ((s3ba3_compSet g).filter fun c => c ⊆ b0).biUnion id = b0 := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
          constructor
          · rintro ⟨c, ⟨_, hsub⟩, hvc⟩; exact hsub hvc
          · intro hvb0
            have hcv : s3ba3_compOf g v ∈ s3ba3_compSet g :=
              Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
            rcases hcomp _ hcv with ⟨b', hb', hsub⟩
            have hbb' : b0 = b' := by
              by_contra hne'
              exact Finset.disjoint_left.mp (p.disjoint hb0 hb' hne') hvb0 (hsub (s3ba3_compOf_self g v))
            exact ⟨s3ba3_compOf g v, ⟨hcv, hbb' ▸ hsub⟩, s3ba3_compOf_self g v⟩
        rw [heq]; exact hb0
      · intro hb
        refine ⟨(s3ba3_compSet g).filter fun c => c ⊆ b, ⟨b, hb, rfl⟩, ?_⟩
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
        constructor
        · rintro ⟨c, ⟨_, hsub⟩, hvc⟩; exact hsub hvc
        · intro hvb
          have hcv : s3ba3_compOf g v ∈ s3ba3_compSet g :=
            Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
          rcases hcomp _ hcv with ⟨b', hb', hsub⟩
          have hbb' : b = b' := by
            by_contra hne'
            exact Finset.disjoint_left.mp (p.disjoint hb hb' hne') hvb (hsub (s3ba3_compOf_self g v))
          exact ⟨s3ba3_compOf g v, ⟨hcv, hbb' ▸ hsub⟩, s3ba3_compOf_self g v⟩
    · intro q _
      have hcomp : ∀ c ∈ s3ba3_compSet g, ∃ b ∈ (s3ba3_liftPart g q).parts, c ⊆ b := by
        intro c hc
        rcases q.exists_mem hc with ⟨B, hB, hcB⟩
        exact ⟨B.biUnion id, Finset.mem_image.mpr ⟨B, hB, rfl⟩, fun v hv =>
          Finset.mem_biUnion.mpr ⟨c, hcB, hv⟩⟩
      rw [dif_pos hcomp]
      ext B
      simp only [s3ba3_quotPart, s3ba3_liftPart, Finset.mem_image]
      constructor
      · rintro ⟨b, ⟨A, hA, rfl⟩, rfl⟩
        have heq : (s3ba3_compSet g).filter (fun c => c ⊆ A.biUnion id) = A := by
          ext c
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hc, hsub⟩
            have hc' := hc
            simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and] at hc'
            rcases hc' with ⟨v, rfl⟩
            have hv := hsub (s3ba3_compOf_self g v)
            simp only [Finset.mem_biUnion, id_eq] at hv
            rcases hv with ⟨cA, hcA, hvcA⟩
            have hcA' := q.le hA hcA
            simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and] at hcA'
            rcases hcA' with ⟨uA, rfl⟩
            rw [s3ba3_compOf_eq_of_mem g hvcA]
            exact hcA
          · intro hcA
            exact ⟨q.le hA hcA, fun v hv => Finset.mem_biUnion.mpr ⟨c, hcA, hv⟩⟩
        rw [heq]; exact hA
      · intro hB
        refine ⟨B.biUnion id, ⟨B, hB, rfl⟩, ?_⟩
        ext c
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hc, hsub⟩
          have hc' := hc
          simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and] at hc'
          rcases hc' with ⟨v, rfl⟩
          have hv := hsub (s3ba3_compOf_self g v)
          simp only [Finset.mem_biUnion, id_eq] at hv
          rcases hv with ⟨cB, hcB, hvcB⟩
          have hcB' := q.le hB hcB
          simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and] at hcB'
          rcases hcB' with ⟨uB, rfl⟩
          rw [s3ba3_compOf_eq_of_mem g hvcB]
          exact hcB
        · intro hcB
          exact ⟨q.le hB hcB, fun v hv => Finset.mem_biUnion.mpr ⟨c, hcB, hv⟩⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hcomp := (s3ba3_respects_iff_comp_subset p g hg0).mp hp
      rw [dif_pos hcomp]
      have hcard : (s3ba3_quotPart g p hcomp).parts.card = p.parts.card := by
        unfold s3ba3_quotPart
        refine Finset.card_image_of_injOn fun a ha b hb heq => ?_
        by_contra hne'
        rcases Finset.nonempty_iff_ne_empty.mpr (p.ne_bot ha) with ⟨v, hv⟩
        have hcv : s3ba3_compOf g v ∈ s3ba3_compSet g :=
          Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
        rcases hcomp _ hcv with ⟨a', ha', hsub⟩
        have haa' : a = a' := by
          by_contra hne''
          exact Finset.disjoint_left.mp (p.disjoint ha ha' hne'') hv (hsub (s3ba3_compOf_self g v))
        have hmem : s3ba3_compOf g v ∈ (s3ba3_compSet g).filter fun c => c ⊆ b :=
          heq ▸ Finset.mem_filter.mpr ⟨hcv, haa' ▸ hsub⟩
        exact Finset.disjoint_left.mp (p.disjoint ha hb hne') hv
          ((Finset.mem_filter.mp hmem).2 (s3ba3_compOf_self g v))
      rw [hcard]
  · rw [Finset.sum_boole]


private lemma s3ba3_compSet_card_one_iff {n : ℕ} (hn : 0 < n) (g : Fin n × Fin n → Fin 3) :
    (s3ba3_compSet g).card = 1 ↔ (SimpleGraph.fromRel (s3ba3_arcOf g)).Connected := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨c0, hc0⟩
    refine ⟨fun u v => ?_⟩
    have hu : s3ba3_compOf g u = c0 := by
      have : s3ba3_compOf g u ∈ s3ba3_compSet g := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
      rw [hc0, Finset.mem_singleton] at this; exact this
    have hv : s3ba3_compOf g v = c0 := by
      have : s3ba3_compOf g v ∈ s3ba3_compSet g := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      rw [hc0, Finset.mem_singleton] at this; exact this
    have hmem : v ∈ s3ba3_compOf g u := by rw [hu, ← hv]; exact s3ba3_compOf_self g v
    exact (s3ba3_mem_compOf g v u).mp hmem
  · intro hconn
    rw [Finset.card_eq_one]
    refine ⟨s3ba3_compOf g ⟨0, hn⟩, ?_⟩
    ext c
    simp only [s3ba3_compSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      exact s3ba3_compOf_eq_of_mem g ((s3ba3_mem_compOf g v ⟨0, hn⟩).mpr (hconn.preconnected _ _))
    · rintro rfl; exact ⟨⟨0, hn⟩, rfl⟩

private lemma s3ba3_arcOf_asymm {n : ℕ} (g : Fin n × Fin n → Fin 3) :
    Std.Asymm (s3ba3_arcOf g) := by
  refine ⟨fun u v huv hvu => ?_⟩
  rcases huv with ⟨hlt, h1⟩ | ⟨hlt, h2⟩ <;> rcases hvu with ⟨hlt', h1'⟩ | ⟨hlt', h2'⟩
  · exact lt_asymm hlt hlt'
  · rw [h1] at h2'; exact absurd h2' (by decide)
  · rw [h2] at h1'; exact absurd h1' (by decide)
  · exact lt_asymm hlt hlt'

private lemma s3ba3_arcCount_arcOf {n : ℕ} (g : Fin n × Fin n → Fin 3) :
    DDMOGConnectedMinimum.arcCount (s3ba3_arcOf g) =
      (∑ e ∈ s3ba3_allPairs n, s3ba3_dirTerm e (g e)).1 := by
  classical
  rw [Prod.fst_sum]
  unfold DDMOGConnectedMinimum.arcCount
  have hpart : (Finset.univ.filter fun p : Fin n × Fin n => s3ba3_arcOf g p.1 p.2) =
      ((s3ba3_allPairs n).filter fun e => g e = 1) ∪
      (((s3ba3_allPairs n).filter fun e => g e = 2).image Prod.swap) := by
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, s3ba3_allPairs, Finset.mem_filter, Finset.mem_product,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, s3ba3_arcOf]
    constructor
    · rintro (⟨hlt, h1⟩ | ⟨hlt, h2⟩)
      · left; exact ⟨hlt, h1⟩
      · right; exact ⟨v, u, ⟨hlt, h2⟩, rfl, rfl⟩
    · rintro (⟨hlt, h1⟩ | ⟨a, b, ⟨hlt, h2⟩, rfl, rfl⟩)
      · left; exact ⟨hlt, h1⟩
      · right; exact ⟨hlt, h2⟩
  have hdisj : Disjoint ((s3ba3_allPairs n).filter fun e => g e = 1)
      (((s3ba3_allPairs n).filter fun e => g e = 2).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, s3ba3_allPairs, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨a, b, ⟨hlt2, _⟩, rfl, rfl⟩
    exact lt_asymm h1.1 hlt2
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective]
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold s3ba3_dirTerm
  rcases s3ba3_fin3_cases (g e) with h0 | h1 | h2
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; simp

private lemma s3ba3_weight_arcOf {n : ℕ} (g : Fin n × Fin n → Fin 3) (v : Fin n) :
    DDMOGConnectedMinimum.weight (s3ba3_arcOf g) v =
      (∑ e ∈ s3ba3_allPairs n, s3ba3_dirTerm e (g e)).2 v := by
  classical
  rw [Prod.snd_sum, Finset.sum_apply]
  unfold s3ba3_allPairs
  rw [Finset.sum_filter, Finset.sum_product]
  have hterm : ∀ i j : Fin n,
      (if i < j then (s3ba3_dirTerm (i, j) (g (i, j))).2 v else 0) =
      ((if v = j then (if i < j ∧ g (i, j) = 1 then DDMOGConnectedMinimum.label i else 0) else 0) +
       (if v = i then (if i < j ∧ g (i, j) = 2 then DDMOGConnectedMinimum.label j else 0) else 0)) -
      ((if v = i then (if i < j ∧ g (i, j) = 1 then DDMOGConnectedMinimum.label j else 0) else 0) +
       (if v = j then (if i < j ∧ g (i, j) = 2 then DDMOGConnectedMinimum.label i else 0) else 0)) := by
    intro i j
    unfold s3ba3_dirTerm DDMOGConnectedMinimum.weightStep
    rcases s3ba3_fin3_cases (g (i, j)) with h0 | h1 | h2
    · rw [h0]
      have h01 : ((0 : Fin 3) = 1) ↔ False := by decide
      have h02 : ((0 : Fin 3) = 2) ↔ False := by decide
      simp [h01, h02]
    · rw [h1]
      have h12 : ((1 : Fin 3) = 2) ↔ False := by decide
      by_cases hlt : i < j
      · have hne : i ≠ j := ne_of_lt hlt
        by_cases hvj : v = j <;> by_cases hvi : v = i
        · exfalso; exact hne (hvi.symm.trans hvj)
        · simp [hlt, h12, hvj, hvi]
        · simp [hlt, h12, hvj, hvi]
        · simp [hlt, h12, hvj, hvi]
      · simp [hlt]
    · rw [h2]
      have h21 : ((2 : Fin 3) = 1) ↔ False := by decide
      by_cases hlt : i < j
      · have hne : i ≠ j := ne_of_lt hlt
        by_cases hvj : v = j <;> by_cases hvi : v = i
        · exfalso; exact hne (hvi.symm.trans hvj)
        · simp [hlt, h21, hvj, hvi]
        · simp [hlt, h21, hvj, hvi]
        · simp [hlt, h21, hvj, hvi]
      · simp [hlt]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold DDMOGConnectedMinimum.weight
  congr 1
  · have hA : (∑ i : Fin n, ∑ j : Fin n,
        if v = j then (if i < j ∧ g (i, j) = 1 then DDMOGConnectedMinimum.label i else 0) else 0) =
        ∑ i : Fin n, if i < v ∧ g (i, v) = 1 then DDMOGConnectedMinimum.label i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    have hB : (∑ i : Fin n, ∑ j : Fin n,
        if v = i then (if i < j ∧ g (i, j) = 2 then DDMOGConnectedMinimum.label j else 0) else 0) =
        ∑ j : Fin n, if v < j ∧ g (v, j) = 2 then DDMOGConnectedMinimum.label j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold s3ba3_arcOf
    by_cases hlt : u < v
    · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · simp [hlt]
  · have hC : (∑ i : Fin n, ∑ j : Fin n,
        if v = i then (if i < j ∧ g (i, j) = 1 then DDMOGConnectedMinimum.label j else 0) else 0) =
        ∑ j : Fin n, if v < j ∧ g (v, j) = 1 then DDMOGConnectedMinimum.label j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    have hD : (∑ i : Fin n, ∑ j : Fin n,
        if v = j then (if i < j ∧ g (i, j) = 2 then DDMOGConnectedMinimum.label i else 0) else 0) =
        ∑ i : Fin n, if i < v ∧ g (i, v) = 2 then DDMOGConnectedMinimum.label i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    rw [hC, hD, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold s3ba3_arcOf
    by_cases hlt : v < u
    · have hnot : ¬ u < v := not_lt.mpr (le_of_lt hlt)
      simp [hlt, hnot]
    · simp [hlt]

private lemma s3ba3_connected_nontrivial {n : ℕ} (hn : 2 ≤ n) (arc : Fin n → Fin n → Prop)
    (hconn : (SimpleGraph.fromRel arc).Connected) :
    ∀ v : Fin n, ∃ u : Fin n, arc v u ∨ arc u v := by
  intro v
  have hother : ∃ w : Fin n, w ≠ v := by
    by_cases hv : v.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hval : (1 : ℕ) = v.val := congr_arg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hval : (0 : ℕ) = v.val := congr_arg Fin.val h
      omega
  rcases hother with ⟨w, hwv⟩
  rcases hconn.preconnected v w with ⟨walk⟩
  cases walk with
  | nil => exact absurd rfl hwv
  | @cons _ u _ hadj _ =>
    exact ⟨u, hadj.2⟩

private lemma s3ba3_coeff_pos_iff {n m : ℕ} (hn : 2 ≤ n) :
    0 < DDMOGConnectedMinimum.connectedCoefficient n m ↔
      m ∈ DDMOGConnectedMinimum.connectedArcCounts n := by
  classical
  have hn0 : 0 < n := by omega
  rw [s3ba3_connectedCoefficient_eq_card hn0, Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨g, hg⟩
    simp only [Finset.mem_filter, s3ba3_validOrients, s3ba3_orientsOn, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨⟨_, hsum⟩, hcomp1⟩
    refine ⟨s3ba3_arcOf g, ?_, ?_⟩
    · have hconn := (s3ba3_compSet_card_one_iff hn0 g).mp hcomp1
      refine ⟨s3ba3_arcOf_asymm g, s3ba3_connected_nontrivial hn _ hconn, hconn, 0, fun v => ?_⟩
      rw [s3ba3_weight_arcOf, hsum]; rfl
    · rw [s3ba3_arcCount_arcOf, hsum]
  · rintro ⟨arc, ⟨hasymm, _, hconn, magic, hmagic⟩, hm⟩
    have hm0 : magic = 0 := s3ba3_magic_eq_zero hn0 arc magic hmagic
    subst hm0
    let g : Fin n × Fin n → Fin 3 := fun e =>
      if e.1 < e.2 then (if arc e.1 e.2 then 1 else if arc e.2 e.1 then 2 else 0) else 0
    have harc : s3ba3_arcOf g = arc := by
      funext u v
      apply propext
      unfold s3ba3_arcOf
      dsimp only [g]
      by_cases huv : u < v
      · have hnot : ¬ v < u := not_lt.mpr (le_of_lt huv)
        simp only [huv, hnot, ite_true, ite_false, true_and, false_and, or_false]
        by_cases h1 : arc u v
        · simp [h1]
        · by_cases h2 : arc v u
          · simp [h1, h2]
          · simp [h1, h2]
      · by_cases hvu : v < u
        · simp only [huv, hvu, ite_true, ite_false, true_and, false_and, false_or]
          by_cases h1 : arc v u
          · have hnot2 : ¬ arc u v := fun h => hasymm.asymm v u h1 h
            simp [h1, hnot2]
          · by_cases h2 : arc u v
            · simp [h1, h2]
            · simp [h1, h2]
        · have heq : u = v := le_antisymm (not_lt.mp hvu) (not_lt.mp huv)
          subst heq
          have hirr : ¬ arc u u := fun h => hasymm.asymm u u h h
          simp [hirr]
    refine ⟨g, ?_⟩
    simp only [Finset.mem_filter, s3ba3_validOrients, s3ba3_orientsOn, Finset.mem_univ, true_and]
    refine ⟨⟨fun e he => ?_, ?_⟩, ?_⟩
    · have hnot : ¬ e.1 < e.2 := by
        intro hlt; exact he (by simp [s3ba3_allPairs, hlt])
      simp [g, hnot]
    · ext
      · rw [← s3ba3_arcCount_arcOf g, harc, hm]
      · rename_i v
        rw [← s3ba3_weight_arcOf g v, harc, hmagic v]
        rfl
    · rw [s3ba3_compSet_card_one_iff hn0 g, harc]
      exact hconn

private lemma s3ba3_arcCount_le_choose_two {n : ℕ} (arc : Fin n → Fin n → Prop)
    (hasymm : Std.Asymm arc) :
    DDMOGConnectedMinimum.arcCount arc ≤ n.choose 2 := by
  classical
  unfold DDMOGConnectedMinimum.arcCount
  have hinj : Set.InjOn (fun p : Fin n × Fin n => if p.1 < p.2 then p else p.swap)
      ((Finset.univ.filter fun p : Fin n × Fin n => arc p.1 p.2) : Set (Fin n × Fin n)) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hpne : p.1 ≠ p.2 := fun h => hasymm.asymm p.1 p.2 (h ▸ hp) (h ▸ hp)
    have hqne : q.1 ≠ q.2 := fun h => hasymm.asymm q.1 q.2 (h ▸ hq) (h ▸ hq)
    by_cases hp1 : p.1 < p.2 <;> by_cases hq1 : q.1 < q.2
    · simp only [hp1, hq1, ite_true] at heq; exact heq
    · simp only [hp1, hq1, ite_true, ite_false] at heq
      have : p.1 = q.2 ∧ p.2 = q.1 := by
        rw [Prod.ext_iff] at heq; exact heq
      exact absurd hq (fun h => hasymm.asymm p.1 p.2 hp (this.1 ▸ this.2 ▸ h))
    · simp only [hp1, hq1, ite_true, ite_false] at heq
      have : p.2 = q.1 ∧ p.1 = q.2 := by
        rw [Prod.ext_iff] at heq; exact heq
      exact absurd hp (fun h => hasymm.asymm q.1 q.2 hq (this.1 ▸ this.2 ▸ h))
    · simp only [hp1, hq1, ite_false] at heq
      exact Prod.swap_injective heq
  have hmaps : Finset.image (fun p : Fin n × Fin n => if p.1 < p.2 then p else p.swap)
      (Finset.univ.filter fun p : Fin n × Fin n => arc p.1 p.2) ⊆ s3ba3_allPairs n := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨p, hp, rfl⟩
    have hpne : p.1 ≠ p.2 := fun h => hasymm.asymm p.1 p.2 (h ▸ hp) (h ▸ hp)
    by_cases hlt : p.1 < p.2
    · simp [s3ba3_allPairs, hlt]
    · have hgt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) hpne.symm
      simp [s3ba3_allPairs, hlt, hgt]
  calc (Finset.univ.filter fun p : Fin n × Fin n => arc p.1 p.2).card
      = (Finset.image (fun p : Fin n × Fin n => if p.1 < p.2 then p else p.swap)
          (Finset.univ.filter fun p : Fin n × Fin n => arc p.1 p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (s3ba3_allPairs n).card := Finset.card_le_card hmaps
    _ = n.choose 2 := by
      have hcard : (s3ba3_allPairs n).card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
        · intro p hp
          simp only [s3ba3_allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp)⟩
        · intro p hp q hq heq
          simp only [s3ba3_allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp hq
          have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
          rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
          · exact absurd (h1.trans h2.symm) (ne_of_lt hp)
          · exact Prod.ext h1 h2
          · exfalso; rw [h1, h2] at hp; exact lt_asymm hp hq
          · exact absurd (h1.trans h2.symm) (ne_of_lt hp)
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          rcases Finset.card_eq_two.mp hs.2 with ⟨a, b, hab, rfl⟩
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), by simp [s3ba3_allPairs, hlt], rfl⟩
          · exact ⟨(b, a), by simp [s3ba3_allPairs, hgt], Finset.pair_comm b a⟩
      rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]


private noncomputable def s3ba3_nbhd {n : ℕ} (arc : Fin n → Fin n → Prop) (v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => arc u v ∨ arc v u

private lemma s3ba3_deg_ge_three {n : ℕ} (arc : Fin n → Fin n → Prop)
    (hasymm : Std.Asymm arc) (hnontriv : ∀ v, ∃ u, arc v u ∨ arc u v)
    (hw : ∀ v, DDMOGConnectedMinimum.weight arc v = 0) (v : Fin n) :
    3 ≤ (s3ba3_nbhd arc v).card := by
  classical
  have hcard_ne0 : (s3ba3_nbhd arc v).card ≠ 0 := by
    rw [Finset.card_ne_zero]
    rcases hnontriv v with ⟨u, hvu | huv⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hvu⟩⟩
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl huv⟩⟩
  have hwt : DDMOGConnectedMinimum.weight arc v =
      ∑ u ∈ s3ba3_nbhd arc v,
        (if arc u v then DDMOGConnectedMinimum.label u else -DDMOGConnectedMinimum.label u) := by
    unfold DDMOGConnectedMinimum.weight
    rw [← Finset.sum_sub_distrib]
    trans ∑ u ∈ s3ba3_nbhd arc v,
        ((if arc u v then DDMOGConnectedMinimum.label u else 0) -
         (if arc v u then DDMOGConnectedMinimum.label u else 0))
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
      simp [hu.1, hu.2]
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with huv | hvu
      · have hnot : ¬ arc v u := fun h => hasymm.asymm u v huv h
        simp [huv, hnot]
      · have hnot : ¬ arc u v := fun h => hasymm.asymm v u hvu h
        simp [hvu, hnot]
  have hcard_ne1 : (s3ba3_nbhd arc v).card ≠ 1 := by
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨u, hu⟩
    have h0 := hw v
    rw [hwt, hu, Finset.sum_singleton] at h0
    unfold DDMOGConnectedMinimum.label at h0
    split_ifs at h0 <;> omega
  have hcard_ne2 : (s3ba3_nbhd arc v).card ≠ 2 := by
    intro h2
    rcases Finset.card_eq_two.mp h2 with ⟨u, w, huw, hu⟩
    have h0 := hw v
    rw [hwt, hu, Finset.sum_pair huw] at h0
    have hne_val : u.val ≠ w.val := fun h => huw (Fin.ext h)
    unfold DDMOGConnectedMinimum.label at h0
    split_ifs at h0 <;> omega
  omega

private lemma s3ba3_sum_deg_eq_two_arcCount {n : ℕ} (arc : Fin n → Fin n → Prop)
    (hasymm : Std.Asymm arc) :
    ∑ v : Fin n, (s3ba3_nbhd arc v).card = 2 * DDMOGConnectedMinimum.arcCount arc := by
  classical
  have h1 : ∀ v : Fin n, (s3ba3_nbhd arc v).card =
      (Finset.univ.filter fun u => arc u v).card + (Finset.univ.filter fun u => arc v u).card := by
    intro v
    have hunion : s3ba3_nbhd arc v =
        (Finset.univ.filter fun u => arc u v) ∪ (Finset.univ.filter fun u => arc v u) := by
      ext u; simp [s3ba3_nbhd]
    have hdisj : Disjoint (Finset.univ.filter fun u => arc u v)
        (Finset.univ.filter fun u => arc v u) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hasymm.asymm u v h1 h2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  simp_rw [h1, Finset.sum_add_distrib]
  have hin : (∑ v : Fin n, (Finset.univ.filter fun u => arc u v).card) =
      DDMOGConnectedMinimum.arcCount arc := by
    unfold DDMOGConnectedMinimum.arcCount
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, ← Finset.sum_product']
    rfl
  have hout : (∑ v : Fin n, (Finset.univ.filter fun u => arc v u).card) =
      DDMOGConnectedMinimum.arcCount arc := by
    unfold DDMOGConnectedMinimum.arcCount
    simp_rw [Finset.card_filter]
    rw [← Finset.sum_product']
    rfl
  rw [hin, hout]; ring

private lemma s3ba3_two_arcCount_ge_three_n {n : ℕ} (hn : 0 < n) (arc : Fin n → Fin n → Prop)
    (h : DDMOGConnectedMinimum.ConnectedNontrivialDDMOG arc) :
    3 * n ≤ 2 * DDMOGConnectedMinimum.arcCount arc := by
  rcases h with ⟨hasymm, hnontriv, _, magic, hmagic⟩
  have hm0 := s3ba3_magic_eq_zero hn arc magic hmagic
  subst hm0
  rw [← s3ba3_sum_deg_eq_two_arcCount arc hasymm]
  calc 3 * n = ∑ _v : Fin n, 3 := by simp [mul_comm]
    _ ≤ ∑ v : Fin n, (s3ba3_nbhd arc v).card :=
      Finset.sum_le_sum fun v _ => s3ba3_deg_ge_three arc hasymm hnontriv hmagic v

private lemma s3ba3_no_ddmog_le_four {n : ℕ} (hn : 0 < n) (hn4 : n ≤ 4)
    (arc : Fin n → Fin n → Prop) (h : DDMOGConnectedMinimum.ConnectedNontrivialDDMOG arc) :
    False := by
  classical
  rcases h with ⟨hasymm, hnontriv, _, magic, hmagic⟩
  have hm0 := s3ba3_magic_eq_zero hn arc magic hmagic
  subst hm0
  have hdeg_le : ∀ v : Fin n, (s3ba3_nbhd arc v).card ≤ n - 1 := by
    intro v
    have hsub : s3ba3_nbhd arc v ⊆ Finset.univ.erase v := by
      intro u hu
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      rcases hu with h1 | h1 <;> exact hasymm.asymm u u h1 h1
    calc (s3ba3_nbhd arc v).card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = n - 1 := by simp [Finset.card_erase_of_mem]
  have h0deg := s3ba3_deg_ge_three arc hasymm hnontriv hmagic ⟨0, hn⟩
  have h0le := hdeg_le ⟨0, hn⟩
  have hn_eq : n = 4 := by omega
  subst hn_eq
  have hv2 : (s3ba3_nbhd arc (2 : Fin 4)).card = 3 := by
    have hge := s3ba3_deg_ge_three arc hasymm hnontriv hmagic (2 : Fin 4)
    have hle := hdeg_le (2 : Fin 4)
    omega
  have hsub2 : s3ba3_nbhd arc (2 : Fin 4) = Finset.univ.erase (2 : Fin 4) := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq; subst heq
      rcases hu with h1 | h1 <;> exact hasymm.asymm _ _ h1 h1
    · rw [hv2]; simp
  have hwt2 := hmagic (2 : Fin 4)
  unfold DDMOGConnectedMinimum.weight at hwt2
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hwt2
  have hne22 : ¬ arc (2 : Fin 4) (2 : Fin 4) := fun h => hasymm.asymm _ _ h h
  have hmem0 : (0 : Fin 4) ∈ s3ba3_nbhd arc (2 : Fin 4) := by rw [hsub2]; decide
  have hmem1 : (1 : Fin 4) ∈ s3ba3_nbhd arc (2 : Fin 4) := by rw [hsub2]; decide
  have hmem3 : (3 : Fin 4) ∈ s3ba3_nbhd arc (2 : Fin 4) := by rw [hsub2]; decide
  simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hmem0 hmem1 hmem3
  rcases hmem0 with h0a | h0b <;> rcases hmem1 with h1a | h1b <;> rcases hmem3 with h3a | h3b
  all_goals
    try (have : ¬ arc (2 : Fin 4) (0 : Fin 4) := fun h => hasymm.asymm _ _ h0a h)
    try (have : ¬ arc (0 : Fin 4) (2 : Fin 4) := fun h => hasymm.asymm _ _ h0b h)
    try (have : ¬ arc (2 : Fin 4) (1 : Fin 4) := fun h => hasymm.asymm _ _ h1a h)
    try (have : ¬ arc (1 : Fin 4) (2 : Fin 4) := fun h => hasymm.asymm _ _ h1b h)
    try (have : ¬ arc (2 : Fin 4) (3 : Fin 4) := fun h => hasymm.asymm _ _ h3a h)
    try (have : ¬ arc (3 : Fin 4) (2 : Fin 4) := fun h => hasymm.asymm _ _ h3b h)
    simp only [DDMOGConnectedMinimum.label, hne22, *, ite_true, ite_false] at hwt2
    norm_num at hwt2

private lemma s3ba3_even_nbhd_label_sum {n : ℕ} (arc : Fin n → Fin n → Prop)
    (hasymm : Std.Asymm arc) (v : Fin n) (hw : DDMOGConnectedMinimum.weight arc v = 0) :
    Even (∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) := by
  classical
  have hin_eq_out :
      (∑ u : Fin n, if arc u v then DDMOGConnectedMinimum.label u else 0) =
      (∑ u : Fin n, if arc v u then DDMOGConnectedMinimum.label u else 0) := by
    unfold DDMOGConnectedMinimum.weight at hw
    omega
  have hsum : (∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) =
      (∑ u : Fin n, if arc u v then DDMOGConnectedMinimum.label u else 0) +
      (∑ u : Fin n, if arc v u then DDMOGConnectedMinimum.label u else 0) := by
    rw [← Finset.sum_add_distrib]
    trans ∑ u ∈ s3ba3_nbhd arc v,
        ((if arc u v then DDMOGConnectedMinimum.label u else 0) +
         (if arc v u then DDMOGConnectedMinimum.label u else 0))
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with huv | hvu
      · have hnot : ¬ arc v u := fun h => hasymm.asymm u v huv h
        simp [huv, hnot]
      · have hnot : ¬ arc u v := fun h => hasymm.asymm v u hvu h
        simp [hvu, hnot]
    · refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
      simp [hu.1, hu.2]
  rw [hsum, hin_eq_out]
  exact ⟨_, rfl⟩

private lemma s3ba3_two_mul_sum_range_succ (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma s3ba3_no_three_regular_mod4_eq2 {n : ℕ} (hmod : n % 4 = 2)
    (arc : Fin n → Fin n → Prop) (h : DDMOGConnectedMinimum.ConnectedNontrivialDDMOG arc) :
    DDMOGConnectedMinimum.arcCount arc ≠ 3 * n / 2 := by
  classical
  intro hm
  have hn : 0 < n := by omega
  rcases h with ⟨hasymm, hnontriv, _, magic, hmagic⟩
  have hm0 := s3ba3_magic_eq_zero hn arc magic hmagic
  subst hm0
  have hsum_deg : ∑ v : Fin n, (s3ba3_nbhd arc v).card = 3 * n := by
    rw [s3ba3_sum_deg_eq_two_arcCount arc hasymm, hm]; omega
  have hdeg3 : ∀ v : Fin n, (s3ba3_nbhd arc v).card = 3 := by
    intro v
    have hge := fun u => s3ba3_deg_ge_three arc hasymm hnontriv hmagic u
    by_contra hne
    have hgt : 3 < (s3ba3_nbhd arc v).card := by have := hge v; omega
    have hlt : (∑ _u : Fin n, 3) < ∑ u : Fin n, (s3ba3_nbhd arc u).card :=
      Finset.sum_lt_sum (fun u _ => hge u) ⟨v, Finset.mem_univ _, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  have heven : Even (∑ v : Fin n, ∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) := by
    refine Finset.even_sum _ fun v _ => s3ba3_even_nbhd_label_sum arc hasymm v (hmagic v)
  have hswap : (∑ v : Fin n, ∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) =
      3 * ∑ u : Fin n, DDMOGConnectedMinimum.label u := by
    have h1 : ∀ v : Fin n, (∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) =
        ∑ u : Fin n, if u ∈ s3ba3_nbhd arc v then DDMOGConnectedMinimum.label u else 0 := by
      intro v
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsymm : ∀ v : Fin n, (u ∈ s3ba3_nbhd arc v) ↔ (v ∈ s3ba3_nbhd arc u) := by
      intro v; simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and, or_comm]
    simp_rw [hsymm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun v => v ∈ s3ba3_nbhd arc u).card = 3 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hdeg3 u
    rw [hcard]; norm_num
  rw [hswap] at heven
  have hsum_val : 2 * (∑ u : Fin n, DDMOGConnectedMinimum.label u) = (n : ℤ) * ((n : ℤ) + 1) := by
    have hfin : (∑ u : Fin n, DDMOGConnectedMinimum.label u) =
        ((∑ i ∈ Finset.range n, (i + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      unfold DDMOGConnectedMinimum.label
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℤ) + 1) n]
      refine Finset.sum_congr rfl fun i _ => by push_cast; rfl
    rw [hfin]
    exact_mod_cast s3ba3_two_mul_sum_range_succ n
  rcases heven with ⟨t, ht⟩
  have h2t : 3 * ((n : ℤ) * ((n : ℤ) + 1)) = 4 * t := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (n : ℤ) = 4 * k + 2 := ⟨(n : ℤ) / 4, by omega⟩
  rw [hk] at h2t
  have hmod4 : (3 * ((4 * k + 2) * (4 * k + 2 + 1))) % 4 = (4 * t) % 4 := congr_arg (· % 4) h2t
  have hL : 3 * ((4 * k + 2) * (4 * k + 2 + 1)) = 4 * (12 * k * k + 15 * k + 4) + 2 := by ring
  rw [hL] at hmod4
  omega


private def s3ba3_popcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, mask => (mask % 2) + s3ba3_popcount k (mask / 2)

private def s3ba3_genMasks : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | k + 1, maxD =>
    let rest0 := (s3ba3_genMasks k maxD).map (· * 2)
    if maxD == 0 then rest0
    else rest0 ++ (s3ba3_genMasks k (maxD - 1)).map (fun m => m * 2 + 1)

private def s3ba3_subsetSum : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, target => target == 0
  | k + 1, idx, mask, target =>
    if mask % 2 == 1 then
      (if idx + 1 ≤ target then s3ba3_subsetSum k (idx + 1) (mask / 2) (target - (idx + 1)) else false) ||
      s3ba3_subsetSum k (idx + 1) (mask / 2) target
    else
      s3ba3_subsetSum k (idx + 1) (mask / 2) target

private def s3ba3_labelSum : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, idx, mask =>
    (if mask % 2 == 1 then idx + 1 else 0) + s3ba3_labelSum k (idx + 1) (mask / 2)

private def s3ba3_validMask (n maxD v mask : ℕ) : Bool :=
  let d := s3ba3_popcount n mask
  let s := s3ba3_labelSum n 0 mask
  decide (3 ≤ d) && decide (d ≤ maxD) &&
    ((mask / (2 ^ v)) % 2 == 0) &&
    (s % 2 == 0) &&
    s3ba3_subsetSum n 0 mask (s / 2)

private def s3ba3_validMasksFor (n maxD v : ℕ) : List (ℕ × ℕ) :=
  ((s3ba3_genMasks n maxD).filter (s3ba3_validMask n maxD v)).map fun m => (s3ba3_popcount n m, m)

private def s3ba3_compat (v mask : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | m :: rest, u =>
    (((mask / (2 ^ u)) % 2) == ((m / (2 ^ v)) % 2)) && s3ba3_compat v mask rest (u + 1)

private def s3ba3_bt (n : ℕ) (cand : List (List (ℕ × ℕ))) (skip : List (List ℕ)) :
    ℕ → ℕ → List ℕ → Bool
  | 0, exLeft, chosen =>
    if exLeft == 0 then skip.contains chosen else true
  | rem + 1, exLeft, chosen =>
    let v := n - (rem + 1)
    let opts := cand.getD v []
    opts.all fun dm =>
      let ex := dm.1 - 3
      if ex ≤ exLeft && s3ba3_compat v dm.2 chosen 0 then
        s3ba3_bt n cand skip rem (exLeft - ex) (chosen ++ [dm.2])
      else true

private def s3ba3_checkAll (n extra : ℕ) (skip : List (List ℕ)) : Bool :=
  let cand := (List.range n).map (s3ba3_validMasksFor n (3 + extra))
  s3ba3_bt n cand skip n extra []

private lemma s3ba3_check_6_10 : s3ba3_checkAll 6 2 [] = true := by decide
private lemma s3ba3_check_7_11 : s3ba3_checkAll 7 1 [] = true := by decide
private lemma s3ba3_check_8_12 : s3ba3_checkAll 8 0 [] = true := by decide
private def s3ba3_bt0_chunk (lo hi : ℕ) : Bool :=
  let cand := (List.range 9).map (s3ba3_validMasksFor 9 4)
  let skip := [[148, 280, 97, 162, 387, 76, 292, 25, 82]]
  (((cand.getD 0 []).drop lo).take (hi - lo)).all fun dm =>
    let ex := dm.1 - 3
    if ex ≤ 1 && s3ba3_compat 0 dm.2 [] 0 then
      s3ba3_bt 9 cand skip 8 (1 - ex) [dm.2]
    else true

private lemma s3ba3_c9_len : (((List.range 9).map (s3ba3_validMasksFor 9 4)).getD 0 []).length = 32 := by decide
private lemma s3ba3_c9_0 : s3ba3_bt0_chunk 0 8 = true := by decide
private lemma s3ba3_c9_1 : s3ba3_bt0_chunk 8 16 = true := by decide
private lemma s3ba3_c9_2 : s3ba3_bt0_chunk 16 24 = true := by decide
private lemma s3ba3_c9_3 : s3ba3_bt0_chunk 24 32 = true := by decide

private lemma s3ba3_check_9_14 :
    s3ba3_checkAll 9 1 [[148, 280, 97, 162, 387, 76, 292, 25, 82]] = true := by
  unfold s3ba3_checkAll s3ba3_bt
  simp only [Nat.sub_self, List.nil_append]
  set opts := ((List.range 9).map (s3ba3_validMasksFor 9 4)).getD 0 []
  have hlen : opts.length = 32 := s3ba3_c9_len
  have h0 := s3ba3_c9_0
  have h1 := s3ba3_c9_1
  have h2 := s3ba3_c9_2
  have h3 := s3ba3_c9_3
  unfold s3ba3_bt0_chunk at h0 h1 h2 h3
  dsimp only at h0 h1 h2 h3
  rw [List.all_eq_true] at h0 h1 h2 h3 ⊢
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  have hget : ∀ lo, lo ≤ i → i < lo + 8 → opts[i] ∈ (opts.drop lo).take 8 := by
    intro lo hlo hhi
    rw [List.mem_iff_getElem]
    refine ⟨i - lo, ?_, ?_⟩
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
  by_cases c0 : i < 8
  · exact h0 _ (hget 0 (by omega) c0)
  · by_cases c1 : i < 16
    · exact h1 _ (hget 8 (by omega) c1)
    · by_cases c2 : i < 24
      · exact h2 _ (hget 16 (by omega) c2)
      · exact h3 _ (hget 24 (by omega) (by omega))


private lemma s3ba3_genMasks_complete (k maxD m : ℕ) (hm : m < 2 ^ k)
    (hp : s3ba3_popcount k m ≤ maxD) : m ∈ s3ba3_genMasks k maxD := by
  induction k generalizing maxD m with
  | zero =>
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0; simp [s3ba3_genMasks]
  | succ r ih =>
    unfold s3ba3_genMasks
    unfold s3ba3_popcount at hp
    have hdiv : m / 2 < 2 ^ r := by rw [pow_succ] at hm; omega
    by_cases hmod : m % 2 = 0
    · have hih := ih maxD (m / 2) hdiv (by omega)
      have hm_eq : m / 2 * 2 = m := by omega
      have hmem0 : m ∈ (s3ba3_genMasks r maxD).map (· * 2) :=
        List.mem_map.mpr ⟨m / 2, hih, hm_eq⟩
      split_ifs
      · exact hmem0
      · exact List.mem_append_left _ hmem0
    · have hmod1 : m % 2 = 1 := by omega
      have hmax : maxD ≠ 0 := by omega
      have hbeq : (maxD == 0) = false := beq_false_of_ne hmax
      rw [hbeq]; simp only [Bool.false_eq_true, ite_false]
      have hih := ih (maxD - 1) (m / 2) hdiv (by omega)
      have hm_eq : m / 2 * 2 + 1 = m := by omega
      exact List.mem_append_right _ (List.mem_map.mpr ⟨m / 2, hih, hm_eq⟩)

private lemma s3ba3_sum_pow_two_lt (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

private noncomputable def s3ba3_nbMask {n : ℕ} (arc : Fin n → Fin n → Prop) (v : Fin n) : ℕ := by
  classical
  exact ∑ u : Fin n, if u ∈ s3ba3_nbhd arc v then 2 ^ u.val else 0

private lemma s3ba3_nbMask_lt {n : ℕ} (arc : Fin n → Fin n → Prop) (v : Fin n) :
    s3ba3_nbMask arc v < 2 ^ n := by
  classical
  unfold s3ba3_nbMask
  calc (∑ u : Fin n, if u ∈ s3ba3_nbhd arc v then 2 ^ u.val else 0)
      ≤ ∑ u : Fin n, 2 ^ u.val := Finset.sum_le_sum fun u _ => by split_ifs <;> first | exact Nat.zero_le _ | exact le_refl _
    _ = ∑ i ∈ Finset.range n, 2 ^ i := Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n
    _ < 2 ^ n := s3ba3_sum_pow_two_lt n

private lemma s3ba3_bit_of_sum (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) (j : ℕ) (hj : j < k) :
    ((∑ i ∈ Finset.range k, f i * 2 ^ i) / 2 ^ j) % 2 = f j := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hjm : j = m
    · subst hjm
      have hlt : (∑ i ∈ Finset.range j, f i * 2 ^ i) < 2 ^ j := by
        calc (∑ i ∈ Finset.range j, f i * 2 ^ i)
            ≤ ∑ i ∈ Finset.range j, 2 ^ i := Finset.sum_le_sum fun i _ => by
              have := hf i; rcases (by omega : f i = 0 ∨ f i = 1) with hz | ho
              · simp [hz]
              · simp [ho]
          _ < 2 ^ j := s3ba3_sum_pow_two_lt j
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      have := hf j; omega
    · have hlt : j < m := by omega
      have hdvd : 2 ^ (j + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hdiv : (∑ i ∈ Finset.range m, f i * 2 ^ i + f m * 2 ^ m) / 2 ^ j =
          (∑ i ∈ Finset.range m, f i * 2 ^ i) / 2 ^ j + 2 * (f m * q) := by
        have : f m * 2 ^ m = (2 * (f m * q)) * 2 ^ j := by
          rw [hq, pow_succ]; ring
        rw [this, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv, Nat.add_mul_mod_self_left]
      exact ih hlt

private lemma s3ba3_nbMask_eq_range {n : ℕ} (arc : Fin n → Fin n → Prop) (v : Fin n) :
    s3ba3_nbMask arc v =
      ∑ i ∈ Finset.range n,
        (if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ s3ba3_nbhd arc v then 1 else 0) else 0) * 2 ^ i := by
  classical
  unfold s3ba3_nbMask
  rw [← Fin.sum_univ_eq_sum_range (fun i =>
    (if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ s3ba3_nbhd arc v then 1 else 0) else 0) * 2 ^ i) n]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [u.isLt, dite_true]
  split_ifs <;> simp

private lemma s3ba3_nbMask_bit {n : ℕ} (arc : Fin n → Fin n → Prop) (v u : Fin n) :
    (s3ba3_nbMask arc v / 2 ^ u.val) % 2 = if u ∈ s3ba3_nbhd arc v then 1 else 0 := by
  classical
  let f : ℕ → ℕ := fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ s3ba3_nbhd arc v then 1 else 0) else 0
  have hf : ∀ i, f i ≤ 1 := fun i => by dsimp only [f]; split_ifs <;> omega
  rw [s3ba3_nbMask_eq_range arc v]
  change ((∑ i ∈ Finset.range n, f i * 2 ^ i) / 2 ^ u.val) % 2 = _
  rw [s3ba3_bit_of_sum n f hf u.val u.isLt]
  simp [f, u.isLt]

private lemma s3ba3_popcount_eq (k : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) :
    s3ba3_popcount k (∑ i ∈ Finset.range k, f i * 2 ^ i) = ∑ i ∈ Finset.range k, f i := by
  induction k generalizing f with
  | zero => simp [s3ba3_popcount]
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', s3ba3_popcount]
    have hshift : (∑ x ∈ Finset.range m, f (x + 1) * 2 ^ (x + 1)) =
        2 * (∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
    rw [pow_zero, mul_one, hshift]
    have hf0 := hf 0
    have hmod : (2 * ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x + f 0) % 2 = f 0 := by omega
    have hdiv : (2 * ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x + f 0) / 2 =
        ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x := by omega
    rw [hmod, hdiv, ih (fun i => f (i + 1)) (fun i => hf (i + 1))]
    omega

private lemma s3ba3_labelSum_eq (k idx : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) :
    s3ba3_labelSum k idx (∑ i ∈ Finset.range k, f i * 2 ^ i) =
      ∑ i ∈ Finset.range k, f i * (idx + i + 1) := by
  induction k generalizing idx f with
  | zero => simp [s3ba3_labelSum]
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', s3ba3_labelSum]
    have hshift : (∑ x ∈ Finset.range m, f (x + 1) * 2 ^ (x + 1)) =
        2 * (∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
    rw [pow_zero, mul_one, hshift]
    have hf0 := hf 0
    have hmod : (2 * ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x + f 0) % 2 = f 0 := by omega
    have hdiv : (2 * ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x + f 0) / 2 =
        ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x := by omega
    rw [hmod, hdiv, ih (idx + 1) (fun i => f (i + 1)) (fun i => hf (i + 1))]
    have hadd : (∑ x ∈ Finset.range m, f (x + 1) * (idx + 1 + x + 1)) =
        ∑ x ∈ Finset.range m, f (x + 1) * (idx + (x + 1) + 1) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hadd]
    have h01 : (if (f 0 == 1) = true then idx + 1 else 0) = f 0 * (idx + 0 + 1) := by
      rcases (by omega : f 0 = 0 ∨ f 0 = 1) with hz | ho
      · simp [hz]
      · simp [ho]
    omega

private lemma s3ba3_subsetSum_complete (k idx : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ f i) :
    s3ba3_subsetSum k idx (∑ i ∈ Finset.range k, f i * 2 ^ i)
      (∑ i ∈ Finset.range k, g i * (idx + i + 1)) = true := by
  induction k generalizing idx f g with
  | zero => simp [s3ba3_subsetSum]
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', s3ba3_subsetSum]
    have hshift : (∑ x ∈ Finset.range m, f (x + 1) * 2 ^ (x + 1)) =
        2 * (∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
    rw [pow_zero, mul_one, hshift]
    have hf0 := hf 0
    have hg0 := hg 0
    have hmod : (2 * ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x + f 0) % 2 = f 0 := by omega
    have hdiv : (2 * ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x + f 0) / 2 =
        ∑ x ∈ Finset.range m, f (x + 1) * 2 ^ x := by omega
    rw [hmod, hdiv]
    have hih := ih (idx + 1) (fun i => f (i + 1)) (fun i => g (i + 1))
      (fun i => hf (i + 1)) (fun i => hg (i + 1))
    have hsum_eq : (∑ x ∈ Finset.range m, g (x + 1) * (idx + (x + 1) + 1)) =
        ∑ x ∈ Finset.range m, g (x + 1) * (idx + 1 + x + 1) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [hsum_eq]
    rcases (by omega : f 0 = 0 ∨ f 0 = 1) with hf0' | hf0'
    · have hg0' : g 0 = 0 := by omega
      simp [hf0', hg0', hih]
    · simp only [hf0', beq_self_eq_true, ite_true, Bool.or_eq_true]
      rcases (by omega : g 0 = 0 ∨ g 0 = 1) with hg0' | hg0'
      · right; simp [hg0', hih]
      · left
        have hle : idx + 1 ≤ ∑ x ∈ Finset.range m, g (x + 1) * (idx + 1 + x + 1) + g 0 * (idx + 0 + 1) := by
          rw [hg0']; omega
        simp only [hle, ite_true]
        have hsub : ∑ x ∈ Finset.range m, g (x + 1) * (idx + 1 + x + 1) + g 0 * (idx + 0 + 1) - (idx + 1) =
            ∑ x ∈ Finset.range m, g (x + 1) * (idx + 1 + x + 1) := by
          rw [hg0']; omega
        rw [hsub]; exact hih

private lemma s3ba3_nbMask_valid {n extra : ℕ} (hn : 0 < n) (arc : Fin n → Fin n → Prop)
    (hasymm : Std.Asymm arc) (hnontriv : ∀ v, ∃ u, arc v u ∨ arc u v)
    (hw : ∀ v, DDMOGConnectedMinimum.weight arc v = 0)
    (hsum : 2 * DDMOGConnectedMinimum.arcCount arc = 3 * n + extra) (v : Fin n) :
    (s3ba3_nbhd arc v).card = s3ba3_popcount n (s3ba3_nbMask arc v) ∧
    ((s3ba3_nbhd arc v).card, s3ba3_nbMask arc v) ∈ s3ba3_validMasksFor n (3 + extra) v.val := by
  classical
  let f : ℕ → ℕ := fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ s3ba3_nbhd arc v then 1 else 0) else 0
  let g : ℕ → ℕ := fun i => if h : i < n then (if arc ⟨i, h⟩ v then 1 else 0) else 0
  have hf : ∀ i, f i ≤ 1 := fun i => by dsimp only [f]; split_ifs <;> omega
  have hg : ∀ i, g i ≤ f i := fun i => by
    dsimp only [f, g]
    split_ifs with h1 h2 h3
    · omega
    · exfalso; exact h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩)
    · omega
    · omega
    · omega
  have hmask_eq : s3ba3_nbMask arc v = ∑ i ∈ Finset.range n, f i * 2 ^ i :=
    s3ba3_nbMask_eq_range arc v
  have hpop : s3ba3_popcount n (s3ba3_nbMask arc v) = (s3ba3_nbhd arc v).card := by
    rw [hmask_eq, s3ba3_popcount_eq n f hf, ← Fin.sum_univ_eq_sum_range f n, Finset.card_eq_sum_ones]
    have hfilt : (∑ u ∈ s3ba3_nbhd arc v, 1) = ∑ u : Fin n, if u ∈ s3ba3_nbhd arc v then 1 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp [s3ba3_nbhd]
    rw [hfilt]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [f, u.isLt]
  refine ⟨hpop.symm, ?_⟩
  have hdeg3 := s3ba3_deg_ge_three arc hasymm hnontriv hw v
  have hdeg_le : (s3ba3_nbhd arc v).card ≤ 3 + extra := by
    have htot := s3ba3_sum_deg_eq_two_arcCount arc hasymm
    rw [hsum] at htot
    have hrest : 3 * (n - 1) ≤ ∑ u ∈ Finset.univ.erase v, (s3ba3_nbhd arc u).card := by
      calc 3 * (n - 1) = ∑ _u ∈ Finset.univ.erase v, 3 := by
            simp [Finset.card_erase_of_mem, mul_comm]
        _ ≤ ∑ u ∈ Finset.univ.erase v, (s3ba3_nbhd arc u).card :=
            Finset.sum_le_sum fun u _ => s3ba3_deg_ge_three arc hasymm hnontriv hw u
    have hadd := Finset.add_sum_erase Finset.univ (fun u => (s3ba3_nbhd arc u).card) (Finset.mem_univ v)
    omega
  unfold s3ba3_validMasksFor
  rw [List.mem_map]
  refine ⟨s3ba3_nbMask arc v, ?_, by rw [hpop]⟩
  rw [List.mem_filter]
  refine ⟨s3ba3_genMasks_complete n (3 + extra) (s3ba3_nbMask arc v) (s3ba3_nbMask_lt arc v) (by omega), ?_⟩
  unfold s3ba3_validMask
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hbitv : (s3ba3_nbMask arc v / 2 ^ v.val) % 2 = 0 := by
    rw [s3ba3_nbMask_bit]
    have hnot : v ∉ s3ba3_nbhd arc v := by
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨fun h => hasymm.asymm v v h h, fun h => hasymm.asymm v v h h⟩
    simp [hnot]
  have hlsum : s3ba3_labelSum n 0 (s3ba3_nbMask arc v) =
      2 * ∑ i ∈ Finset.range n, g i * (0 + i + 1) := by
    rw [hmask_eq, s3ba3_labelSum_eq n 0 f hf]
    have hin_eq_out : (∑ u : Fin n, if arc u v then DDMOGConnectedMinimum.label u else 0) =
        (∑ u : Fin n, if arc v u then DDMOGConnectedMinimum.label u else 0) := by
      have := hw v; unfold DDMOGConnectedMinimum.weight at this; omega
    have hnb_int : (∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) =
        2 * (∑ u : Fin n, if arc u v then DDMOGConnectedMinimum.label u else 0) := by
      have h1 : (∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) =
          (∑ u : Fin n, if arc u v then DDMOGConnectedMinimum.label u else 0) +
          (∑ u : Fin n, if arc v u then DDMOGConnectedMinimum.label u else 0) := by
        rw [← Finset.sum_add_distrib]
        trans ∑ u ∈ s3ba3_nbhd arc v,
            ((if arc u v then DDMOGConnectedMinimum.label u else 0) +
             (if arc v u then DDMOGConnectedMinimum.label u else 0))
        · refine Finset.sum_congr rfl fun u hu => ?_
          simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with huv | hvu
          · have hnot : ¬ arc v u := fun h => hasymm.asymm u v huv h
            simp [huv, hnot]
          · have hnot : ¬ arc u v := fun h => hasymm.asymm v u hvu h
            simp [hvu, hnot]
        · refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
          simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
          simp [hu.1, hu.2]
      linarith
    have hL : ((∑ i ∈ Finset.range n, f i * (0 + i + 1) : ℕ) : ℤ) =
        ∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => ((f i * (0 + i + 1) : ℕ) : ℤ)) n]
      have hfilt : (∑ u ∈ s3ba3_nbhd arc v, DDMOGConnectedMinimum.label u) =
          ∑ u : Fin n, if u ∈ s3ba3_nbhd arc v then DDMOGConnectedMinimum.label u else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp [s3ba3_nbhd]
      rw [hfilt]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [f, DDMOGConnectedMinimum.label]
      simp only [u.isLt, dite_true]
      split_ifs <;> simp
    have hR : ((∑ i ∈ Finset.range n, g i * (0 + i + 1) : ℕ) : ℤ) =
        ∑ u : Fin n, if arc u v then DDMOGConnectedMinimum.label u else 0 := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => ((g i * (0 + i + 1) : ℕ) : ℤ)) n]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [g, DDMOGConnectedMinimum.label]
      simp only [u.isLt, dite_true]
      split_ifs <;> simp
    omega
  refine ⟨⟨⟨⟨by omega, by omega⟩, hbitv⟩, by omega⟩, ?_⟩
  rw [hlsum, Nat.mul_div_cancel_left _ (by omega : 0 < 2), hmask_eq]
  exact s3ba3_subsetSum_complete n 0 f g hf hg

private lemma s3ba3_checkAll_sound {n extra : ℕ} (hn : 0 < n) (skip : List (List ℕ))
    (hchk : s3ba3_checkAll n extra skip = true)
    (arc : Fin n → Fin n → Prop) (h : DDMOGConnectedMinimum.ConnectedNontrivialDDMOG arc)
    (hsum : 2 * DDMOGConnectedMinimum.arcCount arc = 3 * n + extra) :
    (List.ofFn fun v : Fin n => s3ba3_nbMask arc v) ∈ skip := by
  classical
  rcases h with ⟨hasymm, hnontriv, _, magic, hmagic⟩
  have hm0 := s3ba3_magic_eq_zero hn arc magic hmagic
  subst hm0
  let cand := (List.range n).map (s3ba3_validMasksFor n (3 + extra))
  let allMasks : List ℕ := List.ofFn fun v : Fin n => s3ba3_nbMask arc v
  have hbt_gen : ∀ rem : ℕ, rem ≤ n →
      ∀ exLeft : ℕ,
      exLeft = ∑ u ∈ (Finset.univ.filter fun u : Fin n => n - rem ≤ u.val), ((s3ba3_nbhd arc u).card - 3) →
      s3ba3_bt n cand skip rem exLeft (allMasks.take (n - rem)) = true →
      skip.contains allMasks = true := by
    intro rem
    induction rem with
    | zero =>
      intro _ exLeft hex hbt
      have hex0 : exLeft = 0 := by
        rw [hex]
        refine Finset.sum_eq_zero fun u hu => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        omega
      simp only [s3ba3_bt, hex0, beq_self_eq_true, ite_true, Nat.sub_zero] at hbt
      have htake : allMasks.take n = allMasks := List.take_of_length_le (by simp [allMasks])
      rw [htake] at hbt
      exact hbt
    | succ r ih =>
      intro hr exLeft hex hbt
      let v : Fin n := ⟨n - (r + 1), by omega⟩
      have hv_val : v.val = n - (r + 1) := rfl
      simp only [s3ba3_bt, List.all_eq_true] at hbt
      have hvalid := s3ba3_nbMask_valid hn arc hasymm hnontriv hmagic hsum v
      have hget : cand.getD v.val [] = s3ba3_validMasksFor n (3 + extra) v.val := by
        dsimp only [cand]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt]
        rfl
      have hmem_opts : ((s3ba3_nbhd arc v).card, s3ba3_nbMask arc v) ∈ cand.getD (n - (r + 1)) [] := by
        rw [← hv_val, hget]; exact hvalid.2
      have hstep := hbt _ hmem_opts
      have hex_le : (s3ba3_nbhd arc v).card - 3 ≤ exLeft := by
        rw [hex]
        refine Finset.single_le_sum (f := fun u : Fin n => (s3ba3_nbhd arc u).card - 3)
          (fun _ _ => Nat.zero_le _) ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_val, le_refl]
      have hcompat : s3ba3_compat v.val (s3ba3_nbMask arc v) (allMasks.take v.val) 0 = true := by
        have hcomp_aux : ∀ (l : List ℕ) (start : ℕ),
            (∀ k (hk : k < l.length), ∃ hlt : start + k < n, l[k] = s3ba3_nbMask arc ⟨start + k, hlt⟩) →
            s3ba3_compat v.val (s3ba3_nbMask arc v) l start = true := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons m rest ihr =>
            intro start hspec
            simp only [s3ba3_compat, Bool.and_eq_true, beq_iff_eq]
            rcases hspec 0 (by simp) with ⟨hlt0, hm0⟩
            refine ⟨?_, ihr (start + 1) fun k hk => ?_⟩
            · simp only [Nat.add_zero, List.getElem_cons_zero] at hm0 hlt0
              rw [hm0, s3ba3_nbMask_bit arc v ⟨start, hlt0⟩, s3ba3_nbMask_bit arc ⟨start, hlt0⟩ v]
              have hsym : (⟨start, hlt0⟩ : Fin n) ∈ s3ba3_nbhd arc v ↔ v ∈ s3ba3_nbhd arc ⟨start, hlt0⟩ := by
                simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and, or_comm]
              simp [hsym]
            · rcases hspec (k + 1) (by simp; omega) with ⟨hlt, heq⟩
              exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using heq⟩
        refine hcomp_aux (allMasks.take v.val) 0 fun k hk => ?_
        have hlen : (allMasks.take v.val).length = v.val := by
          rw [List.length_take]; simp [allMasks]
        rw [hlen] at hk
        refine ⟨by omega, ?_⟩
        rw [List.getElem_take]
        simp [allMasks]
      have hcond : (decide ((s3ba3_nbhd arc v).card - 3 ≤ exLeft) &&
          s3ba3_compat (n - (r + 1)) (s3ba3_nbMask arc v) (allMasks.take (n - (r + 1))) 0) = true := by
        simp [hex_le, ← hv_val, hcompat]
      simp only [hcond, ite_true] at hstep
      have htake_succ : allMasks.take (n - (r + 1)) ++ [s3ba3_nbMask arc v] = allMasks.take (n - r) := by
        have hnr : n - r = n - (r + 1) + 1 := by omega
        rw [hnr, List.take_succ, List.getElem?_ofFn]
        have hlt : n - (r + 1) < n := by omega
        simp [allMasks, v, hv_val, hlt]
      rw [htake_succ] at hstep
      refine ih (by omega) (exLeft - ((s3ba3_nbhd arc v).card - 3)) ?_ hstep
      have hsplit : (Finset.univ.filter fun u : Fin n => n - (r + 1) ≤ u.val) =
          insert v (Finset.univ.filter fun u : Fin n => n - r ≤ u.val) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hv_val]
        omega
      have hv_not : v ∉ (Finset.univ.filter fun u : Fin n => n - r ≤ u.val) := by
        simp [v]; omega
      rw [hex, hsplit, Finset.sum_insert hv_not]
      omega
  have hexStart : extra = ∑ u ∈ (Finset.univ.filter fun u : Fin n => n - n ≤ u.val),
      ((s3ba3_nbhd arc u).card - 3) := by
    have hall : (Finset.univ.filter fun u : Fin n => n - n ≤ u.val) = Finset.univ := by
      ext u; simp
    rw [hall]
    have htot := s3ba3_sum_deg_eq_two_arcCount arc hasymm
    rw [hsum] at htot
    have hge3 : ∀ u : Fin n, 3 ≤ (s3ba3_nbhd arc u).card :=
      fun u => s3ba3_deg_ge_three arc hasymm hnontriv hmagic u
    have hsum_add : (∑ u : Fin n, ((s3ba3_nbhd arc u).card - 3)) + 3 * n =
        ∑ u : Fin n, (s3ba3_nbhd arc u).card := by
      have h3 : 3 * n = ∑ _u : Fin n, 3 := by simp [mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by have := hge3 u; omega
    omega
  have hres := hbt_gen n (le_refl n) extra hexStart (by simpa [s3ba3_checkAll, cand] using hchk)
  exact List.contains_iff_mem.mp hres

private lemma s3ba3_deg3_triple_relation {n : ℕ} (arc : Fin n → Fin n → Prop)
    (hasymm : Std.Asymm arc) (v a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsum : DDMOGConnectedMinimum.label a + DDMOGConnectedMinimum.label b = DDMOGConnectedMinimum.label c)
    (hnb : s3ba3_nbhd arc v = {a, b, c})
    (hw : DDMOGConnectedMinimum.weight arc v = 0) :
    (arc a v ↔ arc b v) ∧ (arc b v ↔ arc v c) := by
  classical
  have hwt : DDMOGConnectedMinimum.weight arc v =
      ∑ u ∈ s3ba3_nbhd arc v,
        (if arc u v then DDMOGConnectedMinimum.label u else -DDMOGConnectedMinimum.label u) := by
    unfold DDMOGConnectedMinimum.weight
    rw [← Finset.sum_sub_distrib]
    trans ∑ u ∈ s3ba3_nbhd arc v,
        ((if arc u v then DDMOGConnectedMinimum.label u else 0) -
         (if arc v u then DDMOGConnectedMinimum.label u else 0))
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hu
      simp [hu.1, hu.2]
    · refine Finset.sum_congr rfl fun u hu => ?_
      simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with huv | hvu
      · have hnot : ¬ arc v u := fun h => hasymm.asymm u v huv h
        simp [huv, hnot]
      · have hnot : ¬ arc u v := fun h => hasymm.asymm v u hvu h
        simp [hvu, hnot]
  rw [hnb, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hwt
  rw [hw] at hwt
  have ha_pos : 0 < DDMOGConnectedMinimum.label a := by unfold DDMOGConnectedMinimum.label; omega
  have hb_pos : 0 < DDMOGConnectedMinimum.label b := by unfold DDMOGConnectedMinimum.label; omega
  have hc_mem : c ∈ s3ba3_nbhd arc v := by rw [hnb]; simp
  simp only [s3ba3_nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
  by_cases ha : arc a v <;> by_cases hb : arc b v <;> by_cases hc : arc c v
  · simp only [ha, hb, hc, ite_true, ite_false] at hwt; omega
  · have hvc : arc v c := hc_mem.resolve_left hc
    simp [ha, hb, hvc]
  · simp only [ha, hb, hc, ite_true, ite_false] at hwt; omega
  · simp only [ha, hb, hc, ite_true, ite_false] at hwt; omega
  · simp only [ha, hb, hc, ite_true, ite_false] at hwt; omega
  · simp only [ha, hb, hc, ite_true, ite_false] at hwt; omega
  · have hnvc : ¬ arc v c := fun h => hasymm.asymm c v hc h
    simp [ha, hb, hnvc]
  · simp only [ha, hb, hc, ite_true, ite_false] at hwt; omega

private lemma s3ba3_nbhd_eq_of_mask {n : ℕ} (arc : Fin n → Fin n → Prop) (v : Fin n)
    (m : ℕ) (S : Finset (Fin n)) (hm : s3ba3_nbMask arc v = m)
    (hS : ∀ u : Fin n, u ∈ S ↔ (m / 2 ^ u.val) % 2 = 1) :
    s3ba3_nbhd arc v = S := by
  ext u
  rw [hS u]
  have hb := s3ba3_nbMask_bit arc v u
  rw [hm] at hb
  split_ifs at hb with hin
  · exact ⟨fun _ => hb, fun _ => hin⟩
  · exact ⟨fun h => absurd h hin, fun h => by omega⟩

private lemma s3ba3_no_9_14 (arc : Fin 9 → Fin 9 → Prop)
    (h : DDMOGConnectedMinimum.ConnectedNontrivialDDMOG arc)
    (hm : DDMOGConnectedMinimum.arcCount arc = 14) : False := by
  classical
  have hmem := s3ba3_checkAll_sound (by omega : 0 < 9) [[148, 280, 97, 162, 387, 76, 292, 25, 82]]
    s3ba3_check_9_14 arc h (by omega)
  rw [List.mem_singleton] at hmem
  rcases h with ⟨hasymm, _, _, magic, hmagic⟩
  have hm0 := s3ba3_magic_eq_zero (by omega) arc magic hmagic
  subst hm0
  have hmask_at : ∀ (v : Fin 9) (val : ℕ),
      ([148, 280, 97, 162, 387, 76, 292, 25, 82] : List ℕ)[v.val] = val →
      s3ba3_nbMask arc v = val := by
    intro v val hval
    have h1 := congr_arg (fun l => l.getD v.val 0) hmem
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, v.isLt, dite_true,
      Option.getD_some] at h1
    rw [h1]
    simp [hval]
  have hm2 : s3ba3_nbMask arc (2 : Fin 9) = 97 := hmask_at (2 : Fin 9) 97 rfl
  have hm5 : s3ba3_nbMask arc (5 : Fin 9) = 76 := hmask_at (5 : Fin 9) 76 rfl
  have hm6 : s3ba3_nbMask arc (6 : Fin 9) = 292 := hmask_at (6 : Fin 9) 292 rfl
  have hnb2 : s3ba3_nbhd arc (2 : Fin 9) = {(0 : Fin 9), (5 : Fin 9), (6 : Fin 9)} :=
    s3ba3_nbhd_eq_of_mask arc (2 : Fin 9) 97 _ hm2 (by decide)
  have hnb5 : s3ba3_nbhd arc (5 : Fin 9) = {(3 : Fin 9), (2 : Fin 9), (6 : Fin 9)} :=
    s3ba3_nbhd_eq_of_mask arc (5 : Fin 9) 76 _ hm5 (by decide)
  have hnb6 : s3ba3_nbhd arc (6 : Fin 9) = {(2 : Fin 9), (5 : Fin 9), (8 : Fin 9)} :=
    s3ba3_nbhd_eq_of_mask arc (6 : Fin 9) 292 _ hm6 (by decide)
  have htri2 := (s3ba3_deg3_triple_relation arc hasymm (2 : Fin 9) (0 : Fin 9) (5 : Fin 9) (6 : Fin 9)
    (by decide) (by decide) (by decide) (by decide) hnb2 (hmagic (2 : Fin 9))).2
  have htri5 := (s3ba3_deg3_triple_relation arc hasymm (5 : Fin 9) (3 : Fin 9) (2 : Fin 9) (6 : Fin 9)
    (by decide) (by decide) (by decide) (by decide) hnb5 (hmagic (5 : Fin 9))).2
  have htri6 := (s3ba3_deg3_triple_relation arc hasymm (6 : Fin 9) (2 : Fin 9) (5 : Fin 9) (8 : Fin 9)
    (by decide) (by decide) (by decide) (by decide) hnb6 (hmagic (6 : Fin 9))).1
  have h25in : arc (2 : Fin 9) (5 : Fin 9) ∨ arc (5 : Fin 9) (2 : Fin 9) := by
    have : (2 : Fin 9) ∈ s3ba3_nbhd arc (5 : Fin 9) := by rw [hnb5]; simp
    simpa [s3ba3_nbhd] using this
  rcases h25in with h25 | h52
  · exact hasymm.asymm _ _ h25 (htri2.mpr (htri6.mpr (htri5.mp h25)))
  · exact hasymm.asymm _ _ h52 (htri5.mpr (htri6.mp (htri2.mp h52)))

private lemma s3ba3_paperMS_lower_bound {n m : ℕ} (hn : 0 < n)
    (hm : m ∈ DDMOGConnectedMinimum.connectedArcCounts n) :
    ∃ baseline, DDMOGConnectedMinimum.paperMS n = some baseline ∧ baseline ≤ m := by
  rcases hm with ⟨arc, hdd, harc⟩
  by_cases hn4 : n ≤ 4
  · exact absurd hdd (fun h => s3ba3_no_ddmog_le_four hn hn4 arc h)
  have hge := s3ba3_two_arcCount_ge_three_n hn arc hdd
  rw [harc] at hge
  match n, hn, hn4, arc, hdd, harc, hge with
  | 5, _, _, _, _, _, hge =>
    exact ⟨8, rfl, by omega⟩
  | 6, _, _, arc, hdd, harc, hge =>
    refine ⟨11, rfl, ?_⟩
    have hne9 : m ≠ 9 := by
      rw [← harc]; exact s3ba3_no_three_regular_mod4_eq2 (by decide) arc hdd
    have hne10 : m ≠ 10 := by
      intro h10
      have := s3ba3_checkAll_sound (by omega : 0 < 6) [] s3ba3_check_6_10 arc hdd (by omega)
      simp at this
    omega
  | 7, _, _, arc, hdd, harc, hge =>
    refine ⟨12, rfl, ?_⟩
    have hne11 : m ≠ 11 := by
      intro h11
      have := s3ba3_checkAll_sound (by omega : 0 < 7) [] s3ba3_check_7_11 arc hdd (by omega)
      simp at this
    omega
  | 8, _, _, arc, hdd, harc, hge =>
    refine ⟨13, rfl, ?_⟩
    have hne12 : m ≠ 12 := by
      intro h12
      have := s3ba3_checkAll_sound (by omega : 0 < 8) [] s3ba3_check_8_12 arc hdd (by omega)
      simp at this
    omega
  | 9, _, _, arc, hdd, harc, hge =>
    refine ⟨15, rfl, ?_⟩
    have hne14 : m ≠ 14 := by
      intro h14
      exact s3ba3_no_9_14 arc hdd (harc.trans h14)
    omega
  | n + 10, _, _, arc, hdd, harc, hge =>
    refine ⟨if (n + 10) % 4 = 2 then 3 * (n + 10) / 2 + 1 else (3 * (n + 10) + 1) / 2, rfl, ?_⟩
    split_ifs with hmod
    · have hne : m ≠ 3 * (n + 10) / 2 := by
        rw [← harc]; exact s3ba3_no_three_regular_mod4_eq2 hmod arc hdd
      omega
    · omega


theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  by_cases hn1 : n ≤ 1
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hemp : DDMOGConnectedMinimum.connectedArcCounts 1 = ∅ := by
      ext m
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨arc, hdd, _⟩
      exact s3ba3_no_ddmog_le_four (by omega) (by omega) arc hdd
    have hprop : DDMOGConnectedMinimum.proposedMinimum 1 = none := by
      simp [DDMOGConnectedMinimum.proposedMinimum]
    refine ⟨by simp [hprop, hemp], fun m => by simp [hprop, hemp, IsLeast], fun m hm => by simp [hprop] at hm⟩
  · have hn2 : 2 ≤ n := by omega
    have hprop_def : DDMOGConnectedMinimum.proposedMinimum n =
        (List.range (n.choose 2 + 1)).find? fun m =>
          decide (0 < DDMOGConnectedMinimum.connectedCoefficient n m) := by
      simp [DDMOGConnectedMinimum.proposedMinimum, hn1]
    have hle_choose : ∀ m ∈ DDMOGConnectedMinimum.connectedArcCounts n, m < n.choose 2 + 1 := by
      rintro m ⟨arc, ⟨hasymm, _⟩, rfl⟩
      have := s3ba3_arcCount_le_choose_two arc hasymm
      omega
    have h1 : DDMOGConnectedMinimum.proposedMinimum n = none ↔
        DDMOGConnectedMinimum.connectedArcCounts n = ∅ := by
      rw [hprop_def, List.find?_eq_none]
      simp only [List.mem_range, decide_eq_true_eq, s3ba3_coeff_pos_iff hn2]
      constructor
      · intro h
        ext m
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hm
        exact h m (hle_choose m hm) hm
      · intro hemp m _ hm
        rw [hemp] at hm
        exact hm
    have h2 : ∀ m, DDMOGConnectedMinimum.proposedMinimum n = some m ↔
        IsLeast (DDMOGConnectedMinimum.connectedArcCounts n) m := by
      intro m
      rw [hprop_def, List.find?_eq_some_iff_append]
      simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, s3ba3_coeff_pos_iff hn2]
      constructor
      · rintro ⟨hm, xs, ys, hrange, hnot⟩
        refine ⟨hm, fun k hk => ?_⟩
        by_contra hlt
        have hkm : k < m := by omega
        have hk_mem : k ∈ xs ++ m :: ys := by
          rw [← hrange, List.mem_range]; exact hle_choose k hk
        have hk_xs : k ∈ xs := by
          have hsorted : (xs ++ m :: ys).Pairwise (· < ·) := hrange ▸ List.pairwise_lt_range
          rw [List.pairwise_append] at hsorted
          rcases List.mem_append.mp hk_mem with h | h
          · exact h
          · rcases List.mem_cons.mp h with rfl | hys
            · omega
            · have hmy : m < k := (List.pairwise_cons.mp hsorted.2.1).1 k hys
              omega
        exact hnot k hk_xs hk
      · rintro ⟨hm, hleast⟩
        refine ⟨hm, List.range m, (List.range (n.choose 2 + 1)).drop (m + 1), ?_, ?_⟩
        · have hmlt : m < n.choose 2 + 1 := hle_choose m hm
          have hsplit := List.take_append_drop m (List.range (n.choose 2 + 1))
          have htake : (List.range (n.choose 2 + 1)).take m = List.range m := by
            rw [List.take_range]; simp [le_of_lt hmlt]
          have hdrop : (List.range (n.choose 2 + 1)).drop m =
              m :: (List.range (n.choose 2 + 1)).drop (m + 1) := by
            rw [← List.cons_getElem_drop_succ (h := by simp [hmlt])]
            simp
          rw [← htake, ← hdrop, hsplit]
        · intro k hk hkc
          rw [List.mem_range] at hk
          have := hleast hkc
          omega
    refine ⟨h1, h2, fun m hm => ?_⟩
    have hleast := (h2 m).mp hm
    rcases s3ba3_paperMS_lower_bound hn hleast.1 with ⟨baseline, hms, hble⟩
    refine ⟨baseline, hms, ?_⟩
    have hnonneg : 0 ≤ DDMOGConnectedMinimum.connectedCoefficient n baseline := by
      rw [s3ba3_connectedCoefficient_eq_card hn]; exact Nat.cast_nonneg _
    constructor
    · intro hne
      have hblt : baseline < m := by omega
      by_contra hnz
      have hpos : 0 < DDMOGConnectedMinimum.connectedCoefficient n baseline := by omega
      have hbin : baseline ∈ DDMOGConnectedMinimum.connectedArcCounts n :=
        (s3ba3_coeff_pos_iff hn2).mp hpos
      have := hleast.2 hbin
      omega
    · intro hz heq
      subst heq
      have hpos : 0 < DDMOGConnectedMinimum.connectedCoefficient n m :=
        (s3ba3_coeff_pos_iff hn2).mpr hleast.1
      omega
