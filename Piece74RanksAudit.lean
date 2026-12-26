module

public import Layout74Audit
public import Section74SampledDescriptorAudit
public import NestedSampleOrderAudit

namespace BaselineAudit
open UDG.Ram

section logic
variable {n : ℕ}

@[expose] public def rankPrefix (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (t : ℕ) :
    List (Fin n) :=
  (((List.finRange n).take t).map order.symm).filter (· ∈ ground)

@[expose] public def restrictOrder (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    List (Fin n) :=
  rankPrefix order ground n

@[expose] public def localRank (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (x : Fin n) : ℕ :=
  (rankPrefix order ground (order x).val).length

@[expose] public def orderWords (order : Fin n ≃ Fin n) : List ℕ :=
  (List.finRange n).map (fun r ↦ (order.symm r).val)

private theorem mem_take_finRange {t : ℕ} (r : Fin n) :
    r ∈ (List.finRange n).take t ↔ r.val < t := by
  simp only [List.mem_take_iff_getElem, List.getElem_finRange, List.length_finRange]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [Fin.cast_mk]
    omega
  · intro h
    exact ⟨r.val, by omega, by simp⟩

public theorem rankPrefix_zero (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    rankPrefix order ground 0 = [] := by
  simp [rankPrefix]

public theorem rankPrefix_succ (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {t : ℕ}
    (ht : t < n) :
    rankPrefix order ground (t + 1) = rankPrefix order ground t ++
      (if order.symm ⟨t, ht⟩ ∈ ground then [order.symm ⟨t, ht⟩] else []) := by
  have take : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one]
    simp [ht]
  unfold rankPrefix
  rw [take, List.map_append, List.filter_append]
  congr 1
  by_cases h : order.symm ⟨t, ht⟩ ∈ ground <;> simp [h]

public theorem rankPrefix_length_succ (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {t : ℕ}
    (ht : t < n) :
    (rankPrefix order ground (t + 1)).length = (rankPrefix order ground t).length +
      (if order.symm ⟨t, ht⟩ ∈ ground then 1 else 0) := by
  rw [rankPrefix_succ order ground ht]
  by_cases h : order.symm ⟨t, ht⟩ ∈ ground <;> simp [h]

public theorem mem_rankPrefix (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (t : ℕ)
    (x : Fin n) : x ∈ rankPrefix order ground t ↔ x ∈ ground ∧ (order x).val < t := by
  unfold rankPrefix
  simp only [List.mem_filter, List.mem_map, mem_take_finRange, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hg⟩
    exact ⟨hg, by simpa using hr⟩
  · rintro ⟨hg, hr⟩
    exact ⟨⟨order x, hr, by simp⟩, hg⟩

public theorem rankPrefix_sorted (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (t : ℕ) :
    (rankPrefix order ground t).Pairwise (fun x y ↦ order x < order y) := by
  induction t with
  | zero => simp [rankPrefix_zero]
  | succ t ih =>
    by_cases ht : t < n
    · rw [rankPrefix_succ order ground ht]
      refine List.pairwise_append.mpr ⟨ih, ?_, ?_⟩
      · split_ifs <;> simp
      · intro x hx y hy
        have hy' : y = order.symm ⟨t, ht⟩ := by
          split_ifs at hy <;> simp_all
        have := ((mem_rankPrefix order ground t x).mp hx).2
        subst hy'
        rw [Equiv.apply_symm_apply, Fin.lt_def]
        exact this
    · have same : ∀ s, n ≤ s → rankPrefix order ground s = rankPrefix order ground n := by
        intro s hs
        unfold rankPrefix
        rw [List.take_of_length_le (by simpa using hs),
          List.take_of_length_le (by simp)]
      rw [same (t + 1) (by omega)]
      rw [same t (by omega)] at ih
      exact ih

public theorem rankPrefix_length_eq_card (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (t : ℕ) :
    (rankPrefix order ground t).length = (ground.filter (fun y ↦ (order y).val < t)).card := by
  have nodup : (rankPrefix order ground t).Nodup :=
    (rankPrefix_sorted order ground t).imp (fun h ↦ fun eq ↦ by subst eq; exact lt_irrefl _ h)
  rw [← List.toFinset_card_of_nodup nodup]
  congr 1
  ext x
  simp [mem_rankPrefix]

public theorem localRank_eq_card (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (x : Fin n) :
    localRank order ground x = (ground.filter (fun y ↦ order y < order x)).card := by
  unfold localRank
  rw [rankPrefix_length_eq_card]
  rfl

public theorem mem_restrictOrder (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (x : Fin n) :
    x ∈ restrictOrder order ground ↔ x ∈ ground := by
  unfold restrictOrder
  rw [mem_rankPrefix]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (order x).isLt⟩⟩

public theorem restrictOrder_length (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    (restrictOrder order ground).length = ground.card := by
  unfold restrictOrder
  rw [rankPrefix_length_eq_card]
  congr 1
  exact Finset.filter_true_of_mem (fun y _ ↦ (order y).isLt)

public theorem restrictOrder_eq_filter (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    restrictOrder order ground = ((List.finRange n).map order.symm).filter (· ∈ ground) := by
  unfold restrictOrder rankPrefix
  rw [List.take_of_length_le (by simp)]

public theorem restrictOrder_sorted (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    (restrictOrder order ground).Pairwise (fun x y ↦ order x < order y) :=
  rankPrefix_sorted order ground n

public theorem rankPrefix_prefix (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {s t : ℕ}
    (h : s ≤ t) : rankPrefix order ground s <+: rankPrefix order ground t := by
  unfold rankPrefix
  exact ((List.take_prefix_take_left h).map _).filter _

public theorem restrictOrder_getElem?_localRank (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    {x : Fin n} (hx : x ∈ ground) :
    (restrictOrder order ground)[localRank order ground x]? = some x := by
  have succ := rankPrefix_succ order ground (order x).isLt
  simp only [Fin.eta, Equiv.symm_apply_apply, hx, ite_true] at succ
  have pre := rankPrefix_prefix order ground (s := (order x).val + 1) (t := n) (order x).isLt
  rw [succ] at pre
  obtain ⟨rest, eq⟩ := pre
  unfold restrictOrder localRank
  rw [← eq]
  simp

public theorem rankPrefix_length_le (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (t : ℕ) :
    (rankPrefix order ground t).length ≤ n := by
  rw [rankPrefix_length_eq_card]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

public theorem localRank_lt_card (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ ground) : localRank order ground x < ground.card := by
  have h := restrictOrder_getElem?_localRank order ground hx
  rw [← restrictOrder_length order ground]
  exact (List.getElem?_eq_some_iff.mp h).1

@[expose] public def restrictAt (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (j : Fin ground.card) : Fin n :=
  (restrictOrder order ground)[j.val]'(by rw [restrictOrder_length]; exact j.isLt)

public theorem restrictAt_mem (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (j : Fin ground.card) : restrictAt order ground j ∈ ground :=
  (mem_restrictOrder order ground _).mp (List.getElem_mem _)

public theorem restrictAt_strictMono (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    StrictMono (fun j ↦ order (restrictAt order ground j)) := by
  intro a b hab
  exact List.pairwise_iff_getElem.mp (restrictOrder_sorted order ground) a.val b.val _ _ hab

public theorem localRank_restrictAt (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (j : Fin ground.card) : localRank order ground (restrictAt order ground j) = j.val := by
  have mem := restrictAt_mem order ground j
  have h := restrictOrder_getElem?_localRank order ground mem
  have nodup : (restrictOrder order ground).Nodup :=
    (restrictOrder_sorted order ground).imp (fun h ↦ fun eq ↦ by subst eq; exact lt_irrefl _ h)
  have lt := localRank_lt_card order ground mem
  rw [← restrictOrder_length order ground] at lt
  have jl : j.val < (restrictOrder order ground).length := by
    rw [restrictOrder_length]; exact j.isLt
  have e1 : (restrictOrder order ground)[localRank order ground (restrictAt order ground j)]'lt =
      restrictAt order ground j :=
    Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans h)
  have e2 : (restrictOrder order ground)[j.val]'jl = restrictAt order ground j := rfl
  exact (List.Nodup.getElem_inj_iff nodup).mp (e1.trans e2.symm)

public theorem restrictAt_localRank (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    {x : Fin n} (hx : x ∈ ground) :
    restrictAt order ground ⟨localRank order ground x, localRank_lt_card order ground hx⟩ = x := by
  have h := restrictOrder_getElem?_localRank order ground hx
  simp only [restrictAt]
  exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans h)

public theorem restrictOrder_respects {m : ℕ} (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (respects : Respects sample (fun i r ↦ row i (order.symm r))) :
    Respects sample (fun i j ↦ row i (restrictAt order ground j)) := by
  have h := respects_columnRestriction sample (fun i r ↦ row i (order.symm r))
    (restrictAt_strictMono order ground).monotone respects
  simpa using h

@[expose] public def localEquiv (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    Fin ground.card ≃ {x // x ∈ ground} where
  toFun j := ⟨restrictAt order ground j, restrictAt_mem order ground j⟩
  invFun x := ⟨localRank order ground x.1, localRank_lt_card order ground x.2⟩
  left_inv j := Fin.ext (localRank_restrictAt order ground j)
  right_inv x := Subtype.ext (restrictAt_localRank order ground x.2)

@[expose] public def transferOrder (source target : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    Fin ground.card ≃ Fin ground.card :=
  (localEquiv source ground).trans (localEquiv target ground).symm

public theorem restrictAt_transferOrder_symm (source target : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (r : Fin ground.card) :
    restrictAt source ground ((transferOrder source target ground).symm r) =
      restrictAt target ground r := by
  have h := congrArg Subtype.val
    ((localEquiv source ground).apply_symm_apply (localEquiv target ground r))
  simpa [transferOrder, localEquiv] using h

public theorem map_finRange_restrictAt (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    (List.finRange ground.card).map (restrictAt order ground) = restrictOrder order ground := by
  apply List.ext_getElem
  · simp [restrictOrder_length]
  · intro i _ _
    simp [restrictAt]

public theorem rankedSignatureKeys_transferOrder (source target : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (label : Fin n → ℕ) :
    rankedSignatureKeys (label ∘ restrictAt source ground) (transferOrder source target ground) =
      (restrictOrder target ground).map label := by
  unfold rankedSignatureKeys
  rw [← map_finRange_restrictAt target ground, List.map_map]
  congr 1
  funext r
  simp [restrictAt_transferOrder_symm]

public theorem rankedSignatureKeys_refl (source : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (label : Fin n → ℕ) :
    rankedSignatureKeys (label ∘ restrictAt source ground) (Equiv.refl _) =
      (restrictOrder source ground).map label := by
  unfold rankedSignatureKeys
  rw [← map_finRange_restrictAt source ground, List.map_map]
  rfl

public theorem transferOrder_respects {m : ℕ} (source target : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (respects : Respects sample (fun i r ↦ row i (target.symm r))) :
    Respects sample (fun i x ↦
      row i (restrictAt source ground ((transferOrder source target ground).symm x))) := by
  simp only [restrictAt_transferOrder_symm]
  exact restrictOrder_respects target ground sample row respects

end logic

@[expose] public def piece74RanksBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 6))
  (.seq (bumpCell (C + 7) (C + 4) (C + 6) 1)
  (.seq (derefWordCell (C + 7) 0 (C + 7))
  (.seq (storeWordDeref (C + 6) (C + 2) 0)
  (.seq (bumpCell (C + 8) (C + 5) (C + 6) 1)
  (.seq (storeWordDeref (C + 3) (C + 8) 0)
  (.seq (bumpCell (C + 2) (C + 2) (C + 7) 1)
  (.seq (bumpCell (C + 3) (C + 3) (C + 7) 1)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1)))))))))

@[expose] public def piece74Ranks (C : ℕ) : Stmt :=
  .seq (subCells (C + 3) (C + 2) (C + 2)) (whileCell C (piece74RanksBody C))

public theorem piece74Ranks_spec {w n C ordBase outBase memBase rankBase : ℕ} {m : Mem w}
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (ordAbove : C + 9 ≤ ordBase) (ordBelow : ordBase + n ≤ outBase)
    (memAbove : C + 9 ≤ memBase) (memBelow : memBase + n ≤ outBase)
    (outBelow : outBase + (n + 1) ≤ rankBase) (fits : rankBase + n < 2 ^ w)
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w n)))
    (ordCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w ordBase)))
    (outCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w outBase)))
    (memCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w memBase)))
    (rankCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w rankBase)))
    (ordWords : PositionWords ordBase (orderWords order) m)
    (memWords : ∀ x : Fin n, m (BitVec.ofNat w (memBase + x.val)) =
      some (.word (BitVec.ofNat w (if x ∈ ground then 1 else 0)))) :
    MemSpec (piece74Ranks C) m fun k m' ↦
      PositionWords outBase ((restrictOrder order ground).map Fin.val) m' ∧
      (∀ x : Fin n, m' (BitVec.ofNat w (rankBase + x.val)) =
        some (.word (BitVec.ofNat w (localRank order ground x)))) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w ground.card)) ∧
      Keeps (C + 9) outBase (rankBase + n) m m' ∧ Same 0 C m m' ∧ k ≤ 76 * n + 10 := by
  unfold piece74Ranks
  mstep subCells_spec outCell outCell
  refine MemSpec.mono (MemSpec.countdown_const (c := 72)
    (fun i m' ↦ i ≤ n ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (ordBase + (n - i)))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w
        (outBase + (rankPrefix order ground (n - i)).length))) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w
        (rankPrefix order ground (n - i)).length)) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w memBase)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w rankBase)) ∧
      (∀ j (y : Fin n), (rankPrefix order ground (n - i))[j]? = some y →
        m' (BitVec.ofNat w (outBase + j)) = some (.word (BitVec.ofNat w y.val))) ∧
      (∀ y : Fin n, (order y).val < n - i → m' (BitVec.ofNat w (rankBase + y.val)) =
        some (.word (BitVec.ofNat w (localRank order ground y)))) ∧
      Keeps (C + 9) outBase (rankBase + n) m m' ∧ Same 0 C m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, hq, hcnt, hmb, hrb, done, ranks, f, same⟩

    have ht : n - (i + 1) < n := by omega
    set t := n - (i + 1) with tdef
    set x : Fin n := order.symm ⟨t, ht⟩ with xdef
    set len := (rankPrefix order ground t).length with lendef
    have lenLe : len ≤ n := rankPrefix_length_le order ground t
    obtain ⟨b, hb⟩ : ∃ b, b = (if x ∈ ground then 1 else 0) := ⟨_, rfl⟩
    have bLe : b ≤ 1 := by rw [hb]; split_ifs <;> omega
    have xLt := x.isLt
    have ordRead : m₁ (BitVec.ofNat w (ordBase + t + 0)) =
        some (.word (BitVec.ofNat w x.val)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
      have := ordWords t (by simp [orderWords]; omega)
      simpa [orderWords] using this
    have memRead : m₁ (BitVec.ofNat w (memBase + x.val)) =
        some (.word (BitVec.ofNat w b)) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega)), hb]
      exact memWords x
    have nextLen : (rankPrefix order ground (n - i)).length = len + b := by
      rw [show n - i = t + 1 by omega, rankPrefix_length_succ order ground ht, hb]
    unfold piece74RanksBody
    mstep derefWordCell_spec hp ordRead
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (v := BitVec.ofNat w b) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, ?_, ?_, by cell_read, by cell_read,
      ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show ordBase + t + 1 = ordBase + (n - i) by omega]
    · rw [nextLen, show outBase + (len + b) = outBase + len + b by omega]
      cell_read
    · rw [nextLen]
      cell_read
    · intro j y hy
      rw [show n - i = t + 1 by omega, rankPrefix_succ order ground ht] at hy
      by_cases hj : j < len
      · rw [List.getElem?_append_left hj] at hy
        have := done j y hy
        cell_read
      · rw [List.getElem?_append_right (by omega)] at hy
        by_cases hx : x ∈ ground
        · simp only [← xdef, hx, ite_true] at hy
          have jl : j = len := by
            have := (List.getElem?_eq_some_iff.mp hy).1
            simp at this
            omega
          have yx : y = x := by
            obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp hy
            simpa using e.symm
          rw [jl, yx]
          cell_read
        · simp [← xdef, hx] at hy
    · intro y hy
      by_cases hyt : (order y).val < t
      · have := ranks y hyt
        have ne : y.val ≠ x.val := by
          intro e
          have yx : y = x := Fin.ext e
          rw [yx, xdef, Equiv.apply_symm_apply] at hyt
          simp at hyt
        cell_read
      · have yx : y = x := by
          have oy : order y = ⟨t, ht⟩ := Fin.ext (by simp only; omega)
          rw [xdef, ← oy, Equiv.symm_apply_apply]
        have lr : localRank order ground x = len := by
          simp only [localRank, xdef, Equiv.apply_symm_apply, lendef]
        rw [yx, lr]
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
  · simp only [Nat.sub_self, rankPrefix_zero, List.length_nil, Nat.add_zero]
    refine ⟨le_rfl, by cell_read, by cell_read, by cell_read, by cell_read [Nat.sub_self],
      by cell_read, by cell_read, by simp, fun y hy ↦ by omega, ?_, ?_⟩
    · exact Keeps.update (Keeps.refl _ _ _ m) (by omega) (Or.inl (by omega))
    · exact Same.update (Same.refl _ _ m) (by omega) (Or.inr (by omega))
  · rintro k m' ⟨⟨-, -, -, -, hcnt, -, -, done, ranks, f, same⟩, hk⟩
    simp only [Nat.sub_zero] at hcnt done ranks
    have total : (rankPrefix order ground n).length = ground.card :=
      restrictOrder_length order ground
    refine ⟨?_, fun x ↦ ranks x (order x).isLt, by rw [← total]; exact hcnt, f, same, by omega⟩
    intro j hj
    have hj' : j < (rankPrefix order ground n).length := by simpa [restrictOrder] using hj
    have := done j _ (List.getElem?_eq_getElem hj')
    simpa [restrictOrder] using this

public theorem piece74Ranks_piece_spec {n a o : ℕ} {m : Mem (wordWidth 96 n)}
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (viewsFit : a + n ≤ seg n) (pieceFit : o + 3 * n + 1 < seg n)
    (countCell : m (BitVec.ofNat _ low74Control) = some (.word (BitVec.ofNat _ n)))
    (ordCell : m (BitVec.ofNat _ (low74Control + 1)) =
      some (.word (BitVec.ofNat _ (regionBase n .views + a))))
    (outCell : m (BitVec.ofNat _ (low74Control + 2)) =
      some (.word (BitVec.ofNat _ (regionBase n .piece + o + n))))
    (memCell : m (BitVec.ofNat _ (low74Control + 4)) =
      some (.word (BitVec.ofNat _ (regionBase n .piece + o))))
    (rankCell : m (BitVec.ofNat _ (low74Control + 5)) =
      some (.word (BitVec.ofNat _ (regionBase n .piece + o + n + (n + 1)))))
    (ordWords : PositionWords (regionBase n .views + a) (orderWords order) m)
    (memWords : ∀ x : Fin n, m (BitVec.ofNat _ (regionBase n .piece + o + x.val)) =
      some (.word (BitVec.ofNat _ (if x ∈ ground then 1 else 0)))) :
    MemSpec (piece74Ranks low74Control) m fun k m' ↦
      PositionWords (regionBase n .piece + o + n) ((restrictOrder order ground).map Fin.val) m' ∧
      (∀ x : Fin n, m' (BitVec.ofNat _ (regionBase n .piece + o + n + (n + 1) + x.val)) =
        some (.word (BitVec.ofNat _ (localRank order ground x)))) ∧
      m' (BitVec.ofNat _ (low74Control + 3)) = some (.word (BitVec.ofNat _ ground.card)) ∧
      Keeps (low74Control + 9) (regionBase n .piece + o + n)
        (regionBase n .piece + (o + 3 * n + 1)) m m' ∧
      Same 0 low74Control m m' ∧ k ≤ 76 * n + 10 := by
  have low := low_le_seg n
  have zero : regionBase n .lowStack = 0 := by simp [regionBase, segBase, Region74.index]
  have views : regionBase n .lowStack + seg n ≤ regionBase n .views :=
    regionBase_le (by decide)
  have piece : regionBase n .views + seg n ≤ regionBase n .piece :=
    regionBase_le (by decide)
  have top := regionBase_add_lt (n := n) .piece pieceFit
  have ctrl : low74Control + 9 ≤ 256 := by decide
  refine MemSpec.mono (piece74Ranks_spec order ground (by omega) (by omega) (by omega)
    (by omega) le_rfl (by omega) countCell ordCell outCell memCell rankCell ordWords memWords) ?_
  rintro k m' ⟨out, ranks, card, f, same, cost⟩
  refine ⟨out, ranks, card, f.mono le_rfl le_rfl (by omega), same, cost⟩

#print axioms mem_take_finRange
#print axioms rankPrefix_zero
#print axioms rankPrefix_succ
#print axioms rankPrefix_length_succ
#print axioms mem_rankPrefix
#print axioms rankPrefix_sorted
#print axioms rankPrefix_length_eq_card
#print axioms localRank_eq_card
#print axioms mem_restrictOrder
#print axioms restrictOrder_length
#print axioms restrictOrder_eq_filter
#print axioms restrictOrder_sorted
#print axioms rankPrefix_prefix
#print axioms restrictOrder_getElem?_localRank
#print axioms rankPrefix_length_le
#print axioms localRank_lt_card
#print axioms restrictAt_mem
#print axioms restrictAt_strictMono
#print axioms localRank_restrictAt
#print axioms restrictAt_localRank
#print axioms restrictOrder_respects
#print axioms restrictAt_transferOrder_symm
#print axioms map_finRange_restrictAt
#print axioms rankedSignatureKeys_transferOrder
#print axioms rankedSignatureKeys_refl
#print axioms transferOrder_respects
#print axioms piece74Ranks_spec
#print axioms piece74Ranks_piece_spec

end BaselineAudit
