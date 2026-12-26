module

public import RowList74Audit
public import Cache74RouteAudit

namespace BaselineAudit
open UDG.Ram

private theorem downset_iff_lt_card {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (down : ∀ i j : Fin n, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ (i : ℕ) < (Finset.univ.filter P).card := by
  constructor
  · intro h
    have sub : Finset.Iic i ⊆ Finset.univ.filter P := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact down j i hj h
    have := Finset.card_le_card sub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have sub : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      exact hn (down i j (not_lt.mp hji) hj)
    have := Finset.card_le_card sub
    rw [Fin.card_Iio] at this
    omega

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

private theorem card_filter_member (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j ↦ P (L.member j)).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun j _ ↦ L.member j) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro a _ b _ h
    exact L.member.injective h
  · intro v hv
    exact ⟨L.member.symm v, by simpa using hv, by simp⟩

private theorem card_grpOf_le (g : Fin L.G) :
    (Finset.univ.filter fun v ↦ L.grpOf v ≤ g).card = L.groupStart g + L.groupSize g := by
  unfold groupStart groupSize
  have split : (Finset.univ.filter fun v ↦ L.grpOf v ≤ g) =
      (Finset.univ.filter fun v ↦ L.grpOf v < g) ∪ (Finset.univ.filter fun v ↦ L.grpOf v = g) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq
  have disj : (Finset.univ.filter fun v ↦ L.grpOf v < g) ∩
      (Finset.univ.filter fun v ↦ L.grpOf v = g) = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    rw [h2] at h1
    exact lt_irrefl _ h1
  have u := Finset.card_union_add_card_inter (Finset.univ.filter fun v ↦ L.grpOf v < g)
    (Finset.univ.filter fun v ↦ L.grpOf v = g)
  rw [disj, Finset.card_empty, Nat.add_zero] at u
  rw [split, u]

public theorem groupStart_add_groupSize_le (g : Fin L.G) : L.groupStart g + L.groupSize g ≤ n := by
  rw [← L.card_grpOf_le g]
  exact (Finset.card_le_univ _).trans (by simp)

variable {L}

public theorem Valid.member_grpOf_eq_iff {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    (g : Fin L.G) (i : Fin n) :
    L.grpOf (L.member i) = g ↔ L.groupStart g ≤ i ∧ (i : ℕ) < L.groupStart g + L.groupSize g := by
  have lt := downset_iff_lt_card (P := fun j ↦ L.grpOf (L.member j) < g)
    (fun a b hab hb ↦ lt_of_le_of_lt (h.grp_sorted hab) hb) i
  have le := downset_iff_lt_card (P := fun j ↦ L.grpOf (L.member j) ≤ g)
    (fun a b hab hb ↦ le_trans (h.grp_sorted hab) hb) i
  rw [L.card_filter_member (fun v ↦ L.grpOf v < g)] at lt
  rw [L.card_filter_member (fun v ↦ L.grpOf v ≤ g), L.card_grpOf_le g] at le
  change _ ↔ (i : ℕ) < L.groupStart g at lt
  constructor
  · intro e
    exact ⟨not_lt.mp fun c ↦ (lt_irrefl g) (e ▸ lt.mpr c), le.mp e.le⟩
  · rintro ⟨a, b⟩
    exact le_antisymm (le.mpr b) (not_lt.mp fun c ↦ (not_lt.mpr a) (lt.mp c))

public theorem Valid.pieceOf_member_mono {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ) :
    Monotone (L.pieceOf ∘ L.member) :=
  fun _ _ hab ↦ h.grp_piece _ _ (h.grp_sorted hab)

public theorem Valid.member_pieceOf_eq_iff {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    (p : Fin L.count) (i : Fin n) :
    L.pieceOf (L.member i) = p ↔
      L.pieceStart p ≤ i ∧ (i : ℕ) < L.pieceStart p + (L.piece p).card := by
  have mono := h.pieceOf_member_mono
  have lt := downset_iff_lt_card (P := fun j ↦ L.pieceOf (L.member j) < p)
    (fun a b hab hb ↦ lt_of_le_of_lt (mono hab) hb) i
  have le := downset_iff_lt_card (P := fun j ↦ L.pieceOf (L.member j) ≤ p)
    (fun a b hab hb ↦ le_trans (mono hab) hb) i
  rw [L.card_filter_member (fun v ↦ L.pieceOf v < p)] at lt
  rw [L.card_filter_member (fun v ↦ L.pieceOf v ≤ p)] at le
  have cardLe : (Finset.univ.filter fun v ↦ L.pieceOf v ≤ p).card =
      L.pieceStart p + (L.piece p).card := by
    unfold pieceStart piece
    have split : (Finset.univ.filter fun v ↦ L.pieceOf v ≤ p) =
        (Finset.univ.filter fun v ↦ L.pieceOf v < p) ∪
          (Finset.univ.filter fun v ↦ L.pieceOf v = p) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact le_iff_lt_or_eq
    have disj : (Finset.univ.filter fun v ↦ L.pieceOf v < p) ∩
        (Finset.univ.filter fun v ↦ L.pieceOf v = p) = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro h1 h2
      rw [h2] at h1
      exact lt_irrefl _ h1
    have u := Finset.card_union_add_card_inter (Finset.univ.filter fun v ↦ L.pieceOf v < p)
      (Finset.univ.filter fun v ↦ L.pieceOf v = p)
    rw [disj, Finset.card_empty, Nat.add_zero] at u
    rw [split, u]
  rw [cardLe] at le
  change _ ↔ (i : ℕ) < L.pieceStart p at lt
  constructor
  · intro e
    exact ⟨not_lt.mp fun c ↦ (lt_irrefl p) (e ▸ lt.mpr c), le.mp e.le⟩
  · rintro ⟨a, b⟩
    exact le_antisymm (le.mpr b) (not_lt.mp fun c ↦ (not_lt.mpr a) (lt.mp c))

public theorem Valid.group_in_piece {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    {g : Fin L.G} {p : Fin L.count} (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {t : ℕ}
    (ht : t < L.groupSize g) :
    L.pieceStart p ≤ L.groupStart g + t ∧
      L.groupStart g + t < L.pieceStart p + (L.piece p).card := by
  have fit := L.groupStart_add_groupSize_le g
  have pos : L.groupStart g + t < n := by omega
  have e := (h.member_grpOf_eq_iff g ⟨_, pos⟩).mpr ⟨by simp, by simp; omega⟩
  exact (h.member_pieceOf_eq_iff p ⟨_, pos⟩).mp (hp _ e)

variable (L)

@[expose] public def groupRecordsAt (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) (t : ℕ) :
    List ((ℕ × ℕ) × Fin n) :=
  if h : L.groupStart g + t < n then
    (row (L.member ⟨L.groupStart g + t, h⟩)).map fun r ↦ (r, L.member ⟨L.groupStart g + t, h⟩)
  else []

@[expose] public def groupRecords74 (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × Fin n) :=
  (List.range (L.groupSize g)).flatMap (L.groupRecordsAt g row)

@[expose] public def groupRecordsPrefix (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) (d : ℕ) :
    List ((ℕ × ℕ) × Fin n) :=
  (List.range d).flatMap (L.groupRecordsAt g row)

public theorem groupRecordsPrefix_zero (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) :
    L.groupRecordsPrefix g row 0 = [] := by
  simp [groupRecordsPrefix]

public theorem groupRecordsPrefix_succ (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) (d : ℕ) :
    L.groupRecordsPrefix g row (d + 1) =
      L.groupRecordsPrefix g row d ++ L.groupRecordsAt g row d := by
  simp [groupRecordsPrefix, List.range_succ, List.flatMap_append]

public theorem groupRecordsPrefix_size (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) :
    L.groupRecordsPrefix g row (L.groupSize g) = L.groupRecords74 g row := rfl

public theorem groupRecordsPrefix_length_mono (g : Fin L.G) (row : Fin n → List (ℕ × ℕ))
    {d e : ℕ} (h : d ≤ e) :
    (L.groupRecordsPrefix g row d).length ≤ (L.groupRecordsPrefix g row e).length := by
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih =>
    rw [groupRecordsPrefix_succ, List.length_append]
    omega

public theorem groupRecordsAt_eq (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) {t : ℕ}
    (h : L.groupStart g + t < n) :
    L.groupRecordsAt g row t =
      (row (L.member ⟨L.groupStart g + t, h⟩)).map fun r ↦ (r, L.member ⟨L.groupStart g + t, h⟩) := by
  simp [groupRecordsAt, h]

variable {L} in

public theorem Valid.mem_groupRecords74 {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    (g : Fin L.G) (row : Fin n → List (ℕ × ℕ)) (x : (ℕ × ℕ) × Fin n) :
    x ∈ L.groupRecords74 g row ↔ L.grpOf x.2 = g ∧ x.1 ∈ row x.2 := by
  unfold groupRecords74 groupRecordsAt
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨t, ht, hx⟩
    split at hx
    next pos =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact ⟨(h.member_grpOf_eq_iff g _).mpr ⟨by simp, by simp; omega⟩, hr⟩
    next => simp at hx
  · rintro ⟨hg, hr⟩
    obtain ⟨a, b⟩ := (h.member_grpOf_eq_iff g (L.member.symm x.2)).mp (by simpa using hg)
    refine ⟨(L.member.symm x.2 : ℕ) - L.groupStart g, by omega, ?_⟩
    have pos : L.groupStart g + ((L.member.symm x.2 : ℕ) - L.groupStart g) < n := by
      have := (L.member.symm x.2).isLt
      omega
    simp only [pos, ↓reduceDIte]
    have hv : L.member ⟨L.groupStart g + ((L.member.symm x.2 : ℕ) - L.groupStart g), pos⟩ = x.2 := by
      rw [show (⟨L.groupStart g + ((L.member.symm x.2 : ℕ) - L.groupStart g), pos⟩ : Fin n) =
        L.member.symm x.2 from Fin.ext (by simp; omega)]
      simp
    rw [hv]
    exact List.mem_map.mpr ⟨x.1, hr, rfl⟩

end StaticData74

@[expose] public def recStart74 {n : ℕ} (x : (ℕ × ℕ) × Fin n) : ℕ := x.1.1
@[expose] public def recStop74 {n : ℕ} (x : (ℕ × ℕ) × Fin n) : ℕ := x.1.2
@[expose] public def recCenter74 {n : ℕ} (point : Fin n → ℝ × ℝ) (x : (ℕ × ℕ) × Fin n) :
    ℝ × ℝ :=
  point x.2

public theorem inputCoord_two_mul {n : ℕ} (point : UDG.Spec.Input n) (v : Fin n) :
    inputCoord point (2 * (v : ℕ)) = (point v).1 := by
  unfold inputCoord
  split
  next h =>
    simp only [show 2 * (v : ℕ) % 2 = 0 by omega, ↓reduceIte]
    exact congrArg Prod.fst (congrArg point (Fin.ext (by simp only; omega)))
  next h => exact absurd (by omega) h

public theorem inputCoord_two_mul_add_one {n : ℕ} (point : UDG.Spec.Input n) (v : Fin n) :
    inputCoord point (2 * (v : ℕ) + 1) = (point v).2 := by
  unfold inputCoord
  split
  next h =>
    simp only [show (2 * (v : ℕ) + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
    exact congrArg Prod.snd (congrArg point (Fin.ext (by simp only; omega)))
  next h => exact absurd (by omega) h

macro "qr_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "qr_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

private theorem qrStoreReal_spec {w src ptrSlot p : ℕ} {x : ℝ} {m : Mem w}
    (cell : m (BitVec.ofNat w src) = some (.real x))
    (ptr : m (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (srcFits : src < 2 ^ w := by omega) (ptrFits : ptrSlot < 2 ^ w := by omega) :
    MemSpec (storeRealIndirect src ptrSlot) m (Writes 5 (cellUpdate m p (.real x))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact storeRealIndirect_exec srcFits ptrFits cell ptr

@[expose] public def recRunBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 2))
  (.seq (storeWordDeref (C + 2) (C + 14) 0)
  (.seq (derefWordCell (C + 1) 1 (C + 2))
  (.seq (storeWordDeref (C + 2) (C + 14) 1)
  (.seq (addConstCell (C + 14) (C + 14) 2)
  (.seq (storeRealIndirect (C + 3) (C + 14))
  (.seq (addConstCell (C + 14) (C + 14) 1)
  (.seq (storeRealIndirect (C + 7) (C + 14))
  (.seq (addConstCell (C + 14) (C + 14) 1)
  (.seq (addConstCell (C + 15) (C + 15) 1)
  (.seq (addConstCell (C + 1) (C + 1) 3) (subConstCell C C 1)))))))))))

private theorem recRunBody_spec {w C i s q c lo hi : ℕ} {x y : ℝ} {m : Mem w}
    (ctrl : C + 25 ≤ s) (below : s + 2 < q) (fits : q + 4 < 2 ^ w)
    (cC : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (i + 1))))
    (cS : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (cx : m (BitVec.ofNat w (C + 3)) = some (.real x))
    (cy : m (BitVec.ofNat w (C + 7)) = some (.real y))
    (cQ : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w q)))
    (cN : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w c)))
    (r0 : m (BitVec.ofNat w s) = some (.word (BitVec.ofNat w lo)))
    (r1 : m (BitVec.ofNat w (s + 1)) = some (.word (BitVec.ofNat w hi))) :
    MemSpec (recRunBody C) m fun k m' ↦ k = 74 ∧
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (s + 3))) ∧
      m' (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w (q + 4))) ∧
      m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (c + 1))) ∧
      m' (BitVec.ofNat w q) = some (.word (BitVec.ofNat w lo)) ∧
      m' (BitVec.ofNat w (q + 1)) = some (.word (BitVec.ofNat w hi)) ∧
      m' (BitVec.ofNat w (q + 2)) = some (.real x) ∧
      m' (BitVec.ofNat w (q + 3)) = some (.real y) ∧
      Keeps (C + 25) q (q + 4) m m' ∧ Same 0 C m m' ∧ Same (C + 3) (C + 14) m m' ∧
      Same (C + 16) (C + 25) m m' := by
  unfold recRunBody
  mstep derefWordCell_spec (off := 0) cS (by simpa using r0)
  mstep storeWordDeref_spec (off := 0) (p := q) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (p := s) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 1) (p := q) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep qrStoreReal_spec (p := q + 2) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep qrStoreReal_spec (p := q + 2 + 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := i + 1) (by cell_read)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cell_read [Nat.add_sub_cancel]
  · cell_read
  · cell_read [show q + 2 + 1 + 1 = q + 4 by omega]
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read [show q + 2 + 1 = q + 3 by omega]
  · qr_keeps
  · qr_same
  · qr_same
  · qr_same

private theorem recRunLoop_spec {w C s q c : ℕ} {x y : ℝ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {mk : ℕ × ℕ → A} {runs : List (ℕ × ℕ)} {m : Mem w}
    (hs : ∀ r, start (mk r) = r.1) (ht : ∀ r, stop (mk r) = r.2)
    (hc : ∀ r, center (mk r) = (x, y))
    (ctrl : C + 25 ≤ s) (below : s + 3 * runs.length ≤ q) (fits : q + 4 * runs.length < 2 ^ w)
    (cC : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w runs.length)))
    (cS : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (cx : m (BitVec.ofNat w (C + 3)) = some (.real x))
    (cy : m (BitVec.ofNat w (C + 7)) = some (.real y))
    (cQ : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w q)))
    (cN : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w c)))
    (words : RunPairWords m s runs) :
    MemSpec (whileCell C (recRunBody C)) m fun k m' ↦
      CacheRecordWords m' start stop center q (runs.map mk) ∧
      m' (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w (q + 4 * runs.length))) ∧
      m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (c + runs.length))) ∧
      Keeps (C + 25) q (q + 4 * runs.length) m m' ∧ Same 0 C m m' ∧
      Same (C + 3) (C + 14) m m' ∧ Same (C + 16) (C + 25) m m' ∧ k ≤ 78 * runs.length + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 74)
    (fun i m₁ ↦ ∃ done rest : List (ℕ × ℕ), done ++ rest = runs ∧ rest.length = i ∧
      m₁ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m₁ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (s + 3 * done.length))) ∧
      m₁ (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w (q + 4 * done.length))) ∧
      m₁ (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (c + done.length))) ∧
      CacheRecordWords m₁ start stop center q (done.map mk) ∧
      Keeps (C + 25) q (q + 4 * done.length) m m₁ ∧ Same 0 C m m₁ ∧
      Same (C + 3) (C + 14) m m₁ ∧ Same (C + 16) (C + 25) m m₁)
    (by omega) ?_ ?_ (N := runs.length) ?_) ?_
  · rintro i m₁ ⟨done, rest, hsplit, hlen, cC1, -⟩
    refine ⟨?_, cC1⟩
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    omega
  · rintro i m₁ ⟨done, rest, hsplit, hlen, cC1, cS1, cQ1, cN1, recs, keep, same0, sameA, sameB⟩
    obtain ⟨r, rest', rfl⟩ : ∃ r rest', rest = r :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons r rest' => exact ⟨r, rest', rfl⟩
    obtain ⟨lo, hi⟩ := r
    have total : done.length + rest'.length + 1 = runs.length := by
      rw [← hsplit]; simp only [List.length_append, List.length_cons]; omega
    have words' : RunPairWords m s (done ++ (lo, hi) :: rest') := by rw [hsplit]; exact words
    obtain ⟨-, w2⟩ := runPairWords_append_iff.mp words'
    obtain ⟨-, -, w0, w1, -⟩ := w2
    have q0 : m₁ (BitVec.ofNat w (s + 3 * done.length)) = some (.word (BitVec.ofNat w lo)) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact w0
    have q1 : m₁ (BitVec.ofNat w (s + 3 * done.length + 1)) =
        some (.word (BitVec.ofNat w hi)) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact w1
    have cx1 : m₁ (BitVec.ofNat w (C + 3)) = some (.real x) := by
      rw [sameA.read (by omega) (by omega) (by omega)]; exact cx
    have cy1 : m₁ (BitVec.ofNat w (C + 7)) = some (.real y) := by
      rw [sameA.read (by omega) (by omega) (by omega)]; exact cy
    refine MemSpec.mono (recRunBody_spec (i := i) (by omega) (by omega) (by omega) cC1 cS1 cx1 cy1
      cQ1 cN1 q0 q1) ?_
    rintro k m₂ ⟨rfl, c2C, c2S, c2Q, c2N, o0, o1, o2, o3, keep2, same2, same2A, same2B⟩
    have split' : (done ++ [(lo, hi)]) ++ rest' = runs := by rw [← hsplit]; simp
    have lenD : (done ++ [(lo, hi)]).length = done.length + 1 := by simp
    refine ⟨⟨done ++ [(lo, hi)], rest', split', by simpa using hlen, c2C, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, le_rfl⟩
    · rw [lenD, show s + 3 * (done.length + 1) = s + 3 * done.length + 3 by ring]; exact c2S
    · rw [lenD, show q + 4 * (done.length + 1) = q + 4 * done.length + 4 by ring]; exact c2Q
    · rw [lenD, ← Nat.add_assoc]; exact c2N
    · rw [List.map_append, List.map_singleton]
      have old : CacheRecordWords m₂ start stop center q (done.map mk) :=
        CacheRecordWords.of_same (by
          rw [List.length_map]
          exact keep2.same (by omega) (Or.inl le_rfl)) (by simp; omega) recs
      refine CacheRecordWords.snoc old ?_ ?_ ?_ ?_
      · rw [List.length_map, hs]; exact o0
      · rw [List.length_map, ht]; exact o1
      · rw [List.length_map, hc]; exact o2
      · rw [List.length_map, hc]; exact o3
    · rw [lenD]
      exact (keep.mono le_rfl le_rfl (by omega)).trans
        (keep2.mono le_rfl (by omega) (by omega))
    · exact same0.trans same2
    · exact sameA.trans same2A
    · exact sameB.trans same2B
  · exact ⟨[], runs, by simp, rfl, cC, by simpa using cS, by simpa using cQ, by simpa using cN,
      trivial, by simpa using Keeps.refl (C + 25) q q m, Same.refl _ _ _, Same.refl _ _ _,
      Same.refl _ _ _⟩
  · rintro k m' ⟨⟨done, rest, hsplit, hlen, -, -, cQ', cN', recs, keep, same0, sameA, sameB⟩, hk⟩
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hlen
    rw [List.append_nil] at hsplit
    subst hsplit
    exact ⟨recs, cQ', cN', keep, same0, sameA, sameB, by omega⟩

@[expose] public def recVertexBody (C : ℕ) : Stmt :=
  .seq (subCells (C + 6) (C + 18) (C + 20))
  (.seq (bumpCell (C + 22) (C + 21) (C + 18) 1)
  (.seq (derefWordCell (C + 22) 16 (C + 23))
  (.seq (bumpCell (C + 24) 225 (C + 23) 2)
  (.seq (derefRealCell (C + 24) 1 (C + 3))
  (.seq (derefRealCell (C + 24) 2 (C + 7))
  (.seq (rowListLocate C)
  (.seq (whileCell C (recRunBody C))
  (.seq (addConstCell (C + 18) (C + 18) 1) (subConstCell (C + 19) (C + 19) 1)))))))))

private theorem recVertexBody_spec {w C b ps mb I j v d q c : ℕ} {x y : ℝ} {A : Type*}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {mk : ℕ × ℕ → A}
    {rows : List (List (ℕ × ℕ))} {m : Mem w}
    (hs : ∀ r, start (mk r) = r.1) (ht : ∀ r, stop (mk r) = r.2)
    (hc : ∀ r, center (mk r) = (x, y))
    (ctrl : C + 25 ≤ 192) (rowLow : 256 ≤ b) (rowBelow : b + rowListCells rows ≤ q)
    (hps : ps ≤ j) (hi : j - ps < rows.length)
    (fits : q + 4 * rows[j - ps].length < 2 ^ w)
    (memLow : 256 ≤ mb) (memFit : mb + j + 16 < 2 ^ w)
    (inLow : 256 ≤ I) (inFit : I + 2 * v + 2 < 2 ^ w)
    (list : RowList74 m b rows)
    (cB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (cK : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w rows.length)))
    (cQ : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w q)))
    (cN : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w c)))
    (cJ : m (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w j)))
    (cD : m (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w (d + 1))))
    (cP : m (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w ps)))
    (cM : m (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w mb)))
    (cI : m (BitVec.ofNat w 225) = some (.word (BitVec.ofNat w I)))
    (cv : m (BitVec.ofNat w (mb + j + 16)) = some (.word (BitVec.ofNat w v)))
    (cx : m (BitVec.ofNat w (I + 2 * v + 1)) = some (.real x))
    (cy : m (BitVec.ofNat w (I + 2 * v + 2)) = some (.real y)) :
    MemSpec (recVertexBody C) m fun k m' ↦
      CacheRecordWords m' start stop center q (rows[j - ps].map mk) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w rows.length)) ∧
      m' (BitVec.ofNat w (C + 14)) =
        some (.word (BitVec.ofNat w (q + 4 * rows[j - ps].length))) ∧
      m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (c + rows[j - ps].length))) ∧
      m' (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w (j + 1))) ∧
      m' (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w d)) ∧
      m' (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w ps)) ∧
      m' (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w mb)) ∧
      Keeps (C + 25) q (q + 4 * rows[j - ps].length) m m' ∧ Same 0 C m m' ∧
      k ≤ 78 * rows[j - ps].length + 113 := by
  have e1 := runsBefore_succ hi
  have e2 := runsBefore_mono (rows := rows) (show j - ps + 1 ≤ rows.length by omega)
  have cells : rowListCells rows = rows.length + 1 + 3 * runsBefore rows rows.length := rfl
  have qFit : q < 2 ^ w := by omega
  unfold recVertexBody
  mstep subCells_spec (a := j) (b := ps) cJ cP
  mstep bumpCell_spec (mult := 1) (a := mb) (b := j) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := mb + j) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (a := I) (b := v) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (off := 1) (p := I + 2 * v) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (off := 2) (p := I + 2 * v) (by cell_read) (by cell_read)
  refine MemSpec.bind (rowListLocate_spec (i := j - ps) (by omega)
    (RowListBuild74.of_same list (by qr_same)) hi (by cell_read) (by cell_read) (by cell_read)) ?_
  rintro k₇ m₇ ⟨c7C, c7S, list7, keep7, same7a, same7b, rfl⟩
  have c7x : m₇ (BitVec.ofNat w (C + 3)) = some (.real x) := by
    rw [same7a.read (by omega) (by omega) (by omega)]; cell_read
  have c7y : m₇ (BitVec.ofNat w (C + 7)) = some (.real y) := by
    rw [same7a.read (by omega) (by omega) (by omega)]; cell_read
  have c7Q : m₇ (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w q)) := by
    rw [keep7.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]; cell_read
  have c7N : m₇ (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w c)) := by
    rw [keep7.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]; cell_read
  refine MemSpec.bind (recRunLoop_spec (s := b + rows.length + 1 + 3 * runsBefore rows (j - ps))
    hs ht hc (by omega) (by omega) fits c7C c7S c7x c7y c7Q c7N (list7.row hi)) ?_
  rintro k₈ m₈ ⟨recs8, c8Q, c8N, keep8, same8, same8A, same8B, hk8⟩
  have c8J : m₈ (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w j)) := by
    rw [same8B.read (by omega) (by omega) (by omega), keep7.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]; cell_read
  have c8D : m₈ (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w (d + 1))) := by
    rw [same8B.read (by omega) (by omega) (by omega), keep7.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]; cell_read
  have c8P : m₈ (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w ps)) := by
    rw [same8B.read (by omega) (by omega) (by omega), keep7.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]; cell_read
  have c8M : m₈ (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w mb)) := by
    rw [same8B.read (by omega) (by omega) (by omega), keep7.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]; cell_read
  have c8B : m₈ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) := by
    rw [same8A.read (by omega) (by omega) (by omega), same7a.read (by omega) (by omega) (by omega)]
    cell_read
  have c8K : m₈ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w rows.length)) := by
    rw [same8A.read (by omega) (by omega) (by omega), same7a.read (by omega) (by omega) (by omega)]
    cell_read
  mstep addConstCell_spec c8J
  mlast subConstCell_spec (a := d + 1) (by cell_read)
  have keep6 : Keeps (C + 25) q (q + 4 * rows[j - ps].length) m
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m (C + 6)
        (.word (BitVec.ofNat w (j - ps)))) (C + 22) (.word (BitVec.ofNat w (mb + 1 * j))))
        (C + 23) (.word (BitVec.ofNat w v))) (C + 24) (.word (BitVec.ofNat w (I + 2 * v))))
        (C + 3) (.real x)) (C + 7) (.real y)) := by qr_keeps
  have same6 : Same 0 C m
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m (C + 6)
        (.word (BitVec.ofNat w (j - ps)))) (C + 22) (.word (BitVec.ofNat w (mb + 1 * j))))
        (C + 23) (.word (BitVec.ofNat w v))) (C + 24) (.word (BitVec.ofNat w (I + 2 * v))))
        (C + 3) (.real x)) (C + 7) (.real y)) := by qr_same
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine CacheRecordWords.of_same ?_ (by simp; omega) recs8
    rw [List.length_map]
    qr_same
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read [Nat.add_sub_cancel]
  · cell_read
  · cell_read
  · refine Keeps.update (Keeps.update ?_ (by omega) (Or.inl (by omega))) (by omega)
      (Or.inl (by omega))
    exact (keep6.trans ((Keeps.of_empty keep7).mono (by omega) le_rfl le_rfl)).trans
      (keep8.mono (by omega) le_rfl le_rfl)
  · refine Same.update (Same.update ?_ (by omega) (Or.inr (by omega))) (by omega)
      (Or.inr (by omega))
    exact (same6.trans same7b).trans same8
  · omega

@[expose] public def recSetup (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 15))
  (.seq (addConstCell (C + 16) 193 1)
  (.seq (bumpCell (C + 17) 227 (C + 16) 17)
  (.seq (bumpCell (C + 17) (C + 17) (C + 12) 1)
  (.seq (derefWordCell (C + 17) 16 (C + 18))
  (.seq (bumpCell (C + 17) (C + 17) (C + 16) 1)
  (.seq (derefWordCell (C + 17) 16 (C + 19))
  (.seq (bumpCell (C + 17) 227 (C + 16) 7)
  (.seq (bumpCell (C + 17) (C + 17) (C + 13) 1)
  (.seq (derefWordCell (C + 17) 16 (C + 20)) (bumpCell (C + 21) 227 (C + 16) 3))))))))))

@[expose] public def query74Records (C : ℕ) : Stmt :=
  .seq (recSetup C) (whileCell (C + 19) (recVertexBody C))

private theorem recSetup_spec {w C n S g p gs gz ps : ℕ} {m : Mem w}
    (ctrl : C + 25 ≤ 192) (big : 256 ≤ S)
    (fitG : S + 17 * (n + 1) + g + (n + 1) + 16 < 2 ^ w)
    (fitP : S + 7 * (n + 1) + p + 16 < 2 ^ w)
    (cn : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)))
    (cS : m (BitVec.ofNat w 227) = some (.word (BitVec.ofNat w S)))
    (cG : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w g)))
    (cP : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w p)))
    (rgs : m (BitVec.ofNat w (S + 17 * (n + 1) + g + 16)) = some (.word (BitVec.ofNat w gs)))
    (rgz : m (BitVec.ofNat w (S + 17 * (n + 1) + g + (n + 1) + 16)) =
      some (.word (BitVec.ofNat w gz)))
    (rps : m (BitVec.ofNat w (S + 7 * (n + 1) + p + 16)) = some (.word (BitVec.ofNat w ps))) :
    MemSpec (recSetup C) m fun k m' ↦ k = 102 ∧
      m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w 0)) ∧
      m' (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w gs)) ∧
      m' (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w gz)) ∧
      m' (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w ps)) ∧
      m' (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w (S + 3 * (n + 1)))) ∧
      Keeps (C + 25) 0 0 m m' ∧ Same 0 (C + 15) m m' := by
  unfold recSetup
  mstep storeConstCell_spec (k := 0) (dst := C + 15)
  mstep addConstCell_spec (a := n) (by cell_read)
  mstep bumpCell_spec (mult := 17) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 17 * (n + 1)) (b := g) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 17 * (n + 1) + g) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 17 * (n + 1) + g) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 17 * (n + 1) + g + (n + 1)) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 7) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p) (by cell_read) (by cell_read)
  mlast bumpCell_spec (mult := 3) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · qr_keeps
  · qr_same

public theorem query74Records_spec {w C n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem w} {g : Fin L.G} {p : Fin L.count} {row : Fin n → List (ℕ × ℕ)} {b recBase : ℕ}
    (st : Static74 m ctx L) (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p)
    (list : RowList74 m b (L.pieceRows74 p row))
    (ctrl : C + 25 ≤ low74Dir) (rowLow : cstackBase ≤ b)
    (rowBelow : b + rowListCells (L.pieceRows74 p row) ≤ recBase)
    (recLow : regionBase n .bfsWork ≤ recBase)
    (fits : recBase + 4 * (L.groupRecords74 g row).length < 2 ^ w)
    (bCell : Holds m (C + 4) b) (kCell : Holds m (C + 5) (L.piece p).card)
    (gCell : Holds m (C + 12) g) (pCell : Holds m (C + 13) p)
    (outCell : Holds m (C + 14) recBase) :
    MemSpec (query74Records C) m fun k m' ↦
      CacheRecordWords m' recStart74 recStop74 (recCenter74 ctx.point) recBase
        (L.groupRecords74 g row) ∧
      Holds m' (C + 14) (recBase + 4 * (L.groupRecords74 g row).length) ∧
      Holds m' (C + 15) (L.groupRecords74 g row).length ∧
      Keeps (C + 25) recBase (recBase + 4 * (L.groupRecords74 g row).length) m m' ∧
      Same 0 C m m' ∧ Static74 m' ctx L ∧ RowList74 m' b (L.pieceRows74 p row) ∧
      k ≤ 78 * (L.groupRecords74 g row).length + 117 * L.groupSize g + 105 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have two : 2 * n + 2 ≤ seg n := by nlinarith
  obtain ⟨cN, -, gN⟩ := st.sizes
  have ctrl' : C + 25 ≤ 192 := ctrl
  have rowLow' : 256 ≤ b := rowLow
  have gLt : (g : ℕ) < n := g.isLt.trans_le gN
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have gsFit := L.groupStart_add_groupSize_le g

  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have d193 : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := dn
  have d227 : m (BitVec.ofNat w 227) =
      some (.word (BitVec.ofNat w (regionBase n .staticData))) := db .staticData
  have d225 : m (BitVec.ofNat w 225) =
      some (.word (BitVec.ofNat w (regionBase n .input))) := db .input

  have a17 := static74_cell_lt (stVec_lt (n := n) (k := 17) (by norm_num) gLt.le)
  have a18 := static74_cell_lt (stVec_lt (n := n) (k := 18) (by norm_num) gLt.le)
  have a7 := static74_cell_lt (stVec_lt (n := n) (k := 7) (by norm_num) pLt.le)
  unfold stVec at a17 a18 a7
  have rgs : m (BitVec.ofNat w (regionBase n .staticData + 17 * (n + 1) + g + 16)) =
      some (.word (BitVec.ofNat w (L.groupStart g))) := by
    have := st.grpStart g
    rwa [show regionBase n .staticData + stVec n 17 + (g : ℕ) =
      regionBase n .staticData + 17 * (n + 1) + g + 16 by unfold stVec; ring] at this
  have rgz : m (BitVec.ofNat w (regionBase n .staticData + 17 * (n + 1) + g + (n + 1) + 16)) =
      some (.word (BitVec.ofNat w (L.groupSize g))) := by
    have := st.grpSize g
    rwa [show regionBase n .staticData + stVec n 18 + (g : ℕ) =
      regionBase n .staticData + 17 * (n + 1) + g + (n + 1) + 16 by unfold stVec; ring] at this
  have rps : m (BitVec.ofNat w (regionBase n .staticData + 7 * (n + 1) + p + 16)) =
      some (.word (BitVec.ofNat w (L.pieceStart p))) := by
    have := st.pStart p
    rwa [show regionBase n .staticData + stVec n 7 + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by unfold stVec; ring] at this
  unfold query74Records
  refine MemSpec.bind (recSetup_spec (C := C) (S := regionBase n .staticData) ctrl' (by omega)
    (by omega) (by omega) d193 d227 gCell pCell rgs rgz rps) ?_
  rintro k₀ m₀ ⟨rfl, c15, c18, c19, c20, c21, keep0, same0⟩
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun d m₁ ↦ d ≤ L.groupSize g ∧
      m₁ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m₁ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (L.piece p).card)) ∧
      m₁ (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w
        (recBase + 4 * (L.groupRecordsPrefix g row d).length))) ∧
      m₁ (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w
        (L.groupRecordsPrefix g row d).length)) ∧
      m₁ (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w (L.groupStart g + d))) ∧
      m₁ (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w (L.groupSize g - d))) ∧
      m₁ (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w (L.pieceStart p))) ∧
      m₁ (BitVec.ofNat w (C + 21)) =
        some (.word (BitVec.ofNat w (regionBase n .staticData + 3 * (n + 1)))) ∧
      CacheRecordWords m₁ recStart74 recStop74 (recCenter74 ctx.point) recBase
        (L.groupRecordsPrefix g row d) ∧
      Keeps (C + 25) recBase (recBase + 4 * (L.groupRecordsPrefix g row d).length) m m₁ ∧
      Same 0 C m m₁)
    (fun d ↦ L.groupSize g - d)
    (fun d ↦ 78 * ((L.groupRecords74 g row).length - (L.groupRecordsPrefix g row d).length) +
      117 * (L.groupSize g - d))
    (by omega) (fun d m₁ hI ↦ ⟨_, hI.2.2.2.2.2.2.1⟩) ?_ (g := 0) ?_) ?_
  ·
    rintro d m₁ v ⟨dLe, c4, c5, c14, c15', c18', c19', c20', c21', recs, keep, same⟩ hv hz
    have dLt : d < L.groupSize g := by
      by_contra hge
      have e := Value.word.inj (Option.some.inj (c19'.symm.trans hv))
      rw [show L.groupSize g - d = 0 by omega] at e
      exact hz (by rw [← e]; simp)
    have pos : L.groupStart g + d < n := by omega
    set vtx := L.member ⟨L.groupStart g + d, pos⟩ with hvtx
    have vLt : (vtx : ℕ) < n := vtx.isLt
    obtain ⟨psLe, psLt⟩ := st.valid.group_in_piece hp dLt
    have hi : L.groupStart g + d - L.pieceStart p < (L.pieceRows74 p row).length := by
      rw [StaticData74.pieceRows74_length]; omega
    have hrow : (L.pieceRows74 p row)[L.groupStart g + d - L.pieceStart p]'hi = row vtx := by
      rw [StaticData74.pieceRows74_getElem]
      congr 2
      exact Fin.ext (by simp only; omega)
    have hat : L.groupRecordsAt g row d = (row vtx).map fun r ↦ (r, vtx) :=
      L.groupRecordsAt_eq g row pos
    have hlen : (L.groupRecordsPrefix g row (d + 1)).length =
        (L.groupRecordsPrefix g row d).length + (row vtx).length := by
      rw [L.groupRecordsPrefix_succ, List.length_append, hat, List.length_map]
    have hmono : (L.groupRecordsPrefix g row (d + 1)).length ≤ (L.groupRecords74 g row).length :=
      L.groupRecordsPrefix_length_mono g row (show d + 1 ≤ L.groupSize g by omega)

    have aMem := static74_cell_lt (stVec_lt (n := n) (k := 3) (by norm_num) pos.le)
    unfold stVec at aMem
    have cv : m₁ (BitVec.ofNat w (regionBase n .staticData + 3 * (n + 1) +
        (L.groupStart g + d) + 16)) = some (.word (BitVec.ofNat w vtx)) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]
      have := st.member ⟨L.groupStart g + d, pos⟩
      rwa [show regionBase n .staticData + stVec n 3 + (L.groupStart g + d) =
        regionBase n .staticData + 3 * (n + 1) + (L.groupStart g + d) + 16 by
          unfold stVec; ring] at this
    have cx : m₁ (BitVec.ofNat w (regionBase n .input + 2 * vtx + 1)) =
        some (.real (ctx.point vtx).1) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]
      have := st.input.coords (2 * vtx) (by omega)
      rwa [inputCoord_two_mul, show regionBase n .input + 1 + 2 * (vtx : ℕ) =
        regionBase n .input + 2 * vtx + 1 by ring] at this
    have cy : m₁ (BitVec.ofNat w (regionBase n .input + 2 * vtx + 2)) =
        some (.real (ctx.point vtx).2) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]
      have := st.input.coords (2 * vtx + 1) (by omega)
      rwa [inputCoord_two_mul_add_one, show regionBase n .input + 1 + (2 * (vtx : ℕ) + 1) =
        regionBase n .input + 2 * vtx + 2 by ring] at this
    have cI : m₁ (BitVec.ofNat w 225) = some (.word (BitVec.ofNat w (regionBase n .input))) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact d225
    have list1 : RowList74 m₁ b (L.pieceRows74 p row) :=
      list.of_same (keep.same (by omega) (Or.inl rowBelow))
    have c19d : m₁ (BitVec.ofNat w (C + 19)) =
        some (.word (BitVec.ofNat w (L.groupSize g - (d + 1) + 1))) := by
      rw [show L.groupSize g - (d + 1) + 1 = L.groupSize g - d by omega]; exact c19'
    have c5' : m₁ (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (L.pieceRows74 p row).length)) := by
      rw [StaticData74.pieceRows74_length]; exact c5
    have fitV : recBase + 4 * (L.groupRecordsPrefix g row d).length +
        4 * ((L.pieceRows74 p row)[L.groupStart g + d - L.pieceStart p]'hi).length < 2 ^ w := by
      rw [hrow]; omega
    refine MemSpec.mono (recVertexBody_spec (mk := fun r ↦ (r, vtx))
      (start := recStart74) (stop := recStop74) (center := recCenter74 ctx.point)
      (x := (ctx.point vtx).1) (y := (ctx.point vtx).2) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
      ctrl' rowLow' (by omega) psLe hi fitV (by omega) (by omega) (by omega) (by omega) list1
      c4 c5' c14 c15' c18' c19d c20' c21' cI cv cx cy) ?_
    rintro k m₂ ⟨recs2, c4₂, c5₂, c14₂, c15₂, c18₂, c19₂, c20₂, c21₂, keep2, same2, hk⟩
    rw [hrow] at recs2 c14₂ c15₂ keep2 hk
    refine ⟨d + 1, ⟨by omega, c4₂, ?_, ?_, ?_, ?_, c19₂, c20₂, c21₂, ?_, ?_, same.trans same2⟩,
      by omega, ?_⟩
    · rw [StaticData74.pieceRows74_length] at c5₂; exact c5₂
    · rw [hlen, Nat.mul_add, ← Nat.add_assoc]; exact c14₂
    · rw [hlen]; exact c15₂
    · rw [← Nat.add_assoc]; exact c18₂
    · rw [L.groupRecordsPrefix_succ, hat]
      refine CacheRecordWords.append_iff.mpr ⟨?_, recs2⟩
      exact CacheRecordWords.of_same (keep2.same (by omega) (Or.inl le_rfl)) (by omega) recs
    · rw [hlen]
      exact (keep.mono le_rfl le_rfl (by omega)).trans (keep2.mono le_rfl (by omega) (by omega))
    · omega
  ·
    refine ⟨Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [same0.read (by omega) (by omega) (by omega)]; exact bCell
    · rw [same0.read (by omega) (by omega) (by omega)]; exact kCell
    · rw [same0.read (by omega) (by omega) (by omega), L.groupRecordsPrefix_zero]; simpa using outCell
    · rw [L.groupRecordsPrefix_zero]; exact c15
    · simpa using c18
    · simpa using c19
    · exact c20
    · exact c21
    · rw [L.groupRecordsPrefix_zero]; trivial
    · rw [L.groupRecordsPrefix_zero]; simpa using Keeps.of_empty keep0
    · exact same0.mono le_rfl (by omega)
  · rintro k m' ⟨d, ⟨dLe, -, -, c14, c15', -, c19', -, -, recs, keep, same⟩, zero, hk⟩
    have dEq : d = L.groupSize g := by
      by_contra hne
      have e := Value.word.inj (Option.some.inj (c19'.symm.trans zero))
      have pos : 0 < L.groupSize g - d := by omega
      exact ofNat_word_ne_zero pos (by omega) e
    subst dEq
    rw [L.groupRecordsPrefix_size] at c14 c15' recs keep
    rw [L.groupRecordsPrefix_zero] at hk
    refine ⟨recs, c14, c15', keep.mono le_rfl le_rfl le_rfl, same,
      st.of_keeps_above (by omega) keep ctrl recLow,
      list.of_same (keep.same (by omega) (Or.inl rowBelow)), ?_⟩
    simp only [List.length_nil, Nat.sub_zero] at hk
    omega

public theorem query74Records_low_frame {w recBase top : ℕ} {m m' : Mem w}
    (keep : Keeps (128 + 25) recBase top m m') (high : cstackBase ≤ recBase) :
    Same 153 256 m m' :=
  keep.same le_rfl (Or.inl (by unfold cstackBase at high; omega))

public theorem StaticData74.Valid.groupRecords74_proper {n : ℕ} {L : StaticData74 n}
    {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ) (g : Fin L.G)
    {row : Fin n → List (ℕ × ℕ)} (canon : ∀ v, CanonicalRuns (row v)) :
    ∀ x ∈ L.groupRecords74 g row, recStart74 x < recStop74 x := by
  intro x hx
  exact (canon x.2).1 x.1 ((h.mem_groupRecords74 g row x).mp hx).2

#print axioms StaticData74.groupStart_add_groupSize_le
#print axioms StaticData74.Valid.member_grpOf_eq_iff
#print axioms StaticData74.Valid.pieceOf_member_mono
#print axioms StaticData74.Valid.member_pieceOf_eq_iff
#print axioms StaticData74.Valid.group_in_piece
#print axioms StaticData74.groupRecordsPrefix_zero
#print axioms StaticData74.groupRecordsPrefix_succ
#print axioms StaticData74.groupRecordsPrefix_size
#print axioms StaticData74.groupRecordsPrefix_length_mono
#print axioms StaticData74.groupRecordsAt_eq
#print axioms StaticData74.Valid.mem_groupRecords74
#print axioms inputCoord_two_mul
#print axioms inputCoord_two_mul_add_one
#print axioms query74Records_spec
#print axioms query74Records_low_frame
#print axioms StaticData74.Valid.groupRecords74_proper

end BaselineAudit
