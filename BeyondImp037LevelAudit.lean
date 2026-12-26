module

public import BeyondImp037PairRankAudit
public import BeyondImp037SelectAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Level

open BaselineAudit UDG.Ram ImproveAudit Finset BeyondImp037ConvMath BeyondImp037PairRank
  BeyondImp033Conv

@[expose] public def Frame3 {w : ℕ} (c X Y Z len : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → c ≤ i → (i < X ∨ X + len ≤ i) → (i < Y ∨ Y + len ≤ i) →
    (i < Z ∨ Z + len ≤ i) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem Frame3.refl {w : ℕ} (c X Y Z len : ℕ) (m : Mem w) : Frame3 c X Y Z len m m :=
  fun _ _ _ _ _ _ ↦ rfl

public theorem Frame3.trans {w c X Y Z len : ℕ} {m₁ m₂ m₃ : Mem w} (h₁ : Frame3 c X Y Z len m₁ m₂)
    (h₂ : Frame3 c X Y Z len m₂ m₃) : Frame3 c X Y Z len m₁ m₃ :=
  fun i fi ci x y z ↦ (h₂ i fi ci x y z).trans (h₁ i fi ci x y z)

public theorem Frame3.read {w c X Y Z len : ℕ} {m m' : Mem w} (h : Frame3 c X Y Z len m m') {i : ℕ}
    (fi : i < 2 ^ w) (ci : c ≤ i) (x : i < X ∨ X + len ≤ i) (y : i < Y ∨ Y + len ≤ i)
    (z : i < Z ∨ Z + len ≤ i) : m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) := h i fi ci x y z

public theorem Frame3.update {w c X Y Z len a : ℕ} {m m' : Mem w} {v : Value w}
    (h : Frame3 c X Y Z len m m') (fa : a < 2 ^ w)
    (ha : a < c ∨ (X ≤ a ∧ a < X + len) ∨ (Y ≤ a ∧ a < Y + len) ∨ (Z ≤ a ∧ a < Z + len)) :
    Frame3 c X Y Z len m (cellUpdate m' a v) :=
  fun i fi ci x y z ↦ (cellUpdate_other m' v fi fa (by omega)).trans (h i fi ci x y z)

public theorem Frame3.keeps {w c X Y Z len lo hi : ℕ} {m m' : Mem w} (h : Frame3 c X Y Z len m m')
    (hX : lo ≤ X ∧ X + len ≤ hi) (hY : lo ≤ Y ∧ Y + len ≤ hi) (hZ : lo ≤ Z ∧ Z + len ≤ hi) :
    Keeps c lo hi m m' :=
  fun i fi ci wi ↦ h i fi ci (by omega) (by omega) (by omega)

@[expose] public def Stream37 {w : ℕ} (m : Mem w) (T I : ℕ) (s : List (ℕ × ℕ)) : Prop :=
  ∀ j (h : j < s.length), m (BitVec.ofNat w (T + j)) = some (.word (BitVec.ofNat w s[j].1)) ∧
    m (BitVec.ofNat w (I + j)) = some (.word (BitVec.ofNat w s[j].2))

@[expose] public def Recs37 {w : ℕ} (m : Mem w) (T L Rr : ℕ) (s : List (ℕ × (ℕ × ℕ))) : Prop :=
  ∀ j (h : j < s.length), m (BitVec.ofNat w (T + j)) = some (.word (BitVec.ofNat w s[j].1)) ∧
    m (BitVec.ofNat w (L + j)) = some (.word (BitVec.ofNat w s[j].2.1)) ∧
    m (BitVec.ofNat w (Rr + j)) = some (.word (BitVec.ofNat w s[j].2.2))

public theorem Recs37.snoc {w T L Rr : ℕ} {m m' : Mem w} {pre : List (ℕ × (ℕ × ℕ))}
    {x : ℕ × (ℕ × ℕ)} (h : Recs37 m T L Rr pre)
    (keep : ∀ j, j < pre.length → m' (BitVec.ofNat w (T + j)) = m (BitVec.ofNat w (T + j)) ∧
      m' (BitVec.ofNat w (L + j)) = m (BitVec.ofNat w (L + j)) ∧
      m' (BitVec.ofNat w (Rr + j)) = m (BitVec.ofNat w (Rr + j)))
    (nT : m' (BitVec.ofNat w (T + pre.length)) = some (.word (BitVec.ofNat w x.1)))
    (nL : m' (BitVec.ofNat w (L + pre.length)) = some (.word (BitVec.ofNat w x.2.1)))
    (nR : m' (BitVec.ofNat w (Rr + pre.length)) = some (.word (BitVec.ofNat w x.2.2))) :
    Recs37 m' T L Rr (pre ++ [x]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < pre.length
  · obtain ⟨k1, k2, k3⟩ := keep j hlt
    obtain ⟨o1, o2, o3⟩ := h j hlt
    rw [List.getElem_append_left hlt]
    exact ⟨k1.trans o1, k2.trans o2, k3.trans o3⟩
  · have e : j = pre.length := by omega
    subst e
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨nT, nL, nR⟩

public theorem Recs37.congr {w T L Rr : ℕ} {m m' : Mem w} {s : List (ℕ × (ℕ × ℕ))}
    (h : Recs37 m T L Rr s)
    (keep : ∀ j, j < s.length → m' (BitVec.ofNat w (T + j)) = m (BitVec.ofNat w (T + j)) ∧
      m' (BitVec.ofNat w (L + j)) = m (BitVec.ofNat w (L + j)) ∧
      m' (BitVec.ofNat w (Rr + j)) = m (BitVec.ofNat w (Rr + j))) : Recs37 m' T L Rr s := by
  intro j hj
  obtain ⟨k1, k2, k3⟩ := keep j hj
  obtain ⟨o1, o2, o3⟩ := h j hj
  exact ⟨k1.trans o1, k2.trans o2, k3.trans o3⟩

public theorem Recs37.append {w T L Rr : ℕ} {m : Mem w} {s s' : List (ℕ × (ℕ × ℕ))}
    (h : Recs37 m T L Rr s) (h' : Recs37 m (T + s.length) (L + s.length) (Rr + s.length) s') :
    Recs37 m T L Rr (s ++ s') := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hlt : j < s.length
  · rw [List.getElem_append_left hlt]; exact h j hlt
  · rw [List.getElem_append_right (by omega)]
    have := h' (j - s.length) (by omega)
    rwa [show T + s.length + (j - s.length) = T + j by omega,
      show L + s.length + (j - s.length) = L + j by omega,
      show Rr + s.length + (j - s.length) = Rr + j by omega] at this

section Merge

public theorem mergeEv_lt {a b : ℕ} {e f : ℕ × ℕ} {s t : List (ℕ × ℕ)} (h : e.1 < f.1) :
    mergeEv a b (e :: s) (f :: t) = (e.1, (e.2, b)) :: mergeEv e.2 b s (f :: t) := by
  rw [mergeEv]; simp [h]

public theorem mergeEv_gt {a b : ℕ} {e f : ℕ × ℕ} {s t : List (ℕ × ℕ)} (h : f.1 < e.1) :
    mergeEv a b (e :: s) (f :: t) = (f.1, (a, f.2)) :: mergeEv a f.2 (e :: s) t := by
  rw [mergeEv]; simp [h, show ¬ e.1 < f.1 by omega]

public theorem mergeEv_eq {a b : ℕ} {e f : ℕ × ℕ} {s t : List (ℕ × ℕ)} (h : e.1 = f.1) :
    mergeEv a b (e :: s) (f :: t) = (e.1, (e.2, f.2)) :: mergeEv e.2 f.2 s t := by
  rw [mergeEv]; simp [h]

@[expose] public def mgEmitA (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 3) 0 (C + 12))
  (.seq (derefWordCell (C + 4) 0 (C + 7))
  (.seq (storeWordDeref (C + 12) (C + 9) 0)
  (.seq (storeWordDeref (C + 7) (C + 10) 0)
  (.seq (storeWordDeref (C + 8) (C + 11) 0)
  (.seq (addConstCell (C + 3) (C + 3) 1)
  (.seq (addConstCell (C + 4) (C + 4) 1)
  (.seq (addConstCell (C + 9) (C + 9) 1)
  (.seq (addConstCell (C + 10) (C + 10) 1)
  (.seq (addConstCell (C + 11) (C + 11) 1)
  (.seq (addConstCell (C + 15) (C + 15) 1)
  (.seq (subConstCell (C + 1) (C + 1) 1) (subConstCell C C 1))))))))))))

@[expose] public def mgEmitB (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 5) 0 (C + 13))
  (.seq (derefWordCell (C + 6) 0 (C + 8))
  (.seq (storeWordDeref (C + 13) (C + 9) 0)
  (.seq (storeWordDeref (C + 7) (C + 10) 0)
  (.seq (storeWordDeref (C + 8) (C + 11) 0)
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (addConstCell (C + 6) (C + 6) 1)
  (.seq (addConstCell (C + 9) (C + 9) 1)
  (.seq (addConstCell (C + 10) (C + 10) 1)
  (.seq (addConstCell (C + 11) (C + 11) 1)
  (.seq (addConstCell (C + 15) (C + 15) 1)
  (.seq (subConstCell (C + 2) (C + 2) 1) (subConstCell C C 1))))))))))))

@[expose] public def mgEmitAB (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 3) 0 (C + 12))
  (.seq (derefWordCell (C + 4) 0 (C + 7))
  (.seq (derefWordCell (C + 6) 0 (C + 8))
  (.seq (storeWordDeref (C + 12) (C + 9) 0)
  (.seq (storeWordDeref (C + 7) (C + 10) 0)
  (.seq (storeWordDeref (C + 8) (C + 11) 0)
  (.seq (addConstCell (C + 3) (C + 3) 1)
  (.seq (addConstCell (C + 4) (C + 4) 1)
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (addConstCell (C + 6) (C + 6) 1)
  (.seq (addConstCell (C + 9) (C + 9) 1)
  (.seq (addConstCell (C + 10) (C + 10) 1)
  (.seq (addConstCell (C + 11) (C + 11) 1)
  (.seq (addConstCell (C + 15) (C + 15) 1)
  (.seq (subConstCell (C + 1) (C + 1) 1)
  (.seq (subConstCell (C + 2) (C + 2) 1) (subConstCell C C 2))))))))))))))))

@[expose] public def mgCmp (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 3) 0 (C + 12))
  (.seq (derefWordCell (C + 5) 0 (C + 13))
  (.seq (ltCell (C + 14) (C + 12) (C + 13))
  (iteCell (C + 14)
    (.seq (ltCell (C + 14) (C + 13) (C + 12)) (iteCell (C + 14) (mgEmitAB C) (mgEmitB C)))
    (mgEmitA C))))

@[expose] public def mgBody (C : ℕ) : Stmt :=
  iteCell (C + 1) (mgEmitB C) (iteCell (C + 2) (mgEmitA C) (mgCmp C))

@[expose] public def merge37 (C : ℕ) : Stmt := whileCell C (mgBody C)

variable {w : ℕ}

@[expose] public def MgInv (C AT AI BT BI OT OL OR a0 b0 : ℕ) (A B : List (ℕ × ℕ)) (m0 : Mem w)
    (g : ℕ × ℕ) (m : Mem w) : Prop :=
  g.1 ≤ A.length ∧ g.2 ≤ B.length ∧
  ∃ (pre : List (ℕ × (ℕ × ℕ))) (a b : ℕ),
    pre ++ mergeEv a b (A.drop g.1) (B.drop g.2) = mergeEv a0 b0 A B ∧
    pre.length ≤ g.1 + g.2 ∧ a < 2 ^ w ∧ b < 2 ^ w ∧
    m (BitVec.ofNat w C) =
      some (.word (BitVec.ofNat w (A.length - g.1 + (B.length - g.2)))) ∧
    m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (A.length - g.1))) ∧
    m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (B.length - g.2))) ∧
    m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (AT + g.1))) ∧
    m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (AI + g.1))) ∧
    m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (BT + g.2))) ∧
    m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (BI + g.2))) ∧
    m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w a)) ∧
    m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w b)) ∧
    m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (OT + pre.length))) ∧
    m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w (OL + pre.length))) ∧
    m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w (OR + pre.length))) ∧
    m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w pre.length)) ∧
    Recs37 m OT OL OR pre ∧
    Frame3 (C + 16) OT OL OR (mergeEv a0 b0 A B).length m0 m ∧ Same 0 C m0 m

@[expose] public def MgLayout (C AT AI BT BI OT OL OR ilo ihi : ℕ) (A B : List (ℕ × ℕ)) : Prop :=
  C + 16 ≤ ilo ∧ C + 16 ≤ OT ∧ OT + (A.length + B.length) ≤ OL ∧
  OL + (A.length + B.length) ≤ OR ∧ OR + (A.length + B.length) < 2 ^ w ∧
  ilo ≤ AT ∧ AT + A.length ≤ ihi ∧ ilo ≤ AI ∧ AI + A.length ≤ ihi ∧
  ilo ≤ BT ∧ BT + B.length ≤ ihi ∧ ilo ≤ BI ∧ BI + B.length ≤ ihi ∧ ihi < 2 ^ w ∧
  (ihi ≤ OT ∨ OR + (A.length + B.length) ≤ ilo)

public theorem MgInv.scratch {C AT AI BT BI OT OL OR a0 b0 ilo ihi : ℕ} {A B : List (ℕ × ℕ)}
    {m0 m : Mem w} {g : ℕ × ℕ} {x : ℕ} {v : Value w}
    (lay : MgLayout (w := w) C AT AI BT BI OT OL OR ilo ihi A B)
    (hx : C + 12 ≤ x ∧ x < C + 15) (h : MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 g m) :
    MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 g (cellUpdate m x v) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := lay
  obtain ⟨hi, hj, pre, a, b, heq, hlen, ha, hb, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c15, recs, fr, same⟩ := h
  have hfl : (mergeEv a0 b0 A B).length ≤ A.length + B.length := mergeEv_length_le _ _ _ _
  have hpl : pre.length ≤ (mergeEv a0 b0 A B).length := by
    rw [← heq, List.length_append]; omega
  refine ⟨hi, hj, pre, a, b, heq, hlen, ha, hb, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, ?_, ?_, ?_⟩
  · intro j hj'
    obtain ⟨r1, r2, r3⟩ := recs j hj'
    exact ⟨by cell_read, by cell_read, by cell_read⟩
  · exact fr.update (by omega) (Or.inl (by omega))
  · exact same.update (by omega) (Or.inr (by omega))

macro "frame3_chain" : tactic => `(tactic| (repeat (first
  | exact Frame3.refl _ _ _ _ _ _
  | assumption
  | refine Frame3.update ?_ (by omega) (by omega))))

public theorem mgEmitA_step {C AT AI BT BI OT OL OR a0 b0 ilo ihi : ℕ} {A B : List (ℕ × ℕ)}
    {m0 m : Mem w} {i j : ℕ}
    (lay : MgLayout (w := w) C AT AI BT BI OT OL OR ilo ihi A B)
    (Aok : ∀ e ∈ A, e.1 < 2 ^ w ∧ e.2 < 2 ^ w) (Ain : Stream37 m0 AT AI A)
    (hI : MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i, j) m) (hi : i < A.length)
    (hcase : ∀ a b : ℕ, mergeEv a b (A.drop i) (B.drop j) =
      (A[i].1, (A[i].2, b)) :: mergeEv A[i].2 b (A.drop (i + 1)) (B.drop j)) :
    MemSpec (mgEmitA C) m fun k m' ↦
      MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i + 1, j) m' ∧ k = 83 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := lay
  obtain ⟨-, hj, pre, a, b, heq, hlen, ha, hb, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c15, recs, fr, same⟩ := hI
  have hfl : (mergeEv a0 b0 A B).length ≤ A.length + B.length := mergeEv_length_le _ _ _ _
  rw [hcase] at heq
  have hpl : pre.length + 1 ≤ (mergeEv a0 b0 A B).length := by
    rw [← heq]; simp
  obtain ⟨vT, vI⟩ := Aok A[i] (List.getElem_mem hi)
  obtain ⟨iT, iI⟩ := Ain i hi
  have rT : m (BitVec.ofNat w (AT + i)) = some (.word (BitVec.ofNat w A[i].1)) := by
    rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact iT
  have rI : m (BitVec.ofNat w (AI + i)) = some (.word (BitVec.ofNat w A[i].2)) := by
    rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact iI
  unfold mgEmitA
  mstep derefWordCell_spec (p := AT + i) (off := 0) c3 rT
  mstep derefWordCell_spec (p := AI + i) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OT + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OL + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OR + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep subConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  have hL : (pre ++ [(A[i].1, (A[i].2, b))]).length = pre.length + 1 := by simp
  refine ⟨⟨by omega, hj, pre ++ [(A[i].1, (A[i].2, b))], A[i].2, b, ?_, ?_, vI, hb, ?_, ?_,
    by cell_read, ?_, ?_, by cell_read, by cell_read, by cell_read, by cell_read, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, by omega⟩
  · rw [List.append_assoc, List.singleton_append]; exact heq
  · rw [hL]; omega
  · cell_read [show A.length - i + (B.length - j) - 1 = A.length - (i + 1) + (B.length - j) by
      omega]
  · cell_read [show A.length - i - 1 = A.length - (i + 1) by omega]
  · cell_read [show AT + i + 1 = AT + (i + 1) by omega]
  · cell_read [show AI + i + 1 = AI + (i + 1) by omega]
  · cell_read [hL, show OT + (pre.length + 1) = OT + pre.length + 1 by omega]
  · cell_read [hL, show OL + (pre.length + 1) = OL + pre.length + 1 by omega]
  · cell_read [hL, show OR + (pre.length + 1) = OR + pre.length + 1 by omega]
  · cell_read [hL]
  · refine Recs37.snoc recs (fun j' hj' ↦ ⟨by cell_read, by cell_read, by cell_read⟩) ?_ ?_ ?_
    · cell_read
    · cell_read
    · cell_read
  · frame3_chain
  · same_chain

public theorem mgEmitB_step {C AT AI BT BI OT OL OR a0 b0 ilo ihi : ℕ} {A B : List (ℕ × ℕ)}
    {m0 m : Mem w} {i j : ℕ}
    (lay : MgLayout (w := w) C AT AI BT BI OT OL OR ilo ihi A B)
    (Bok : ∀ e ∈ B, e.1 < 2 ^ w ∧ e.2 < 2 ^ w) (Bin : Stream37 m0 BT BI B)
    (hI : MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i, j) m) (hj : j < B.length)
    (hcase : ∀ a b : ℕ, mergeEv a b (A.drop i) (B.drop j) =
      (B[j].1, (a, B[j].2)) :: mergeEv a B[j].2 (A.drop i) (B.drop (j + 1))) :
    MemSpec (mgEmitB C) m fun k m' ↦
      MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i, j + 1) m' ∧ k = 83 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := lay
  obtain ⟨hi, -, pre, a, b, heq, hlen, ha, hb, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c15, recs, fr, same⟩ := hI
  have hfl : (mergeEv a0 b0 A B).length ≤ A.length + B.length := mergeEv_length_le _ _ _ _
  rw [hcase] at heq
  have hpl : pre.length + 1 ≤ (mergeEv a0 b0 A B).length := by
    rw [← heq]; simp
  obtain ⟨vT, vI⟩ := Bok B[j] (List.getElem_mem hj)
  obtain ⟨iT, iI⟩ := Bin j hj
  have rT : m (BitVec.ofNat w (BT + j)) = some (.word (BitVec.ofNat w B[j].1)) := by
    rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact iT
  have rI : m (BitVec.ofNat w (BI + j)) = some (.word (BitVec.ofNat w B[j].2)) := by
    rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact iI
  unfold mgEmitB
  mstep derefWordCell_spec (p := BT + j) (off := 0) c5 rT
  mstep derefWordCell_spec (p := BI + j) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OT + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OL + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OR + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep subConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  have hL : (pre ++ [(B[j].1, (a, B[j].2))]).length = pre.length + 1 := by simp
  refine ⟨⟨hi, by omega, pre ++ [(B[j].1, (a, B[j].2))], a, B[j].2, ?_, ?_, ha, vI, ?_,
    by cell_read, ?_, by cell_read, by cell_read, ?_, ?_, by cell_read, by cell_read, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [List.append_assoc, List.singleton_append]; exact heq
  · rw [hL]; omega
  · cell_read [show A.length - i + (B.length - j) - 1 = A.length - i + (B.length - (j + 1)) by
      omega]
  · cell_read [show B.length - j - 1 = B.length - (j + 1) by omega]
  · cell_read [show BT + j + 1 = BT + (j + 1) by omega]
  · cell_read [show BI + j + 1 = BI + (j + 1) by omega]
  · cell_read [hL, show OT + (pre.length + 1) = OT + pre.length + 1 by omega]
  · cell_read [hL, show OL + (pre.length + 1) = OL + pre.length + 1 by omega]
  · cell_read [hL, show OR + (pre.length + 1) = OR + pre.length + 1 by omega]
  · cell_read [hL]
  · refine Recs37.snoc recs (fun j' hj' ↦ ⟨by cell_read, by cell_read, by cell_read⟩) ?_ ?_ ?_
    · cell_read
    · cell_read
    · cell_read
  · frame3_chain
  · same_chain

public theorem mgEmitAB_step {C AT AI BT BI OT OL OR a0 b0 ilo ihi : ℕ} {A B : List (ℕ × ℕ)}
    {m0 m : Mem w} {i j : ℕ}
    (lay : MgLayout (w := w) C AT AI BT BI OT OL OR ilo ihi A B)
    (Aok : ∀ e ∈ A, e.1 < 2 ^ w ∧ e.2 < 2 ^ w) (Ain : Stream37 m0 AT AI A)
    (Bok : ∀ e ∈ B, e.1 < 2 ^ w ∧ e.2 < 2 ^ w) (Bin : Stream37 m0 BT BI B)
    (hI : MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i, j) m) (hi : i < A.length)
    (hj : j < B.length)
    (hcase : ∀ a b : ℕ, mergeEv a b (A.drop i) (B.drop j) =
      (A[i].1, (A[i].2, B[j].2)) :: mergeEv A[i].2 B[j].2 (A.drop (i + 1)) (B.drop (j + 1))) :
    MemSpec (mgEmitAB C) m fun k m' ↦
      MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i + 1, j + 1) m' ∧ k = 108 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := lay
  obtain ⟨-, -, pre, a, b, heq, hlen, ha, hb, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    c15, recs, fr, same⟩ := hI
  have hfl : (mergeEv a0 b0 A B).length ≤ A.length + B.length := mergeEv_length_le _ _ _ _
  rw [hcase] at heq
  have hpl : pre.length + 1 ≤ (mergeEv a0 b0 A B).length := by
    rw [← heq]; simp
  obtain ⟨vT, vI⟩ := Aok A[i] (List.getElem_mem hi)
  obtain ⟨iT, iI⟩ := Ain i hi
  obtain ⟨wT, wI⟩ := Bok B[j] (List.getElem_mem hj)
  obtain ⟨jT, jI⟩ := Bin j hj
  have rT : m (BitVec.ofNat w (AT + i)) = some (.word (BitVec.ofNat w A[i].1)) := by
    rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact iT
  have rI : m (BitVec.ofNat w (AI + i)) = some (.word (BitVec.ofNat w A[i].2)) := by
    rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact iI
  have sI : m (BitVec.ofNat w (BI + j)) = some (.word (BitVec.ofNat w B[j].2)) := by
    rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact jI
  unfold mgEmitAB
  mstep derefWordCell_spec (p := AT + i) (off := 0) c3 rT
  mstep derefWordCell_spec (p := AI + i) (off := 0) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := BI + j) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OT + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OL + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := OR + pre.length) (off := 0) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep subConstCell_spec (by cell_read)
  mstep subConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  have hL : (pre ++ [(A[i].1, (A[i].2, B[j].2))]).length = pre.length + 1 := by simp
  refine ⟨⟨by omega, by omega, pre ++ [(A[i].1, (A[i].2, B[j].2))], A[i].2, B[j].2, ?_, ?_, vI,
    wI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by cell_read, by cell_read, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by omega⟩
  · rw [List.append_assoc, List.singleton_append]; exact heq
  · rw [hL]; omega
  · cell_read [show A.length - i + (B.length - j) - 2 = A.length - (i + 1) + (B.length - (j + 1))
      by omega]
  · cell_read [show A.length - i - 1 = A.length - (i + 1) by omega]
  · cell_read [show B.length - j - 1 = B.length - (j + 1) by omega]
  · cell_read [show AT + i + 1 = AT + (i + 1) by omega]
  · cell_read [show AI + i + 1 = AI + (i + 1) by omega]
  · cell_read [show BT + j + 1 = BT + (j + 1) by omega]
  · cell_read [show BI + j + 1 = BI + (j + 1) by omega]
  · cell_read [hL, show OT + (pre.length + 1) = OT + pre.length + 1 by omega]
  · cell_read [hL, show OL + (pre.length + 1) = OL + pre.length + 1 by omega]
  · cell_read [hL, show OR + (pre.length + 1) = OR + pre.length + 1 by omega]
  · cell_read [hL]
  · refine Recs37.snoc recs (fun j' hj' ↦ ⟨by cell_read, by cell_read, by cell_read⟩) ?_ ?_ ?_
    · cell_read
    · cell_read
    · cell_read
  · frame3_chain
  · same_chain

public theorem mgBody_step {C AT AI BT BI OT OL OR a0 b0 ilo ihi : ℕ} {A B : List (ℕ × ℕ)}
    {m0 m : Mem w} {i j : ℕ}
    (lay : MgLayout (w := w) C AT AI BT BI OT OL OR ilo ihi A B)
    (Aok : ∀ e ∈ A, e.1 < 2 ^ w ∧ e.2 < 2 ^ w) (Ain : Stream37 m0 AT AI A)
    (Bok : ∀ e ∈ B, e.1 < 2 ^ w ∧ e.2 < 2 ^ w) (Bin : Stream37 m0 BT BI B)
    (hI : MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i, j) m)
    (hpos : 0 < A.length - i + (B.length - j)) :
    MemSpec (mgBody C) m fun k m' ↦ ∃ i' j',
      MgInv C AT AI BT BI OT OL OR a0 b0 A B m0 (i', j') m' ∧
      A.length - i' + (B.length - j') < A.length - i + (B.length - j) ∧
      k + 4 + 160 * (A.length - i' + (B.length - j')) ≤ 160 * (A.length - i + (B.length - j)) := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := lay'
  have hI' := hI
  obtain ⟨hi, hj, pre, a, b, -, -, -, -, c0, c1, c2, c3, c4, c5, c6, -, -, -, -, -, -, -, fr,
    -⟩ := hI'
  unfold mgBody
  by_cases hA0 : A.length - i = 0
  · have hjlt : j < B.length := by omega
    have hdA : A.drop i = [] := List.drop_eq_nil_of_le (by omega)
    have hdB : B.drop j = B[j] :: B.drop (j + 1) := List.drop_eq_getElem_cons hjlt
    refine MemSpec.iteCell_zero (by rw [c1, hA0]; rfl) ?_ (by omega)
    refine MemSpec.mono (mgEmitB_step lay Bok Bin hI hjlt ?_) ?_
    · intro a b; rw [hdA, hdB, mergeEv.eq_3]
    · rintro k m' ⟨hI'', hk⟩
      exact ⟨i, j + 1, hI'', by omega, by omega⟩
  · refine MemSpec.iteCell_nonzero c1 (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
    have hilt : i < A.length := by omega
    have hdA : A.drop i = A[i] :: A.drop (i + 1) := List.drop_eq_getElem_cons hilt
    by_cases hB0 : B.length - j = 0
    · have hdB : B.drop j = [] := List.drop_eq_nil_of_le (by omega)
      refine MemSpec.iteCell_zero (by rw [c2, hB0]; rfl) ?_ (by omega)
      refine MemSpec.mono (mgEmitA_step lay Aok Ain hI hilt ?_) ?_
      · intro a b; rw [hdA, hdB, mergeEv.eq_2]
      · rintro k m' ⟨hI'', hk⟩
        exact ⟨i + 1, j, hI'', by omega, by omega⟩
    · refine MemSpec.iteCell_nonzero c2 (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
      have hjlt : j < B.length := by omega
      have hdB : B.drop j = B[j] :: B.drop (j + 1) := List.drop_eq_getElem_cons hjlt
      obtain ⟨vT, -⟩ := Aok A[i] (List.getElem_mem hilt)
      obtain ⟨wT, -⟩ := Bok B[j] (List.getElem_mem hjlt)
      have hfl : (mergeEv a0 b0 A B).length ≤ A.length + B.length := mergeEv_length_le _ _ _ _
      have rT : m (BitVec.ofNat w (AT + i)) = some (.word (BitVec.ofNat w A[i].1)) := by
        rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact (Ain i hilt).1
      have sT : m (BitVec.ofNat w (BT + j)) = some (.word (BitVec.ofNat w B[j].1)) := by
        rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact (Bin j hjlt).1
      unfold mgCmp
      mstep derefWordCell_spec (p := AT + i) (off := 0) c3 rT
      mstep derefWordCell_spec (p := BT + j) (off := 0) (by cell_read) (by cell_read)
      by_cases hlt : A[i].1 < B[j].1
      · mstep ltCell_spec_lt (a := A[i].1) (b := B[j].1) (by cell_read) (by cell_read) hlt
        refine MemSpec.iteCell_nonzero (by cell_read) (one_ne_zero_word (by omega)) ?_ (by omega)
        refine MemSpec.mono (mgEmitA_step lay Aok Ain (MgInv.scratch lay (by omega)
          (MgInv.scratch lay (by omega) (MgInv.scratch lay (by omega) hI))) hilt ?_) ?_
        · intro a b; rw [hdA, hdB, mergeEv_lt hlt]
        · rintro k m' ⟨hI'', hk⟩
          exact ⟨i + 1, j, hI'', by omega, by omega⟩
      · mstep ltCell_spec_ge (a := A[i].1) (b := B[j].1) (by cell_read) (by cell_read) hlt
        refine MemSpec.iteCell_zero (by cell_read) ?_ (by omega)
        by_cases hgt : B[j].1 < A[i].1
        · mstep ltCell_spec_lt (a := B[j].1) (b := A[i].1) (by cell_read) (by cell_read) hgt
          refine MemSpec.iteCell_nonzero (by cell_read) (one_ne_zero_word (by omega)) ?_ (by omega)
          refine MemSpec.mono (mgEmitB_step lay Bok Bin (MgInv.scratch lay (by omega)
            (MgInv.scratch lay (by omega) (MgInv.scratch lay (by omega)
            (MgInv.scratch lay (by omega) hI)))) hjlt ?_) ?_
          · intro a b; rw [hdA, hdB, mergeEv_gt hgt]
          · rintro k m' ⟨hI'', hk⟩
            exact ⟨i, j + 1, hI'', by omega, by omega⟩
        · mstep ltCell_spec_ge (a := B[j].1) (b := A[i].1) (by cell_read) (by cell_read) hgt
          refine MemSpec.iteCell_zero (by cell_read) ?_ (by omega)
          have heq1 : A[i].1 = B[j].1 := by omega
          refine MemSpec.mono (mgEmitAB_step lay Aok Ain Bok Bin (MgInv.scratch lay (by omega)
            (MgInv.scratch lay (by omega) (MgInv.scratch lay (by omega)
            (MgInv.scratch lay (by omega) hI)))) hilt hjlt ?_) ?_
          · intro a b; rw [hdA, hdB, mergeEv_eq heq1]
          · rintro k m' ⟨hI'', hk⟩
            exact ⟨i + 1, j + 1, hI'', by omega, by omega⟩

public theorem merge37_spec {C AT AI BT BI OT OL OR a0 b0 ilo ihi : ℕ} {A B : List (ℕ × ℕ)}
    {m : Mem w}
    (lay : MgLayout (w := w) C AT AI BT BI OT OL OR ilo ihi A B)
    (Aok : ∀ e ∈ A, e.1 < 2 ^ w ∧ e.2 < 2 ^ w) (Bok : ∀ e ∈ B, e.1 < 2 ^ w ∧ e.2 < 2 ^ w)
    (a0Lt : a0 < 2 ^ w) (b0Lt : b0 < 2 ^ w)
    (Ain : Stream37 m AT AI A) (Bin : Stream37 m BT BI B)
    (c0 : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (A.length + B.length))))
    (c1 : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w A.length)))
    (c2 : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w B.length)))
    (c3 : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w AT)))
    (c4 : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w AI)))
    (c5 : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w BT)))
    (c6 : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w BI)))
    (c7 : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w a0)))
    (c8 : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w b0)))
    (c9 : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w OT)))
    (c10 : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w OL)))
    (c11 : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w OR)))
    (c15 : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w 0))) :
    MemSpec (merge37 C) m fun c m' ↦
      Recs37 m' OT OL OR (mergeEv a0 b0 A B) ∧
      m' (BitVec.ofNat w (C + 15)) =
        some (.word (BitVec.ofNat w (mergeEv a0 b0 A B).length)) ∧
      Frame3 (C + 16) OT OL OR (mergeEv a0 b0 A B).length m m' ∧ Same 0 C m m' ∧
      c ≤ 160 * (A.length + B.length) + 3 := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := lay'
  have start : MgInv C AT AI BT BI OT OL OR a0 b0 A B m (0, 0) m :=
    ⟨Nat.zero_le _, Nat.zero_le _, [], a0, b0, by simp, by simp, a0Lt, b0Lt,
      by simpa using c0, by simpa using c1, by simpa using c2, by simpa using c3,
      by simpa using c4, by simpa using c5, by simpa using c6, c7, c8, by simpa using c9,
      by simpa using c10, by simpa using c11, by simpa using c15,
      fun j h ↦ absurd h (by simp), Frame3.refl _ _ _ _ _ _, Same.refl _ _ _⟩
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ × ℕ) (MgInv C AT AI BT BI OT OL OR a0 b0 A B m)
    (fun g ↦ A.length - g.1 + (B.length - g.2))
    (fun g ↦ 160 * (A.length - g.1 + (B.length - g.2))) (by omega) ?_ ?_ start) ?_
  · rintro g m' ⟨-, -, pre, a, b, -, -, -, -, d0, -⟩
    exact ⟨_, d0⟩
  · rintro ⟨i, j⟩ m' v hI hv hz
    have hI' := hI
    obtain ⟨hi, hj, pre, a, b, -, -, -, -, d0, -⟩ := hI'
    rw [d0] at hv
    have hvv := Value.word.inj (Option.some.inj hv)
    have hpos : 0 < A.length - i + (B.length - j) := by
      rcases Nat.eq_zero_or_pos (A.length - i + (B.length - j)) with h0 | h0
      · exfalso; apply hz; rw [← hvv, h0]; rfl
      · exact h0
    refine MemSpec.mono (mgBody_step lay Aok Ain Bok Bin hI hpos) ?_
    rintro k m'' ⟨i', j', hI'', h1, h2⟩
    exact ⟨(i', j'), hI'', h1, h2⟩
  · rintro c m' ⟨⟨i, j⟩, hI, hz, hc⟩
    obtain ⟨hi, hj, pre, a, b, heq, -, -, -, d0, -, -, -, -, -, -, -, -, -, -, -, d15, recs, fr,
      same⟩ := hI
    have hfl : (mergeEv a0 b0 A B).length ≤ A.length + B.length := mergeEv_length_le _ _ _ _
    have h0 : A.length - i + (B.length - j) = 0 := by
      by_contra hne
      rw [d0] at hz
      exact ofNat_word_ne_zero (Nat.pos_of_ne_zero hne) (by omega)
        (Value.word.inj (Option.some.inj hz))
    have hdA : A.drop i = [] := List.drop_eq_nil_of_le (by omega)
    have hdB : B.drop j = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdA, hdB, mergeEv.eq_1, List.append_nil] at heq
    have hc' : c ≤ 160 * (A.length - 0 + (B.length - 0)) + 3 := hc
    refine ⟨?_, ?_, fr, same, by omega⟩
    · rw [← heq]; exact recs
    · rw [← heq]; exact d15

end Merge

section Leaf

variable {w : ℕ}

@[expose] public def lfIds (runs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (leafEv runs).map fun e ↦ (e.1, e.2.toNat)

public theorem leafIds_eq (R : ℕ → List (ℕ × ℕ)) (t : ℕ) : leafIds R t = lfIds (R t) := rfl

public theorem leafEv_append : ∀ l l' : List (ℕ × ℕ), leafEv (l ++ l') = leafEv l ++ leafEv l'
  | [], _ => rfl
  | r :: rs, l' => by simp [leafEv, leafEv_append rs l']

public theorem lfIds_snoc (l : List (ℕ × ℕ)) (r : ℕ × ℕ) :
    lfIds (l ++ [r]) = lfIds l ++ [(r.1, 1), (r.2, 0)] := by
  simp [lfIds, leafEv_append, leafEv]

public theorem lfIds_length (l : List (ℕ × ℕ)) : (lfIds l).length = 2 * l.length := by
  simp [lfIds, leafEv_length]

public theorem Stream37.congr {T I : ℕ} {m m' : Mem w} {s : List (ℕ × ℕ)} (h : Stream37 m T I s)
    (keep : ∀ j, j < s.length → m' (BitVec.ofNat w (T + j)) = m (BitVec.ofNat w (T + j)) ∧
      m' (BitVec.ofNat w (I + j)) = m (BitVec.ofNat w (I + j))) : Stream37 m' T I s := by
  intro j hj
  obtain ⟨k1, k2⟩ := keep j hj
  obtain ⟨o1, o2⟩ := h j hj
  exact ⟨k1.trans o1, k2.trans o2⟩

public theorem Stream37.snoc2 {T I : ℕ} {m m' : Mem w} {s : List (ℕ × ℕ)} {x y : ℕ × ℕ}
    (h : Stream37 m T I s)
    (keep : ∀ j, j < s.length → m' (BitVec.ofNat w (T + j)) = m (BitVec.ofNat w (T + j)) ∧
      m' (BitVec.ofNat w (I + j)) = m (BitVec.ofNat w (I + j)))
    (xT : m' (BitVec.ofNat w (T + s.length)) = some (.word (BitVec.ofNat w x.1)))
    (xI : m' (BitVec.ofNat w (I + s.length)) = some (.word (BitVec.ofNat w x.2)))
    (yT : m' (BitVec.ofNat w (T + s.length + 1)) = some (.word (BitVec.ofNat w y.1)))
    (yI : m' (BitVec.ofNat w (I + s.length + 1)) = some (.word (BitVec.ofNat w y.2))) :
    Stream37 m' T I (s ++ [x, y]) := by
  intro j hj
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  by_cases hlt : j < s.length
  · rw [List.getElem_append_left hlt]
    obtain ⟨k1, k2⟩ := keep j hlt
    obtain ⟨o1, o2⟩ := h j hlt
    exact ⟨k1.trans o1, k2.trans o2⟩
  · rw [List.getElem_append_right (by omega)]
    by_cases he : j = s.length
    · subst he
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨xT, xI⟩
    · have e1 : j = s.length + 1 := by omega
      subst e1
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
      exact ⟨yT, yI⟩

public theorem runPairWords_get {mem : Mem w} :
    ∀ {p : ℕ} {rs : List (ℕ × ℕ)}, RunPairWords mem p rs → ∀ j (h : j < rs.length),
      rs[j].1 < 2 ^ w ∧ rs[j].2 < 2 ^ w ∧
      mem (BitVec.ofNat w (p + 3 * j)) = some (.word (BitVec.ofNat w rs[j].1)) ∧
      mem (BitVec.ofNat w (p + 3 * j + 1)) = some (.word (BitVec.ofNat w rs[j].2))
  | _, [], _, j, h => absurd h (by simp)
  | p, (lo, hi) :: tail, hw, 0, _ => by
    obtain ⟨a, b, c, d, -⟩ := hw
    simpa using ⟨a, b, c, d⟩
  | p, (lo, hi) :: tail, hw, j + 1, h => by
    obtain ⟨-, -, -, -, rest⟩ := hw
    have := runPairWords_get rest j (by simpa using h)
    simpa [show p + 3 * (j + 1) = p + 3 + 3 * j by ring] using this

@[expose] public def lfRun37 (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 8) 0 (C + 11))
  (.seq (derefWordCell (C + 8) 1 (C + 12))
  (.seq (storeWordDeref (C + 11) (C + 9) 0)
  (.seq (storeWordDeref (C + 12) (C + 9) 1)
  (.seq (storeWordDeref (C + 13) (C + 10) 0)
  (.seq (storeWordDeref (C + 14) (C + 10) 1)
  (.seq (addConstCell (C + 8) (C + 8) 3)
  (.seq (addConstCell (C + 9) (C + 9) 2)
  (.seq (addConstCell (C + 10) (C + 10) 2) (subConstCell (C + 7) (C + 7) 1)))))))))

@[expose] public def LfRunInv (C p T I : ℕ) (rs : List (ℕ × ℕ)) (m0 : Mem w) (i : ℕ) (m : Mem w) :
    Prop :=
  i ≤ rs.length ∧
  m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w i)) ∧
  m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (p + 3 * (rs.length - i)))) ∧
  m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (T + 2 * (rs.length - i)))) ∧
  m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w (I + 2 * (rs.length - i)))) ∧
  m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w 1)) ∧
  m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w 0)) ∧
  Stream37 m T I (lfIds (rs.take (rs.length - i))) ∧
  Frame3 (C + 18) T I T (2 * rs.length) m0 m ∧ Same 0 (C + 7) m0 m ∧ Same (C + 13) (C + 18) m0 m

public theorem lfRuns_spec {C p T I ilo ihi : ℕ} {rs : List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 18 ≤ ilo) (hp : ilo ≤ p) (hpe : p + 3 * rs.length ≤ ihi) (fitsI : ihi < 2 ^ w)
    (ctrlO : C + 18 ≤ T) (hTI : T + 2 * rs.length ≤ I) (fits : I + 2 * rs.length < 2 ^ w)
    (disj : ihi ≤ T ∨ I + 2 * rs.length ≤ ilo)
    (vals : ∀ j (h : j < rs.length), rs[j].1 < 2 ^ w ∧ rs[j].2 < 2 ^ w)
    (src : ∀ j (h : j < rs.length),
      m (BitVec.ofNat w (p + 3 * j)) = some (.word (BitVec.ofNat w rs[j].1)) ∧
      m (BitVec.ofNat w (p + 3 * j + 1)) = some (.word (BitVec.ofNat w rs[j].2)))
    (c7 : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w rs.length)))
    (c8 : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w p)))
    (c9 : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w T)))
    (c10 : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w I)))
    (c13 : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w 1)))
    (c14 : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w 0))) :
    MemSpec (whileCell (C + 7) (lfRun37 C)) m fun c m' ↦
      Stream37 m' T I (lfIds rs) ∧ Frame3 (C + 18) T I T (2 * rs.length) m m' ∧
      Same 0 (C + 7) m m' ∧ Same (C + 13) (C + 18) m m' ∧ c ≤ 70 * rs.length + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 66) (LfRunInv C p T I rs m) (by omega) ?_ ?_
    (N := rs.length) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, d7, d8, d9, d10, d13, d14, str, fr, s1, s2⟩
    have hd : rs.length - (i + 1) < rs.length := by omega
    obtain ⟨vlo, vhi⟩ := vals _ hd
    obtain ⟨r0, r1⟩ := src _ hd
    have rd0 : m₁ (BitVec.ofNat w (p + 3 * (rs.length - (i + 1)))) =
        some (.word (BitVec.ofNat w rs[rs.length - (i + 1)].1)) := by
      rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r0
    have rd1 : m₁ (BitVec.ofNat w (p + 3 * (rs.length - (i + 1)) + 1)) =
        some (.word (BitVec.ofNat w rs[rs.length - (i + 1)].2)) := by
      rw [fr.read (by omega) (by omega) (by omega) (by omega) (by omega)]; exact r1
    have hsl : (lfIds (rs.take (rs.length - (i + 1)))).length = 2 * (rs.length - (i + 1)) := by
      rw [lfIds_length, List.length_take]; omega
    unfold lfRun37
    mstep derefWordCell_spec (p := p + 3 * (rs.length - (i + 1))) (off := 0) d8 rd0
    mstep derefWordCell_spec (p := p + 3 * (rs.length - (i + 1))) (off := 1) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := T + 2 * (rs.length - (i + 1))) (off := 0) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := T + 2 * (rs.length - (i + 1))) (off := 1) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := I + 2 * (rs.length - (i + 1))) (off := 0) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := I + 2 * (rs.length - (i + 1))) (off := 1) (by cell_read)
      (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, by cell_read, by cell_read, ?_, ?_, ?_, ?_⟩,
      by omega⟩
    · cell_read [show p + 3 * (rs.length - (i + 1)) + 3 = p + 3 * (rs.length - i) by omega]
    · cell_read [show T + 2 * (rs.length - (i + 1)) + 2 = T + 2 * (rs.length - i) by omega]
    · cell_read [show I + 2 * (rs.length - (i + 1)) + 2 = I + 2 * (rs.length - i) by omega]
    · rw [show rs.length - i = rs.length - (i + 1) + 1 by omega,
        List.take_succ_eq_append_getElem hd, lfIds_snoc]
      refine Stream37.snoc2 str (fun j hj ↦ ⟨by cell_read, by cell_read⟩) ?_ ?_ ?_ ?_
      · rw [hsl]; cell_read
      · rw [hsl]; cell_read
      · rw [hsl]; cell_read
      · rw [hsl]; cell_read
    · frame3_chain
    · same_chain
    · same_chain
  · refine ⟨le_rfl, c7, by simpa using c8, by simpa using c9, by simpa using c10, c13, c14,
      by simp [Stream37, lfIds, leafEv], Frame3.refl _ _ _ _ _ _, Same.refl _ _ _,
      Same.refl _ _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, -, -, str, fr, s1, s2⟩, hc⟩
    refine ⟨?_, fr, s1, s2, by omega⟩
    simpa using str

public theorem Ls_succ (R : ℕ → List (ℕ × ℕ)) (t : ℕ) : Ls R (t + 1) = Ls R t + (R t).length := by
  unfold Ls; rw [sum_range_succ]

public theorem Ls_mono (R : ℕ → List (ℕ × ℕ)) {t t' : ℕ} (h : t ≤ t') : Ls R t ≤ Ls R t' := by
  unfold Ls
  exact sum_le_sum_of_subset (range_subset_range.mpr h)

public theorem Ls_pad {R : ℕ → List (ℕ × ℕ)} {m : ℕ} (hpad : ∀ t, m ≤ t → R t = []) :
    ∀ t, m ≤ t → Ls R t = Ls R m := by
  intro t ht
  induction t with
  | zero => have : m = 0 := by omega
            subst this; rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le ht with e | lt
    · rw [e]
    · rw [Ls_succ, ih (by omega), hpad t (by omega)]; rfl

@[expose] public def lfRow37 (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 8))
  (.seq (derefWordCell (C + 1) 1 (C + 7))
  (.seq (storeWordDeref (C + 4) (C + 2) 0)
  (.seq (bumpCell (C + 15) (C + 7) (C + 7) 1)
  (.seq (storeWordDeref (C + 15) (C + 3) 0)
  (.seq (bumpCell (C + 9) (C + 5) (C + 4) 1)
  (.seq (bumpCell (C + 10) (C + 6) (C + 4) 1)
  (.seq (whileCell (C + 7) (lfRun37 C))
  (.seq (bumpCell (C + 4) (C + 4) (C + 15) 1)
  (.seq (addConstCell (C + 1) (C + 1) 2)
  (.seq (addConstCell (C + 2) (C + 2) 1)
  (.seq (addConstCell (C + 3) (C + 3) 1) (subConstCell C C 1))))))))))))

@[expose] public def lfPad37 (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 4) (C + 2) 0)
  (.seq (storeWordDeref (C + 14) (C + 3) 0)
  (.seq (addConstCell (C + 2) (C + 2) 1)
  (.seq (addConstCell (C + 3) (C + 3) 1) (subConstCell (C + 16) (C + 16) 1))))

@[expose] public def leaf37 (C : ℕ) : Stmt :=
  .seq (storeConstCell 1 (C + 13))
  (.seq (storeConstCell 0 (C + 14))
  (.seq (subCells (C + 16) (C + 17) C)
  (.seq (whileCell C (lfRow37 C)) (whileCell (C + 16) (lfPad37 C)))))

@[expose] public def LfLayout (C SD HS HL ET EI ilo ihi m M : ℕ) (R : ℕ → List (ℕ × ℕ))
    (ptr : ℕ → ℕ) : Prop :=
  m ≤ M ∧ C + 18 ≤ ilo ∧ C + 18 ≤ ET ∧ ET + 2 * Ls R m ≤ EI ∧ EI + 2 * Ls R m ≤ HS ∧
  HS + M ≤ HL ∧ HL + M < 2 ^ w ∧ ilo ≤ SD ∧ SD + 2 * m ≤ ihi ∧ ihi < 2 ^ w ∧
  (ihi ≤ ET ∨ HL + M ≤ ilo) ∧ (∀ t, t < m → ilo ≤ ptr t ∧ ptr t + 3 * (R t).length ≤ ihi)

@[expose] public def LfRowInv (C SD HS HL ET EI m M : ℕ) (R : ℕ → List (ℕ × ℕ)) (m0 : Mem w)
    (i : ℕ) (mm : Mem w) : Prop :=
  i ≤ m ∧
  mm (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  mm (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (SD + 2 * (m - i)))) ∧
  mm (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (HS + (m - i)))) ∧
  mm (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (HL + (m - i)))) ∧
  mm (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (2 * Ls R (m - i)))) ∧
  mm (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w ET)) ∧
  mm (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w EI)) ∧
  mm (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w 1)) ∧
  mm (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w 0)) ∧
  mm (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w (M - m))) ∧
  (∀ t, t < m - i →
    mm (BitVec.ofNat w (HS + t)) = some (.word (BitVec.ofNat w (2 * Ls R t))) ∧
    mm (BitVec.ofNat w (HL + t)) = some (.word (BitVec.ofNat w (2 * (R t).length))) ∧
    Stream37 mm (ET + 2 * Ls R t) (EI + 2 * Ls R t) (lfIds (R t))) ∧
  Keeps (C + 18) ET (HL + M) m0 mm ∧ Same 0 C m0 mm

set_option maxHeartbeats 400000 in

public theorem lfRow_step {C SD HS HL ET EI ilo ihi m M : ℕ} {R : ℕ → List (ℕ × ℕ)}
    {ptr : ℕ → ℕ} {m0 mm : Mem w} {i : ℕ}
    (lay : LfLayout (w := w) C SD HS HL ET EI ilo ihi m M R ptr)
    (dir : ∀ t, t < m →
      m0 (BitVec.ofNat w (SD + 2 * t)) = some (.word (BitVec.ofNat w (ptr t))) ∧
      m0 (BitVec.ofNat w (SD + 2 * t + 1)) = some (.word (BitVec.ofNat w (R t).length)) ∧
      RunPairWords m0 (ptr t) (R t))
    (hI : LfRowInv C SD HS HL ET EI m M R m0 (i + 1) mm) :
    MemSpec (lfRow37 C) mm fun c m' ↦ LfRowInv C SD HS HL ET EI m M R m0 i m' ∧
      c ≤ 87 + 70 * (R (m - 1 - i)).length := by
  obtain ⟨hmM, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, lp⟩ := lay
  obtain ⟨hi, d0, d1, d2, d3, d4, d5, d6, d13, d14, d16, old, kp, sp⟩ := hI
  have ht : m - (i + 1) < m := by omega
  have e1t : m - 1 - i = m - (i + 1) := by omega
  rw [e1t]
  obtain ⟨dp, dl, rpw⟩ := dir _ ht
  obtain ⟨pl, ph⟩ := lp _ ht
  have hLs1 := Ls_succ R (m - (i + 1))
  have hLsm := Ls_mono R (show m - (i + 1) + 1 ≤ m by omega)
  have rdP : mm (BitVec.ofNat w (SD + 2 * (m - (i + 1)))) =
      some (.word (BitVec.ofNat w (ptr (m - (i + 1))))) := by
    rw [kp.read (by omega) (by omega) (by omega)]; exact dp
  have rdL : mm (BitVec.ofNat w (SD + 2 * (m - (i + 1)) + 1)) =
      some (.word (BitVec.ofNat w (R (m - (i + 1))).length)) := by
    rw [kp.read (by omega) (by omega) (by omega)]; exact dl
  have src : ∀ j (h : j < (R (m - (i + 1))).length),
      mm (BitVec.ofNat w (ptr (m - (i + 1)) + 3 * j)) =
        some (.word (BitVec.ofNat w (R (m - (i + 1)))[j].1)) ∧
      mm (BitVec.ofNat w (ptr (m - (i + 1)) + 3 * j + 1)) =
        some (.word (BitVec.ofNat w (R (m - (i + 1)))[j].2)) := by
    intro j hj
    obtain ⟨-, -, a, b⟩ := runPairWords_get rpw j hj
    exact ⟨by rw [kp.read (by omega) (by omega) (by omega)]; exact a,
      by rw [kp.read (by omega) (by omega) (by omega)]; exact b⟩
  unfold lfRow37
  mstep derefWordCell_spec (p := SD + 2 * (m - (i + 1))) (off := 0) d1 rdP
  mstep derefWordCell_spec (p := SD + 2 * (m - (i + 1))) (off := 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := HS + (m - (i + 1))) (off := 0) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := HL + (m - (i + 1))) (off := 0) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  refine MemSpec.bind (lfRuns_spec (C := C) (p := ptr (m - (i + 1)))
    (T := ET + 2 * Ls R (m - (i + 1))) (I := EI + 2 * Ls R (m - (i + 1))) (ilo := ilo)
    (ihi := ihi) (rs := R (m - (i + 1))) (by omega) pl ph (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (fun j hj ↦ (runPairWords_get rpw j hj).imp id fun h ↦ h.1)
    (fun j hj ↦ by obtain ⟨a, b⟩ := src j hj; exact ⟨by cell_read, by cell_read⟩)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read)) ?_
  rintro c₁ m₂ ⟨str, fr2, s1, s2, cost⟩
  have thru : ∀ x, x < 2 ^ w → C + 18 ≤ x → x ≠ HS + (m - (i + 1)) → x ≠ HL + (m - (i + 1)) →
      (x < ET + 2 * Ls R (m - (i + 1)) ∨
        ET + 2 * Ls R (m - (i + 1)) + 2 * (R (m - (i + 1))).length ≤ x) →
      (x < EI + 2 * Ls R (m - (i + 1)) ∨
        EI + 2 * Ls R (m - (i + 1)) + 2 * (R (m - (i + 1))).length ≤ x) →
      m₂ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) := by
    intro x hx h1 h2 h3 h4 h5
    rw [fr2.read hx h1 h4 h5 h4]
    cell_read
  have hdr : ∀ t, t < m - i →
      m₂ (BitVec.ofNat w (HS + t)) = some (.word (BitVec.ofNat w (2 * Ls R t))) ∧
      m₂ (BitVec.ofNat w (HL + t)) = some (.word (BitVec.ofNat w (2 * (R t).length))) := by
    intro t htt
    by_cases hlt : t < m - (i + 1)
    · obtain ⟨a, b, -⟩ := old t hlt
      exact ⟨(thru _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a,
        (thru _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans b⟩
    · have e : t = m - (i + 1) := by omega
      subst e
      refine ⟨?_, ?_⟩
      · rw [fr2.read (by omega) (by omega) (by omega) (by omega) (by omega)]; cell_read
      · rw [fr2.read (by omega) (by omega) (by omega) (by omega) (by omega),
          show 2 * (R (m - (i + 1))).length =
            (R (m - (i + 1))).length + 1 * (R (m - (i + 1))).length by omega]
        cell_read
  have strs : ∀ t, t < m - i → Stream37 m₂ (ET + 2 * Ls R t) (EI + 2 * Ls R t) (lfIds (R t)) := by
    intro t htt
    by_cases hlt : t < m - (i + 1)
    · obtain ⟨-, -, st⟩ := old t hlt
      have hLs' := Ls_mono R (show t + 1 ≤ m - (i + 1) by omega)
      rw [Ls_succ] at hLs'
      refine st.congr fun j hj ↦ ?_
      rw [lfIds_length] at hj
      exact ⟨thru _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        thru _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · have e : t = m - (i + 1) := by omega
      subst e
      exact str
  have e0 : m₂ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (i + 1))) := by
    rw [s1.read (by omega) (by omega) (by omega)]; cell_read
  have e1 : m₂ (BitVec.ofNat w (C + 1)) =
      some (.word (BitVec.ofNat w (SD + 2 * (m - (i + 1))))) := by
    rw [s1.read (by omega) (by omega) (by omega)]; cell_read
  have e2 : m₂ (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (HS + (m - (i + 1))))) := by
    rw [s1.read (by omega) (by omega) (by omega)]; cell_read
  have e3 : m₂ (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (HL + (m - (i + 1))))) := by
    rw [s1.read (by omega) (by omega) (by omega)]; cell_read
  have e4 : m₂ (BitVec.ofNat w (C + 4)) =
      some (.word (BitVec.ofNat w (2 * Ls R (m - (i + 1))))) := by
    rw [s1.read (by omega) (by omega) (by omega)]; cell_read
  have e5 : m₂ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w ET)) := by
    rw [s1.read (by omega) (by omega) (by omega)]; cell_read
  have e6 : m₂ (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w EI)) := by
    rw [s1.read (by omega) (by omega) (by omega)]; cell_read
  have e13 : m₂ (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w 1)) := by
    rw [s2.read (by omega) (by omega) (by omega)]; cell_read
  have e14 : m₂ (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w 0)) := by
    rw [s2.read (by omega) (by omega) (by omega)]; cell_read
  have e15 : m₂ (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w
      ((R (m - (i + 1))).length + 1 * (R (m - (i + 1))).length))) := by
    rw [s2.read (by omega) (by omega) (by omega)]; cell_read
  have e16 : m₂ (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w (M - m))) := by
    rw [s2.read (by omega) (by omega) (by omega)]; cell_read
  mstep bumpCell_spec (mult := 1) e4 e15
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  have eLs : 2 * Ls R (m - i) = 2 * Ls R (m - (i + 1)) +
      1 * ((R (m - (i + 1))).length + 1 * (R (m - (i + 1))).length) := by
    rw [show m - i = m - (i + 1) + 1 by omega, Ls_succ]; ring
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, ?_, ?_, ?_⟩, by omega⟩
  · cell_read [show i + 1 - 1 = i by omega]
  · cell_read [show SD + 2 * (m - (i + 1)) + 2 = SD + 2 * (m - i) by omega]
  · cell_read [show HS + (m - (i + 1)) + 1 = HS + (m - i) by omega]
  · cell_read [show HL + (m - (i + 1)) + 1 = HL + (m - i) by omega]
  · rw [eLs]; cell_read
  · intro t htt
    obtain ⟨a, b⟩ := hdr t htt
    have hLs' := Ls_mono R (show t + 1 ≤ m by omega)
    rw [Ls_succ] at hLs'
    refine ⟨by cell_read, by cell_read, (strs t htt).congr fun j hj ↦ ?_⟩
    rw [lfIds_length] at hj
    exact ⟨by cell_read, by cell_read⟩
  · keeps_chain
    refine Keeps.trans ?_ (fr2.keeps ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩)
    keeps_chain
  · same_chain
    refine Same.trans ?_ (s1.mono (by omega) (by omega))
    same_chain

public theorem Ls_zero (R : ℕ → List (ℕ × ℕ)) : Ls R 0 = 0 := by simp [Ls]

public theorem Ls_succ_le {R : ℕ → List (ℕ × ℕ)} {m : ℕ} (hpad : ∀ t, m ≤ t → R t = []) (t : ℕ) :
    Ls R t + (R t).length ≤ Ls R m := by
  by_cases h : t < m
  · rw [← Ls_succ]; exact Ls_mono R (by omega)
  · rw [hpad t (by omega), Ls_pad hpad t (by omega)]; simp

public theorem sum_reflect_cost (a b N : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range N, (a + b * f (N - 1 - i) + 4) = (a + 4) * N + b * ∑ i ∈ range N, f i := by
  have h := Finset.sum_range_reflect (fun i ↦ a + b * f i + 4) N
  rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [sum_const, card_range, smul_eq_mul]
  ring

@[expose] public def LfPadInv (C HS HL ET EI m M : ℕ) (R : ℕ → List (ℕ × ℕ)) (m0 : Mem w)
    (i : ℕ) (mm : Mem w) : Prop :=
  i ≤ M - m ∧
  mm (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w i)) ∧
  mm (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (HS + (M - i)))) ∧
  mm (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (HL + (M - i)))) ∧
  mm (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (2 * Ls R m))) ∧
  mm (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w 0)) ∧
  (∀ t, t < M - i →
    mm (BitVec.ofNat w (HS + t)) = some (.word (BitVec.ofNat w (2 * Ls R t))) ∧
    mm (BitVec.ofNat w (HL + t)) = some (.word (BitVec.ofNat w (2 * (R t).length))) ∧
    Stream37 mm (ET + 2 * Ls R t) (EI + 2 * Ls R t) (lfIds (R t))) ∧
  Keeps (C + 18) ET (HL + M) m0 mm ∧ Same 0 C m0 mm

public theorem leaf37_spec {C SD HS HL ET EI ilo ihi m M : ℕ} {R : ℕ → List (ℕ × ℕ)}
    {ptr : ℕ → ℕ} {mm : Mem w}
    (lay : LfLayout (w := w) C SD HS HL ET EI ilo ihi m M R ptr)
    (hpad : ∀ t, m ≤ t → R t = [])
    (dir : ∀ t, t < m →
      mm (BitVec.ofNat w (SD + 2 * t)) = some (.word (BitVec.ofNat w (ptr t))) ∧
      mm (BitVec.ofNat w (SD + 2 * t + 1)) = some (.word (BitVec.ofNat w (R t).length)) ∧
      RunPairWords mm (ptr t) (R t))
    (c0 : mm (BitVec.ofNat w C) = some (.word (BitVec.ofNat w m)))
    (c1 : mm (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w SD)))
    (c2 : mm (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w HS)))
    (c3 : mm (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w HL)))
    (c4 : mm (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w 0)))
    (c5 : mm (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w ET)))
    (c6 : mm (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w EI)))
    (c17 : mm (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w M))) :
    MemSpec (leaf37 C) mm fun c m' ↦
      (∀ t, t < M →
        m' (BitVec.ofNat w (HS + t)) = some (.word (BitVec.ofNat w (2 * Ls R t))) ∧
        m' (BitVec.ofNat w (HL + t)) = some (.word (BitVec.ofNat w (2 * (R t).length))) ∧
        Stream37 m' (ET + 2 * Ls R t) (EI + 2 * Ls R t) (leafIds R t)) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (2 * Ls R m))) ∧
      Keeps (C + 18) ET (HL + M) mm m' ∧ Same 0 C mm m' ∧ c ≤ 91 * M + 70 * Ls R m + 19 := by
  have lay' := lay
  obtain ⟨hmM, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, lp⟩ := lay'
  unfold leaf37
  mstep storeConstCell_spec (k := 1) (dst := C + 13) (by omega) (by omega)
  mstep storeConstCell_spec (k := 0) (dst := C + 14) (by omega) (by omega)
  mstep subCells_spec (dst := C + 16) (a := M) (b := m) (by cell_read) (by cell_read)
  refine MemSpec.bind (MemSpec.countdown (LfRowInv C SD HS HL ET EI m M R mm)
    (fun i ↦ 87 + 70 * (R (m - 1 - i)).length) (by omega) ?_ ?_ (N := m) ?_) ?_
  · rintro i m' ⟨hi, d0, -⟩
    exact ⟨by omega, d0⟩
  · intro i m' hI
    exact lfRow_step lay dir hI
  · refine ⟨le_rfl, by cell_read, by cell_read [Nat.sub_self, Nat.mul_zero],
      by cell_read [Nat.sub_self], by cell_read [Nat.sub_self],
      by cell_read [Nat.sub_self, Ls_zero, Nat.mul_zero], by cell_read, by cell_read,
      by cell_read, by cell_read, by cell_read, fun t ht ↦ by omega, ?_, ?_⟩
    · keeps_chain
    · same_chain
  · rintro c₁ m₁ ⟨⟨-, d0, d1, d2, d3, d4, d5, d6, d13, d14, d16, hdr, kp, sp⟩, hc₁⟩
    have hsum := sum_reflect_cost 87 70 m (fun i ↦ (R i).length)
    rw [hsum] at hc₁
    refine MemSpec.mono (MemSpec.countdown_const (c := 32) (LfPadInv C HS HL ET EI m M R mm)
      (by omega) ?_ ?_ (N := M - m) ?_) ?_
    · rintro i m' ⟨hi, e16, -⟩
      exact ⟨by omega, e16⟩
    · rintro i m₂ ⟨hi, e16, e2, e3, e4, e14, hdr2, kp2, sp2⟩
      have hRt : R (M - (i + 1)) = [] := hpad _ (by omega)
      have hLt : Ls R (M - (i + 1)) = Ls R m := Ls_pad hpad _ (by omega)
      unfold lfPad37
      mstep storeWordDeref_spec (p := HS + (M - (i + 1))) (off := 0) e4 e2
      mstep storeWordDeref_spec (p := HL + (M - (i + 1))) (off := 0) (by cell_read)
        (by cell_read)
      mstep addConstCell_spec (by cell_read)
      mstep addConstCell_spec (by cell_read)
      mlast subConstCell_spec (by cell_read)
      refine ⟨⟨by omega, by cell_read [show i + 1 - 1 = i by omega], ?_, ?_, by cell_read,
        by cell_read, ?_, ?_, ?_⟩, by omega⟩
      · cell_read [show HS + (M - (i + 1)) + 1 = HS + (M - i) by omega]
      · cell_read [show HL + (M - (i + 1)) + 1 = HL + (M - i) by omega]
      · intro t ht
        by_cases hlt : t < M - (i + 1)
        · obtain ⟨a, b, st⟩ := hdr2 t hlt
          have hb := Ls_succ_le hpad t
          refine ⟨by cell_read, by cell_read, st.congr fun j hj ↦ ?_⟩
          rw [lfIds_length] at hj
          exact ⟨by cell_read, by cell_read⟩
        · have e : t = M - (i + 1) := by omega
          subst e
          refine ⟨?_, ?_, ?_⟩
          · rw [hLt]; cell_read
          · rw [hRt]; cell_read
          · rw [hRt]; intro j hj; simp [lfIds, leafEv] at hj
      · keeps_chain
      · same_chain
    · refine ⟨le_rfl, d16, ?_, ?_, ?_, d14, ?_, kp, sp⟩
      · rw [show M - (M - m) = m by omega]; simpa using d2
      · rw [show M - (M - m) = m by omega]; simpa using d3
      · simpa using d4
      · intro t ht
        exact hdr t (by omega)
    · rintro c₂ m₃ ⟨⟨-, -, -, -, e4, -, hdr3, kp3, sp3⟩, hc₂⟩
      refine ⟨fun t ht ↦ hdr3 t (by omega), e4, kp3, sp3, ?_⟩
      have hLs : Ls R m = ∑ i ∈ range m, (R i).length := rfl
      rw [← hLs] at hc₁
      omega

end Leaf

section LevelMath

@[expose] public def cat37 (lv : ℕ → List (ℕ × ℕ)) (k : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range k).flatMap (pairEv lv)

public theorem cat37_zero (lv : ℕ → List (ℕ × ℕ)) : cat37 lv 0 = [] := rfl

public theorem cat37_succ (lv : ℕ → List (ℕ × ℕ)) (k : ℕ) :
    cat37 lv (k + 1) = cat37 lv k ++ pairEv lv k := by
  simp [cat37, List.range_succ, List.flatMap_append]

@[expose] public def lvPair (lv : ℕ → List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  (lv (2 * k)).length + (lv (2 * k + 1)).length

@[expose] public def lvE (lv : ℕ → List (ℕ × ℕ)) (K : ℕ) : ℕ := ∑ k ∈ range K, lvPair lv k

public theorem lvE_succ (lv : ℕ → List (ℕ × ℕ)) (K : ℕ) : lvE lv (K + 1) = lvE lv K + lvPair lv K := by
  unfold lvE; rw [sum_range_succ]

public theorem lvE_mono (lv : ℕ → List (ℕ × ℕ)) {k K : ℕ} (h : k ≤ K) : lvE lv k ≤ lvE lv K := by
  unfold lvE; exact sum_le_sum_of_subset (range_subset_range.mpr h)

public theorem lvE_eq (lv : ℕ → List (ℕ × ℕ)) : ∀ K, lvE lv K = ∑ k ∈ range (2 * K), (lv k).length
  | 0 => rfl
  | K + 1 => by
    rw [lvE_succ, lvE_eq lv K, show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, lvPair]
    ring

public theorem cat37_length_le (lv : ℕ → List (ℕ × ℕ)) : ∀ k, (cat37 lv k).length ≤ lvE lv k
  | 0 => by simp [cat37_zero, lvE]
  | k + 1 => by
    rw [cat37_succ, lvE_succ, List.length_append]
    have := cat37_length_le lv k
    have := mergeEv_length_le (0 : ℕ) (0 : ℕ) (lv (2 * k)) (lv (2 * k + 1))
    unfold pairEv lvPair
    omega

public theorem cat37_prefix (lv : ℕ → List (ℕ × ℕ)) {k : ℕ} :
    ∀ K, k < K → ∃ rest, cat37 lv K = cat37 lv k ++ pairEv lv k ++ rest
  | 0, h => absurd h (by omega)
  | K + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | e
    · obtain ⟨rest, hr⟩ := cat37_prefix lv K h'
      exact ⟨rest ++ pairEv lv K, by rw [cat37_succ, hr]; simp⟩
    · subst e; exact ⟨[], by rw [cat37_succ]; simp⟩

public theorem cat37_getElem (lv : ℕ → List (ℕ × ℕ)) {k K j : ℕ} (hk : k < K)
    (hj : j < (pairEv lv k).length) :
    ∃ h : (cat37 lv k).length + j < (cat37 lv K).length,
      (cat37 lv K)[(cat37 lv k).length + j] = (pairEv lv k)[j] := by
  obtain ⟨rest, hr⟩ := cat37_prefix lv K hk
  have hl : (cat37 lv k).length + j < (cat37 lv K).length := by
    rw [hr]; simp; omega
  refine ⟨hl, ?_⟩
  simp only [hr, List.append_assoc]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by simpa using hj)]
  simp

public theorem cat37_toFinset (lv : ℕ → List (ℕ × ℕ)) : ∀ K,
    ((cat37 lv K).map Prod.snd).toFinset =
      (range K).biUnion fun k ↦ ((pairEv lv k).map Prod.snd).toFinset
  | 0 => by simp [cat37_zero]
  | K + 1 => by
    rw [cat37_succ, List.map_append, List.toFinset_append, cat37_toFinset lv K, Finset.range_add_one,
      biUnion_insert, union_comm]

@[expose] public def lvRecs (lv : ℕ → List (ℕ × ℕ)) (K : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (0, (0, 0)) :: cat37 lv K

@[expose] public def lvA (lv : ℕ → List (ℕ × ℕ)) (K r : ℕ) : ℕ :=
  ((lvRecs lv K).getD r (0, (0, 0))).2.1

@[expose] public def lvB (lv : ℕ → List (ℕ × ℕ)) (K r : ℕ) : ℕ :=
  ((lvRecs lv K).getD r (0, (0, 0))).2.2

public theorem lvRecs_length (lv : ℕ → List (ℕ × ℕ)) (K : ℕ) :
    (lvRecs lv K).length = 1 + (cat37 lv K).length := by
  simp [lvRecs]; omega

public theorem pairs37_dict (lv : ℕ → List (ℕ × ℕ)) (K : ℕ) :
    pairs37 (lvA lv K) (lvB lv K) (1 + (cat37 lv K).length) = dict lv K := by
  rw [← lvRecs_length]
  have key : ∀ l : List (ℕ × (ℕ × ℕ)),
      (range l.length).image (fun r ↦ ((l.getD r (0, (0, 0))).2.1, (l.getD r (0, (0, 0))).2.2)) =
        (l.map Prod.snd).toFinset := by
    intro l
    ext p
    simp only [mem_image, mem_range, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨l[r], List.getElem_mem hr, ?_⟩
      rw [List.getD_eq_getElem _ _ hr]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨r, hr, by rw [List.getD_eq_getElem _ _ hr]⟩
  have := key (lvRecs lv K)
  unfold pairs37 lvA lvB
  rw [this, lvRecs, List.map_cons, List.toFinset_cons, cat37_toFinset]
  rfl

public theorem mergeEv_vals {U : ℕ} (a b : ℕ) (A B : List (ℕ × ℕ)) (ha : a < U) (hb : b < U)
    (hA : ∀ e ∈ A, e.2 < U) (hB : ∀ e ∈ B, e.2 < U) :
    ∀ x ∈ mergeEv a b A B, x.2.1 < U ∧ x.2.2 < U := by
  fun_induction mergeEv a b A B with
  | case1 => simp
  | case2 a b e s ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hA e (by simp), hb⟩
    · exact ih (hA e (by simp)) hb (fun e' h ↦ hA e' (List.mem_cons_of_mem _ h)) hB x hx
  | case3 a b f t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ha, hB f (by simp)⟩
    · exact ih ha (hB f (by simp)) hA (fun f' h ↦ hB f' (List.mem_cons_of_mem _ h)) x hx
  | case4 a b e s f t h ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hA e (by simp), hb⟩
    · exact ih (hA e (by simp)) hb (fun e' h ↦ hA e' (List.mem_cons_of_mem _ h)) hB x hx
  | case5 a b e s f t h h' ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨ha, hB f (by simp)⟩
    · exact ih ha (hB f (by simp)) hA (fun f' h ↦ hB f' (List.mem_cons_of_mem _ h)) x hx
  | case6 a b e s f t h h' ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hA e (by simp), hB f (by simp)⟩
    · exact ih (hA e (by simp)) (hB f (by simp)) (fun e' h ↦ hA e' (List.mem_cons_of_mem _ h))
        (fun f' h ↦ hB f' (List.mem_cons_of_mem _ h)) x hx

public theorem lvRecs_vals {U : ℕ} (lv : ℕ → List (ℕ × ℕ)) (K : ℕ) (hU : 0 < U)
    (vals : ∀ k, k < 2 * K → ∀ x ∈ lv k, x.2 < U) :
    ∀ x ∈ lvRecs lv K, x.2.1 < U ∧ x.2.2 < U := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hU, hU⟩
  · obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp hx
    have hk' := List.mem_range.mp hk
    exact mergeEv_vals 0 0 _ _ hU hU (vals _ (by omega)) (vals _ (by omega)) x hx

public theorem lvAB_node (lv : ℕ → List (ℕ × ℕ)) {k K j : ℕ} (hk : k < K)
    (hj : j < (pairEv lv k).length) :
    (lvA lv K (1 + (cat37 lv k).length + j), lvB lv K (1 + (cat37 lv k).length + j)) =
      (pairEv lv k)[j].2 := by
  obtain ⟨h, e⟩ := cat37_getElem lv hk hj
  unfold lvA lvB lvRecs
  rw [show 1 + (cat37 lv k).length + j = ((cat37 lv k).length + j) + 1 by omega,
    List.getD_cons_succ, List.getD_eq_getElem _ _ h, e]

public theorem shared_ids (lv : ℕ → List (ℕ × ℕ)) {K k k' j j' : ℕ} (hk : k < K) (hk' : k' < K)
    (hj : j < (pairEv lv k).length) (hj' : j' < (pairEv lv k').length) :
    rnk (dict lv K) (pairEv lv k)[j].2 = rnk (dict lv K) (pairEv lv k')[j'].2 ↔
      (pairEv lv k)[j].2 = (pairEv lv k')[j'].2 := by
  have mem : ∀ k₀ j₀ (h₀ : k₀ < K) (hj₀ : j₀ < (pairEv lv k₀).length),
      (pairEv lv k₀)[j₀].2 ∈ dict lv K := fun k₀ j₀ h₀ hj₀ ↦
    mem_insert_of_mem (mem_biUnion.mpr ⟨k₀, mem_range.mpr h₀,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.getElem_mem hj₀, rfl⟩)⟩)
  exact rnk_inj (mem k j hk hj) (mem k' j' hk' hj')

public theorem local_numbering_inconsistent :
    rnk {(0, 0), (1, 0)} (1, 0) = 1 ∧ rnk {(0, 0), (0, 1), (1, 0)} (1, 0) = 2 ∧
      rnk ({(0, 0), (1, 0)} ∪ {(0, 0), (0, 1), (1, 0)}) (1, 0) = 2 := by
  decide

public theorem relabel_lvl (R : ℕ → List (ℕ × ℕ)) (H h k : ℕ) :
    relabel (dict (lvl R H h) (2 ^ (H - (h + 1)))) (pairEv (lvl R H h) k) = lvl R H (h + 1) k :=
  (lvl_succ R H h k).symm

end LevelMath

section Level

variable {w : ℕ}

@[expose] public def lvNodeSetup (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 17) 0 (C + 27))
  (.seq (derefWordCell (C + 18) 0 (C + 28))
  (.seq (derefWordCell (C + 17) 1 (C + 29))
  (.seq (derefWordCell (C + 18) 1 (C + 30))
  (.seq (copyWordCell (C + 28) (C + 1))
  (.seq (copyWordCell (C + 30) (C + 2))
  (.seq (bumpCell C (C + 28) (C + 30) 1)
  (.seq (bumpCell (C + 3) (C + 22) (C + 27) 1)
  (.seq (bumpCell (C + 4) (C + 23) (C + 27) 1)
  (.seq (bumpCell (C + 5) (C + 22) (C + 29) 1)
  (.seq (bumpCell (C + 6) (C + 23) (C + 29) 1)
  (.seq (copyWordCell (C + 31) (C + 7))
  (.seq (copyWordCell (C + 31) (C + 8))
  (.seq (bumpCell (C + 9) (C + 24) (C + 21) 1)
  (.seq (bumpCell (C + 10) (C + 25) (C + 21) 1)
  (.seq (bumpCell (C + 11) (C + 26) (C + 21) 1) (copyWordCell (C + 31) (C + 15)))))))))))))))))

@[expose] public def lvNodeTail (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 21) (C + 19) 0)
  (.seq (storeWordDeref (C + 15) (C + 20) 0)
  (.seq (bumpCell (C + 21) (C + 21) (C + 15) 1)
  (.seq (addConstCell (C + 17) (C + 17) 2)
  (.seq (addConstCell (C + 18) (C + 18) 2)
  (.seq (addConstCell (C + 19) (C + 19) 1)
  (.seq (addConstCell (C + 20) (C + 20) 1) (subConstCell (C + 16) (C + 16) 1)))))))

@[expose] public def lvNode37 (C : ℕ) : Stmt :=
  .seq (lvNodeSetup C) (.seq (merge37 C) (lvNodeTail C))

public theorem lvNodeSetup_spec {C ET EI PT PL PR o hs hl sA lA sB lB : ℕ} {mm : Mem w}
    (fits : C + 32 < 2 ^ w) (fs : hs + 1 < 2 ^ w) (fl : hl + 1 < 2 ^ w) (hsC : C + 32 ≤ hs)
    (hlC : C + 32 ≤ hl)
    (d17 : mm (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w hs)))
    (d18 : mm (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w hl)))
    (rSA : mm (BitVec.ofNat w hs) = some (.word (BitVec.ofNat w sA)))
    (rLA : mm (BitVec.ofNat w hl) = some (.word (BitVec.ofNat w lA)))
    (rSB : mm (BitVec.ofNat w (hs + 1)) = some (.word (BitVec.ofNat w sB)))
    (rLB : mm (BitVec.ofNat w (hl + 1)) = some (.word (BitVec.ofNat w lB)))
    (d21 : mm (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w o)))
    (d22 : mm (BitVec.ofNat w (C + 22)) = some (.word (BitVec.ofNat w ET)))
    (d23 : mm (BitVec.ofNat w (C + 23)) = some (.word (BitVec.ofNat w EI)))
    (d24 : mm (BitVec.ofNat w (C + 24)) = some (.word (BitVec.ofNat w PT)))
    (d25 : mm (BitVec.ofNat w (C + 25)) = some (.word (BitVec.ofNat w PL)))
    (d26 : mm (BitVec.ofNat w (C + 26)) = some (.word (BitVec.ofNat w PR)))
    (d31 : mm (BitVec.ofNat w (C + 31)) = some (.word (BitVec.ofNat w 0))) :
    MemSpec (lvNodeSetup C) mm fun c m' ↦
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (lA + lB))) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w lA)) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w lB)) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (ET + sA))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (EI + sA))) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (ET + sB))) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (EI + sB))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w 0)) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w 0)) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (PT + o))) ∧
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w (PL + o))) ∧
      m' (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w (PR + o))) ∧
      m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w 0)) ∧
      (∀ x, x < 2 ^ w → (x < C ∨ (C + 16 ≤ x ∧ x < C + 27) ∨ C + 31 ≤ x) →
        m' (BitVec.ofNat w x) = mm (BitVec.ofNat w x)) ∧ c = 112 := by
  unfold lvNodeSetup
  mstep derefWordCell_spec (p := hs) (off := 0) d17 rSA
  mstep derefWordCell_spec (p := hl) (off := 0) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := hs) (off := 1) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := hl) (off := 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, fun x hx hc ↦ by cell_read, rfl⟩

public theorem lvNodeTail_spec {C hsp hlp o P i hs hl : ℕ} {mm : Mem w}
    (fits : C + 32 < 2 ^ w) (fsp : hsp < 2 ^ w) (flp : hlp < 2 ^ w) (ne : hsp ≠ hlp)
    (csp : C + 32 ≤ hsp) (clp : C + 32 ≤ hlp)
    (e15 : mm (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w P)))
    (e16 : mm (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w (i + 1))))
    (e17 : mm (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w hs)))
    (e18 : mm (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w hl)))
    (e19 : mm (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w hsp)))
    (e20 : mm (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w hlp)))
    (e21 : mm (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w o))) :
    MemSpec (lvNodeTail C) mm fun c m' ↦
      m' (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w (hs + 2))) ∧
      m' (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w (hl + 2))) ∧
      m' (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w (hsp + 1))) ∧
      m' (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w (hlp + 1))) ∧
      m' (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w (o + P))) ∧
      m' (BitVec.ofNat w hsp) = some (.word (BitVec.ofNat w o)) ∧
      m' (BitVec.ofNat w hlp) = some (.word (BitVec.ofNat w P)) ∧
      (∀ x, x < 2 ^ w → x ≠ hsp → x ≠ hlp → (x < C + 16 ∨ C + 22 ≤ x) →
        m' (BitVec.ofNat w x) = mm (BitVec.ofNat w x)) ∧ c = 52 := by
  unfold lvNodeTail
  mstep storeWordDeref_spec (p := hsp) (off := 0) e21 e19
  mstep storeWordDeref_spec (p := hlp) (off := 0) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨by cell_read [show i + 1 - 1 = i by omega], by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, fun x hx h1 h2 h3 ↦ by cell_read, rfl⟩

@[expose] public def LvLayout (C ET EI HS HL PT HSp HLp PL PR ra rb Jb out Lb Rb ilo ihi K Ein
    cap : ℕ) : Prop :=
  C + 76 ≤ ilo ∧ C + 76 ≤ PT ∧ PT + cap ≤ HSp ∧ HSp + K ≤ HLp ∧ HLp + K ≤ PL ∧
  PL + cap ≤ PR ∧ PR + cap + 1 ≤ ra ∧ ra + cap + 3 ≤ rb ∧ rb + cap + 2 ≤ Jb ∧ Jb + cap ≤ out ∧
  out + 3 * cap ≤ Lb ∧ Lb + cap ≤ Rb ∧ Rb + cap < 2 ^ w ∧
  ilo ≤ ET ∧ ET + Ein ≤ ihi ∧ ilo ≤ EI ∧ EI + Ein ≤ ihi ∧ ilo ≤ HS ∧ HS + 2 * K ≤ ihi ∧
  ilo ≤ HL ∧ HL + 2 * K ≤ ihi ∧ ihi < 2 ^ w ∧ (ihi ≤ PT ∨ Rb + cap ≤ ilo)

@[expose] public def LvIn (m0 : Mem w) (ET EI HS HL K Ein : ℕ) (lv : ℕ → List (ℕ × ℕ))
    (s : ℕ → ℕ) : Prop :=
  ∀ k, k < 2 * K →
    m0 (BitVec.ofNat w (HS + k)) = some (.word (BitVec.ofNat w (s k))) ∧
    m0 (BitVec.ofNat w (HL + k)) = some (.word (BitVec.ofNat w (lv k).length)) ∧
    s k + (lv k).length ≤ Ein ∧ Stream37 m0 (ET + s k) (EI + s k) (lv k)

@[expose] public def LvInv (C ET EI HS HL PT HSp HLp PL PR K cap : ℕ) (lv : ℕ → List (ℕ × ℕ))
    (m0 : Mem w) (i : ℕ) (mm : Mem w) : Prop :=
  i ≤ K ∧
  mm (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w i)) ∧
  mm (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w (HS + 2 * (K - i)))) ∧
  mm (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w (HL + 2 * (K - i)))) ∧
  mm (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w (HSp + (K - i)))) ∧
  mm (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w (HLp + (K - i)))) ∧
  mm (BitVec.ofNat w (C + 21)) =
    some (.word (BitVec.ofNat w (1 + (cat37 lv (K - i)).length))) ∧
  mm (BitVec.ofNat w (C + 22)) = some (.word (BitVec.ofNat w ET)) ∧
  mm (BitVec.ofNat w (C + 23)) = some (.word (BitVec.ofNat w EI)) ∧
  mm (BitVec.ofNat w (C + 24)) = some (.word (BitVec.ofNat w PT)) ∧
  mm (BitVec.ofNat w (C + 25)) = some (.word (BitVec.ofNat w PL)) ∧
  mm (BitVec.ofNat w (C + 26)) = some (.word (BitVec.ofNat w PR)) ∧
  mm (BitVec.ofNat w (C + 31)) = some (.word (BitVec.ofNat w 0)) ∧
  mm (BitVec.ofNat w PL) = some (.word (BitVec.ofNat w 0)) ∧
  mm (BitVec.ofNat w PR) = some (.word (BitVec.ofNat w 0)) ∧
  Recs37 mm (PT + 1) (PL + 1) (PR + 1) (cat37 lv (K - i)) ∧
  (∀ k, k < K - i →
    mm (BitVec.ofNat w (HSp + k)) =
      some (.word (BitVec.ofNat w (1 + (cat37 lv k).length))) ∧
    mm (BitVec.ofNat w (HLp + k)) = some (.word (BitVec.ofNat w (pairEv lv k).length))) ∧
  Keeps (C + 40) PT (PR + cap) m0 mm ∧ Same 0 C m0 mm

public theorem lvNode_step {C ET EI HS HL PT HSp HLp PL PR ra rb Jb out Lb Rb ilo ihi K Ein
    cap : ℕ} {lv : ℕ → List (ℕ × ℕ)} {s : ℕ → ℕ} {m0 mm : Mem w} {i : ℕ}
    (lay : LvLayout (w := w) C ET EI HS HL PT HSp HLp PL PR ra rb Jb out Lb Rb ilo ihi K Ein cap)
    (hcap : lvE lv K + 1 ≤ cap)
    (vals : ∀ k, k < 2 * K → ∀ x ∈ lv k, x.1 < 2 ^ w ∧ x.2 < 2 ^ w)
    (inp : LvIn m0 ET EI HS HL K Ein lv s)
    (hI : LvInv C ET EI HS HL PT HSp HLp PL PR K cap lv m0 (i + 1) mm) :
    MemSpec (lvNode37 C) mm fun c m' ↦ LvInv C ET EI HS HL PT HSp HLp PL PR K cap lv m0 i m' ∧
      c ≤ 167 + 160 * lvPair lv (K - 1 - i) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
    l20, l21, l22, l23⟩ := lay
  obtain ⟨hi, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d31, z0, z1, recs, hdr, kp,
    sp⟩ := hI
  rw [show K - 1 - i = K - (i + 1) by omega]
  have hk : K - (i + 1) < K := by omega
  have h2k : 2 * (K - (i + 1)) < 2 * K := by omega
  have h2k1 : 2 * (K - (i + 1)) + 1 < 2 * K := by omega
  obtain ⟨sA, lA, eA, stA⟩ := inp _ h2k
  obtain ⟨sB, lB, eB, stB⟩ := inp _ h2k1
  have hcl := cat37_length_le lv (K - (i + 1))
  have hEm := lvE_mono lv (show K - (i + 1) + 1 ≤ K by omega)
  rw [lvE_succ] at hEm
  unfold lvPair at hEm ⊢
  have hP : (pairEv lv (K - (i + 1))).length ≤
      (lv (2 * (K - (i + 1)))).length + (lv (2 * (K - (i + 1)) + 1)).length :=
    mergeEv_length_le _ _ _ _
  have rSB : mm (BitVec.ofNat w (HS + 2 * (K - (i + 1)) + 1)) =
      some (.word (BitVec.ofNat w (s (2 * (K - (i + 1)) + 1)))) := by
    rw [kp.read (by omega) (by omega) (by omega), Nat.add_assoc]; exact sB
  have rLB : mm (BitVec.ofNat w (HL + 2 * (K - (i + 1)) + 1)) =
      some (.word (BitVec.ofNat w (lv (2 * (K - (i + 1)) + 1)).length)) := by
    rw [kp.read (by omega) (by omega) (by omega), Nat.add_assoc]; exact lB
  unfold lvNode37
  refine MemSpec.bind (lvNodeSetup_spec (ET := ET) (EI := EI) (PT := PT) (PL := PL) (PR := PR)
    (by omega) (by omega) (by omega) (by omega) (by omega) d17 d18
    (by rw [kp.read (by omega) (by omega) (by omega)]; exact sA)
    (by rw [kp.read (by omega) (by omega) (by omega)]; exact lA) rSB rLB d21 d22 d23 d24 d25 d26
    d31) ?_
  rintro c₁ m₁ ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f15, un1, hc1⟩
  have rd1 : ∀ x, x < 2 ^ w → C + 40 ≤ x → (x < PT ∨ PR + cap ≤ x) →
      m₁ (BitVec.ofNat w x) = m0 (BitVec.ofNat w x) :=
    fun x hx h1 h2 ↦ (un1 x hx (by omega)).trans (kp x hx h1 h2)
  refine MemSpec.bind (merge37_spec (C := C) (AT := ET + s (2 * (K - (i + 1))))
    (AI := EI + s (2 * (K - (i + 1)))) (BT := ET + s (2 * (K - (i + 1)) + 1))
    (BI := EI + s (2 * (K - (i + 1)) + 1)) (OT := PT + (1 + (cat37 lv (K - (i + 1))).length))
    (OL := PL + (1 + (cat37 lv (K - (i + 1))).length))
    (OR := PR + (1 + (cat37 lv (K - (i + 1))).length)) (a0 := 0) (b0 := 0) (ilo := ilo)
    (ihi := ihi) (A := lv (2 * (K - (i + 1)))) (B := lv (2 * (K - (i + 1)) + 1))
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
    (vals _ h2k) (vals _ h2k1) (by omega) (by omega)
    (stA.congr fun j hj ↦ ⟨rd1 _ (by omega) (by omega) (by omega),
      rd1 _ (by omega) (by omega) (by omega)⟩)
    (stB.congr fun j hj ↦ ⟨rd1 _ (by omega) (by omega) (by omega),
      rd1 _ (by omega) (by omega) (by omega)⟩)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f15) ?_
  rintro c₂ m₂ ⟨recsM, cntM, frM, sameM, costM⟩
  have thru : ∀ x, x < 2 ^ w → C + 31 ≤ x →
      (x < PT + (1 + (cat37 lv (K - (i + 1))).length) ∨
        PT + (1 + (cat37 lv (K - (i + 1))).length) + (pairEv lv (K - (i + 1))).length ≤ x) →
      (x < PL + (1 + (cat37 lv (K - (i + 1))).length) ∨
        PL + (1 + (cat37 lv (K - (i + 1))).length) + (pairEv lv (K - (i + 1))).length ≤ x) →
      (x < PR + (1 + (cat37 lv (K - (i + 1))).length) ∨
        PR + (1 + (cat37 lv (K - (i + 1))).length) + (pairEv lv (K - (i + 1))).length ≤ x) →
      m₂ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) :=
    fun x hx h1 h2 h3 h4 ↦ (frM.read hx (by omega) h2 h3 h4).trans (un1 x hx (by omega))
  have ctl : ∀ x, x < 2 ^ w → C + 16 ≤ x → x < C + 27 →
      m₂ (BitVec.ofNat w x) = mm (BitVec.ofNat w x) :=
    fun x hx h1 h2 ↦ (frM.read hx h1 (by omega) (by omega) (by omega)).trans
      (un1 x hx (by omega))
  have oldR : Recs37 m₂ (PT + 1) (PL + 1) (PR + 1) (cat37 lv (K - (i + 1))) :=
    recs.congr fun j hj ↦ ⟨thru _ (by omega) (by omega) (by omega) (by omega) (by omega),
      thru _ (by omega) (by omega) (by omega) (by omega) (by omega),
      thru _ (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  have newR : Recs37 m₂ (PT + 1 + (cat37 lv (K - (i + 1))).length)
      (PL + 1 + (cat37 lv (K - (i + 1))).length) (PR + 1 + (cat37 lv (K - (i + 1))).length)
      (pairEv lv (K - (i + 1))) := by
    rw [Nat.add_assoc PT, Nat.add_assoc PL, Nat.add_assoc PR]; exact recsM
  have allR := oldR.append newR
  rw [← cat37_succ, show K - (i + 1) + 1 = K - i by omega] at allR
  have hcl1 := cat37_length_le lv (K - i)
  have hEm1 := lvE_mono lv (show K - i ≤ K by omega)
  refine MemSpec.mono (lvNodeTail_spec (hsp := HSp + (K - (i + 1))) (hlp := HLp + (K - (i + 1)))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) cntM
    ((ctl _ (by omega) (by omega) (by omega)).trans d16)
    ((ctl _ (by omega) (by omega) (by omega)).trans d17)
    ((ctl _ (by omega) (by omega) (by omega)).trans d18)
    ((ctl _ (by omega) (by omega) (by omega)).trans d19)
    ((ctl _ (by omega) (by omega) (by omega)).trans d20)
    ((ctl _ (by omega) (by omega) (by omega)).trans d21)) ?_
  rintro c₃ m₃ ⟨g16, g17, g18, g19, g20, g21, gsp, glp, un3, hc3⟩
  have post : ∀ x, x < 2 ^ w → C + 22 ≤ x → x ≠ HSp + (K - (i + 1)) →
      x ≠ HLp + (K - (i + 1)) → m₃ (BitVec.ofNat w x) = m₂ (BitVec.ofNat w x) :=
    fun x hx h1 h2 h3 ↦ un3 x hx h2 h3 (Or.inr h1)
  have eo : 1 + (cat37 lv (K - i)).length =
      1 + (cat37 lv (K - (i + 1))).length + (pairEv lv (K - (i + 1))).length := by
    rw [show K - i = K - (i + 1) + 1 by omega, cat37_succ, List.length_append]
    ring
  refine ⟨⟨by omega, g16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · rw [show HS + 2 * (K - i) = HS + 2 * (K - (i + 1)) + 2 by omega]; exact g17
  · rw [show HL + 2 * (K - i) = HL + 2 * (K - (i + 1)) + 2 by omega]; exact g18
  · rw [show HSp + (K - i) = HSp + (K - (i + 1)) + 1 by omega]; exact g19
  · rw [show HLp + (K - i) = HLp + (K - (i + 1)) + 1 by omega]; exact g20
  · rw [eo]; exact g21
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((ctl _ (by omega) (by omega) (by omega)).trans d22)
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((ctl _ (by omega) (by omega) (by omega)).trans d23)
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((ctl _ (by omega) (by omega) (by omega)).trans d24)
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((ctl _ (by omega) (by omega) (by omega)).trans d25)
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((ctl _ (by omega) (by omega) (by omega)).trans d26)
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((thru _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans d31)
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((thru _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans z0)
  · exact (post _ (by omega) (by omega) (by omega) (by omega)).trans
      ((thru _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans z1)
  · refine allR.congr fun j hj ↦ ⟨post _ (by omega) (by omega) (by omega) (by omega),
      post _ (by omega) (by omega) (by omega) (by omega),
      post _ (by omega) (by omega) (by omega) (by omega)⟩
  · intro k hk'
    by_cases hlt : k < K - (i + 1)
    · obtain ⟨a, b⟩ := hdr k hlt
      exact ⟨(post _ (by omega) (by omega) (by omega) (by omega)).trans
          ((thru _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans a),
        (post _ (by omega) (by omega) (by omega) (by omega)).trans
          ((thru _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans b)⟩
    · have e : k = K - (i + 1) := by omega
      subst e
      exact ⟨gsp, glp⟩
  · intro x hx h1 h2
    rw [post x hx (by omega) (by omega) (by omega),
      thru x hx (by omega) (by omega) (by omega) (by omega)]
    exact (un1 x hx (by omega)).symm ▸ (un1 x hx (by omega)).trans (kp x hx h1 h2)
  · intro x hx h1 h2
    rw [un3 x hx (by omega) (by omega) (Or.inl (by omega)), sameM.read hx h1 h2,
      un1 x hx (Or.inl h2)]
    exact sp x hx h1 h2
  · omega

public theorem lvNodes_spec {C ET EI HS HL PT HSp HLp PL PR ra rb Jb out Lb Rb ilo ihi K Ein
    cap : ℕ} {lv : ℕ → List (ℕ × ℕ)} {s : ℕ → ℕ} {m0 mm : Mem w}
    (lay : LvLayout (w := w) C ET EI HS HL PT HSp HLp PL PR ra rb Jb out Lb Rb ilo ihi K Ein cap)
    (hcap : lvE lv K + 1 ≤ cap)
    (vals : ∀ k, k < 2 * K → ∀ x ∈ lv k, x.1 < 2 ^ w ∧ x.2 < 2 ^ w)
    (inp : LvIn m0 ET EI HS HL K Ein lv s)
    (start : LvInv C ET EI HS HL PT HSp HLp PL PR K cap lv m0 K mm) :
    MemSpec (whileCell (C + 16) (lvNode37 C)) mm fun c m' ↦
      LvInv C ET EI HS HL PT HSp HLp PL PR K cap lv m0 0 m' ∧
      c ≤ 171 * K + 160 * lvE lv K + 3 := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, -⟩ := lay'
  refine MemSpec.mono (MemSpec.countdown (LvInv C ET EI HS HL PT HSp HLp PL PR K cap lv m0)
    (fun i ↦ 167 + 160 * lvPair lv (K - 1 - i)) (by omega) ?_ ?_ start) ?_
  · rintro i m' ⟨hi, d16, -⟩
    exact ⟨by omega, d16⟩
  · intro i m' hI
    exact lvNode_step lay hcap vals inp hI
  · rintro c m' ⟨hI, hc⟩
    refine ⟨hI, ?_⟩
    rw [sum_reflect_cost 167 160 K (lvPair lv)] at hc
    unfold lvE
    omega

@[expose] public def level37 (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 31))
  (.seq (storeWordDeref (C + 31) (C + 25) 0)
  (.seq (storeWordDeref (C + 31) (C + 26) 0)
  (.seq (storeConstCell 1 (C + 21))
  (.seq (whileCell (C + 16) (lvNode37 C))
  (.seq (copyWordCell (C + 21) (C + 40))
  (.seq (copyWordCell (C + 25) (C + 42))
  (.seq (copyWordCell (C + 26) (C + 43)) (pairRank37 (C + 40)))))))))

public theorem level37_spec {C ET EI HS HL PT HSp HLp PL PR ra rb Jb out Lb Rb ilo ihi K Ein cap
    U R : ℕ} {lv : ℕ → List (ℕ × ℕ)} {s : ℕ → ℕ} {m0 : Mem w}
    (lay : LvLayout (w := w) C ET EI HS HL PT HSp HLp PL PR ra rb Jb out Lb Rb ilo ihi K Ein cap)
    (hcap : lvE lv K + 1 ≤ cap) (hU : 0 < U)
    (vals : ∀ k, k < 2 * K → ∀ x ∈ lv k, x.1 < 2 ^ w ∧ x.2 < U)
    (room : U * U * (lvE lv K + 1) ≤ 2 ^ R) (digits : R ≤ w)
    (inp : LvIn m0 ET EI HS HL K Ein lv s)
    (c16 : m0 (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w K)))
    (c17 : m0 (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w HS)))
    (c18 : m0 (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w HL)))
    (c19 : m0 (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w HSp)))
    (c20 : m0 (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w HLp)))
    (c22 : m0 (BitVec.ofNat w (C + 22)) = some (.word (BitVec.ofNat w ET)))
    (c23 : m0 (BitVec.ofNat w (C + 23)) = some (.word (BitVec.ofNat w EI)))
    (c24 : m0 (BitVec.ofNat w (C + 24)) = some (.word (BitVec.ofNat w PT)))
    (c25 : m0 (BitVec.ofNat w (C + 25)) = some (.word (BitVec.ofNat w PL)))
    (c26 : m0 (BitVec.ofNat w (C + 26)) = some (.word (BitVec.ofNat w PR)))
    (c41 : m0 (BitVec.ofNat w (C + 41)) = some (.word (BitVec.ofNat w U)))
    (c44 : m0 (BitVec.ofNat w (C + 44)) = some (.word (BitVec.ofNat w R)))
    (c45 : m0 (BitVec.ofNat w (C + 45)) = some (.word (BitVec.ofNat w ra)))
    (c46 : m0 (BitVec.ofNat w (C + 46)) = some (.word (BitVec.ofNat w rb)))
    (c47 : m0 (BitVec.ofNat w (C + 47)) = some (.word (BitVec.ofNat w out)))
    (c54 : m0 (BitVec.ofNat w (C + 54)) = some (.word (BitVec.ofNat w Jb)))
    (c55 : m0 (BitVec.ofNat w (C + 55)) = some (.word (BitVec.ofNat w Lb)))
    (c56 : m0 (BitVec.ofNat w (C + 56)) = some (.word (BitVec.ofNat w Rb))) :
    MemSpec (level37 C) m0 fun c m' ↦
      (∀ k, k < K →
        m' (BitVec.ofNat w (HSp + k)) = some (.word (BitVec.ofNat w (1 + (cat37 lv k).length))) ∧
        m' (BitVec.ofNat w (HLp + k)) = some (.word (BitVec.ofNat w (pairEv lv k).length)) ∧
        Stream37 m' (PT + (1 + (cat37 lv k).length)) (Jb + (1 + (cat37 lv k).length))
          (relabel (dict lv K) (pairEv lv k))) ∧
      m' (BitVec.ofNat w (C + 57)) = some (.word (BitVec.ofNat w (dict lv K).card)) ∧
      (∀ c, c < (dict lv K).card →
        m' (BitVec.ofNat w (Lb + c)) = some (.word (BitVec.ofNat w (unrk (dict lv K) c).1)) ∧
        m' (BitVec.ofNat w (Rb + c)) = some (.word (BitVec.ofNat w (unrk (dict lv K) c).2))) ∧
      m' (BitVec.ofNat w (C + 21)) =
        some (.word (BitVec.ofNat w (1 + (cat37 lv K).length))) ∧
      (cat37 lv K).length ≤ lvE lv K ∧
      Keeps (C + 76) PT (Rb + cap) m0 m' ∧ Same 0 C m0 m' ∧
      c ≤ 171 * K + (20 * lvE lv K + 43) * R + 500 * lvE lv K + 523 := by
  have lay' := lay
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19,
    l20, l21, l22, l23⟩ := lay'
  have hUw : U ≤ 2 ^ w := by
    have h1 : U ≤ U * U * (lvE lv K + 1) :=
      le_trans (le_of_eq (by ring)) (Nat.mul_le_mul (Nat.mul_le_mul_left U hU) (by omega :
        1 ≤ lvE lv K + 1))
    exact le_trans h1 (le_trans room (Nat.pow_le_pow_right (by norm_num) digits))
  have vals' : ∀ k, k < 2 * K → ∀ x ∈ lv k, x.1 < 2 ^ w ∧ x.2 < 2 ^ w := fun k hk x hx ↦
    ⟨(vals k hk x hx).1, lt_of_lt_of_le (vals k hk x hx).2 hUw⟩
  have hcl := cat37_length_le lv K
  unfold level37
  mstep storeConstCell_spec (k := 0) (dst := C + 31) (by omega) (by omega)
  mstep storeWordDeref_spec (p := PL) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := PR) (off := 0) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 1) (dst := C + 21) (by omega) (by omega)
  refine MemSpec.bind (lvNodes_spec lay hcap vals' inp ⟨le_rfl, by cell_read,
    by cell_read [Nat.sub_self, Nat.mul_zero], by cell_read [Nat.sub_self, Nat.mul_zero],
    by cell_read [Nat.sub_self], by cell_read [Nat.sub_self],
    by cell_read [Nat.sub_self, cat37_zero, List.length_nil], by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by rw [Nat.sub_self, cat37_zero]; intro j hj; simp at hj,
    fun k hk ↦ by omega, by keeps_chain, by same_chain⟩) ?_
  rintro c₁ m₁ ⟨⟨-, -, -, -, -, -, d21, -, -, -, d25, d26, -, z0, z1, recs, hdr, kp, sp⟩, hc₁⟩
  rw [Nat.sub_zero] at d21 recs hdr
  have rd1 : ∀ x, x < 2 ^ w → C + 40 ≤ x → x < PT → m₁ (BitVec.ofNat w x) = m0 (BitVec.ofNat w x) :=
    fun x hx h1 h2 ↦ kp.read hx h1 (Or.inl h2)
  have u41 := (rd1 (C + 41) (by omega) (by omega) (by omega)).trans c41
  have u44 := (rd1 (C + 44) (by omega) (by omega) (by omega)).trans c44
  have u45 := (rd1 (C + 45) (by omega) (by omega) (by omega)).trans c45
  have u46 := (rd1 (C + 46) (by omega) (by omega) (by omega)).trans c46
  have u47 := (rd1 (C + 47) (by omega) (by omega) (by omega)).trans c47
  have u54 := (rd1 (C + 54) (by omega) (by omega) (by omega)).trans c54
  have u55 := (rd1 (C + 55) (by omega) (by omega) (by omega)).trans c55
  have u56 := (rd1 (C + 56) (by omega) (by omega) (by omega)).trans c56
  have hrec := lvRecs_vals lv K hU fun k hk x hx ↦ (vals k hk x hx).2
  have hlen := lvRecs_length lv K
  mstep copyWordCell_spec d21
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (pairRank37_spec (C := C + 40) (k := 1 + (cat37 lv K).length) (U := U)
    (R := R) (A := PL) (B := PR) (ra := ra) (rb := rb) (Jb := Jb) (out := out) (Lb := Lb)
    (Rb := Rb) (a := lvA lv K) (b := lvB lv K) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) digits
    (fun r hr ↦ by
      unfold lvA
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (hrec _ (List.getElem_mem _)).1)
    (fun r hr ↦ by
      unfold lvB
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (hrec _ (List.getElem_mem _)).2)
    (le_trans (Nat.mul_le_mul_left _ (by omega)) room)
    (by cell_read) (by cell_read [show C + 40 + 1 = C + 41 by omega])
    (by cell_read [show C + 40 + 2 = C + 42 by omega])
    (by cell_read [show C + 40 + 3 = C + 43 by omega])
    (by cell_read [show C + 40 + 4 = C + 44 by omega])
    (by cell_read [show C + 40 + 5 = C + 45 by omega])
    (by cell_read [show C + 40 + 6 = C + 46 by omega])
    (by cell_read [show C + 40 + 7 = C + 47 by omega])
    (by cell_read [show C + 40 + 14 = C + 54 by omega])
    (by cell_read [show C + 40 + 15 = C + 55 by omega])
    (by cell_read [show C + 40 + 16 = C + 56 by omega])
    (fun r hr ↦ by
      rcases r with _ | j
      · simpa [lvA, lvRecs] using (show _ from by cell_read)
      · have := (recs j (by omega)).2.1
        unfold lvA lvRecs
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)]
        rw [show PL + (j + 1) = PL + 1 + j by omega]
        cell_read)
    (fun r hr ↦ by
      rcases r with _ | j
      · simpa [lvB, lvRecs] using (show _ from by cell_read)
      · have := (recs j (by omega)).2.2
        unfold lvB lvRecs
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)]
        rw [show PR + (j + 1) = PR + 1 + j by omega]
        cell_read)) ?_
  rintro c₂ m₂ ⟨ranks, qc, inv, sa, sb, kr, hc₂⟩
  rw [pairs37_dict] at ranks qc inv
  have keep2 : ∀ x, x < 2 ^ w → C + 76 ≤ x → x < ra - 1 →
      m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := fun x hx h1 h2 ↦ by
    rw [kr.read hx h1 (Or.inl h2)]
    cell_read
  refine ⟨fun k hk ↦ ?_, qc, fun c hc ↦ ?_, ?_, hcl, ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := hdr k hk
    refine ⟨(keep2 _ (by omega) (by omega) (by omega)).trans a,
      (keep2 _ (by omega) (by omega) (by omega)).trans b, fun j hj ↦ ?_⟩
    simp only [relabel, List.length_map] at hj
    obtain ⟨hl, he⟩ := cat37_getElem lv hk hj
    have hab := lvAB_node lv hk hj
    simp only [relabel, List.getElem_map]
    refine ⟨?_, ?_⟩
    · rw [keep2 _ (by omega) (by omega) (by omega)]
      have := (recs _ hl).1
      rw [he, show PT + 1 + ((cat37 lv k).length + j) = PT + (1 + (cat37 lv k).length) + j by
        omega] at this
      exact this
    · have := ranks (1 + (cat37 lv k).length + j) (by omega)
      rw [hab, show Jb + (1 + (cat37 lv k).length + j) = Jb + (1 + (cat37 lv k).length) + j by
        omega] at this
      exact this
  · exact pairRank37_inverse_dense (k := 1 + (cat37 lv K).length) (a := lvA lv K)
      (b := lvB lv K) (fun r hr ↦ by rw [← pairs37_dict] at inv; exact inv r hr)
      (by rw [pairs37_dict]; exact hc) |>.imp (by rw [pairs37_dict]; exact id)
        (by rw [pairs37_dict]; exact id)
  · rw [sa.read (by omega) (by omega) (by omega)]
    cell_read
  · intro x hx h1 h2
    rw [kr.read hx h1 (by omega)]
    rw [show (cellUpdate (cellUpdate (cellUpdate m₁ (C + 40) _) (C + 42) _) (C + 43) _)
      (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) by cell_read]
    rw [kp.read hx (by omega) (by omega)]
  · intro x hx h1 h2
    rw [sa.read hx (by omega) (by omega)]
    rw [show (cellUpdate (cellUpdate (cellUpdate m₁ (C + 40) _) (C + 42) _) (C + 43) _)
      (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) by cell_read]
    rw [sp.read hx h1 h2]
  · have hk20 : 20 * (1 + (cat37 lv K).length) + 23 ≤ 20 * lvE lv K + 43 := by omega
    have hm := Nat.mul_le_mul_right R hk20
    generalize (20 * (1 + (cat37 lv K).length) + 23) * R = X at hc₂ hm
    generalize (20 * lvE lv K + 43) * R = Y at hm ⊢
    omega

end Level

section Glue

variable {w : ℕ}

@[expose] public def selPtr37 {n : ℕ} (L : StaticData74 n) (p : Fin L.count)
    (rowIn : Fin n → List (ℕ × ℕ)) (Ssrc : ℕ) (I : Finset (Fin n)) (t : ℕ) : ℕ :=
  match (cs33 L I)[t]? with
  | some v => ss31Ptr L p rowIn Ssrc v
  | none => 0

public theorem leaf37_dir_of_select {n : ℕ} {L : StaticData74 n} {p : Fin L.count}
    {I : Finset (Fin n)} {rowIn : Fin n → List (ℕ × ℕ)} {Ssrc N : ℕ}
    {m' : Mem (wordWidth 96 n)} (h : BeyondImp037Select.Select37Out L p I rowIn Ssrc N m') :
    ∀ t, t < (cs33 L I).length →
      m' (BitVec.ofNat _ (BeyondImp037Select.sd37 n + 2 * t)) =
          some (.word (BitVec.ofNat _ (selPtr37 L p rowIn Ssrc I t))) ∧
      m' (BitVec.ofNat _ (BeyondImp037Select.sd37 n + 2 * t + 1)) =
          some (.word (BitVec.ofNat _ (selRows (cs33 L I) rowIn t).length)) ∧
      RunPairWords m' (selPtr37 L p rowIn Ssrc I t) (selRows (cs33 L I) rowIn t) := by
  intro t ht
  obtain ⟨-, rows, -⟩ := h
  obtain ⟨-, a, b, c, -⟩ := rows t ht
  unfold selPtr37
  rw [List.getElem?_eq_getElem ht, selRows_of_lt _ _ ht]
  exact ⟨a, b, c⟩

public theorem leaf37_lvIn {R : ℕ → List (ℕ × ℕ)} {m M K H ET EI HS HL : ℕ} {m' : Mem w}
    (hpad : ∀ t, m ≤ t → R t = []) (hK : 2 * K = M)
    (out : ∀ t, t < M →
      m' (BitVec.ofNat w (HS + t)) = some (.word (BitVec.ofNat w (2 * Ls R t))) ∧
      m' (BitVec.ofNat w (HL + t)) = some (.word (BitVec.ofNat w (2 * (R t).length))) ∧
      Stream37 m' (ET + 2 * Ls R t) (EI + 2 * Ls R t) (leafIds R t)) :
    LvIn m' ET EI HS HL K (2 * Ls R m) (lvl R H 0) (fun t ↦ 2 * Ls R t) := by
  intro k hk
  obtain ⟨a, b, c⟩ := out k (by omega)
  have hb := Ls_succ_le hpad k
  refine ⟨a, by rw [lvl_zero_length]; exact b, by simp only [lvl_zero_length]; omega, c⟩

public theorem cat37_length_mono (lv : ℕ → List (ℕ × ℕ)) {k K : ℕ} (h : k ≤ K) :
    (cat37 lv k).length ≤ (cat37 lv K).length := by
  induction K with
  | zero => have : k = 0 := by omega
            subst this; exact le_rfl
  | succ K ih =>
    rcases Nat.eq_or_lt_of_le h with e | lt
    · rw [e]
    · rw [cat37_succ, List.length_append]; have := ih (by omega); omega

public theorem level37_lvIn {lv : ℕ → List (ℕ × ℕ)} {K K' PT Jb HSp HLp : ℕ} {m' : Mem w}
    (hK : 2 * K' = K)
    (out : ∀ k, k < K →
      m' (BitVec.ofNat w (HSp + k)) = some (.word (BitVec.ofNat w (1 + (cat37 lv k).length))) ∧
      m' (BitVec.ofNat w (HLp + k)) = some (.word (BitVec.ofNat w (pairEv lv k).length)) ∧
      Stream37 m' (PT + (1 + (cat37 lv k).length)) (Jb + (1 + (cat37 lv k).length))
        (relabel (dict lv K) (pairEv lv k))) :
    LvIn m' PT Jb HSp HLp K' (1 + (cat37 lv K).length)
      (fun k ↦ relabel (dict lv K) (pairEv lv k)) (fun k ↦ 1 + (cat37 lv k).length) := by
  intro k hk
  obtain ⟨a, b, c⟩ := out k (by omega)
  have hm := cat37_length_mono lv (show k + 1 ≤ K by omega)
  rw [cat37_succ, List.length_append] at hm
  refine ⟨a, by simpa [relabel] using b, by simp only [relabel, List.length_map]; omega, c⟩

public theorem level37_lvl (R : ℕ → List (ℕ × ℕ)) (H h k : ℕ) :
    relabel (dict (lvl R H h) (2 ^ (H - (h + 1)))) (pairEv (lvl R H h) k) = lvl R H (h + 1) k ∧
      dict (lvl R H h) (2 ^ (H - (h + 1))) = dictAt R H h :=
  ⟨relabel_lvl R H h k, rfl⟩

public theorem lvE_lvl_le {R : ℕ → List (ℕ × ℕ)} {m H h : ℕ} (hpad : ∀ i, m ≤ i → R i = [])
    (hm : m ≤ 2 ^ H) (hh : h + 1 ≤ H) : lvE (lvl R H h) (2 ^ (H - (h + 1))) ≤ 2 * Ls R m := by
  rw [lvE_eq, show 2 * 2 ^ (H - (h + 1)) = 2 ^ (H - h) by
    rw [← pow_succ']; congr 1; omega]
  exact level_records_le hpad hm (by omega)

public theorem level37_cost_le {K e R c : ℕ}
    (h : c ≤ 171 * K + (20 * e + 43) * R + 500 * e + 523) :
    c ≤ 523 * (K + (e + 1) * (R + 1)) := by
  nlinarith

end Glue

section Controls

public theorem an1_empty_level (K : ℕ) :
    cat37 (fun _ ↦ []) K = [] ∧ dict (fun _ ↦ []) K = {(0, 0)} ∧
      0 < 1 + (cat37 (fun _ ↦ []) K).length := by
  have hc : cat37 (fun _ ↦ []) K = [] := by
    simp [cat37, pairEv, mergeEv]
  refine ⟨hc, ?_, by simp⟩
  ext p
  simp [dict, pairEv, mergeEv]

public theorem an2_empty_row : lfIds [] = [] := rfl

public theorem an3_closing (N : ℕ) : lfIds [(0, N)] = [(0, 1), (N, 0)] := by
  simp [lfIds, leafEv]

public theorem an4_simultaneous :
    mergeEv 0 0 (lfIds [(1, 2)]) (lfIds [(0, 1)]) = [(0, (0, 1)), (1, (1, 0)), (2, (0, 0))] ∧
    naiveMergeEv 0 0 (lfIds [(1, 2)]) (lfIds [(0, 1)]) =
      [(0, (0, 1)), (1, (1, 1)), (1, (1, 0)), (2, (0, 0))] := by
  refine ⟨?_, ?_⟩ <;> simp [lfIds, leafEv, mergeEv, naiveMergeEv]

end Controls

end BeyondImp037Level

#print axioms BeyondImp037Level.Frame3.refl
#print axioms BeyondImp037Level.Frame3.trans
#print axioms BeyondImp037Level.Frame3.read
#print axioms BeyondImp037Level.Frame3.update
#print axioms BeyondImp037Level.Frame3.keeps
#print axioms BeyondImp037Level.Recs37.snoc
#print axioms BeyondImp037Level.Recs37.congr
#print axioms BeyondImp037Level.Recs37.append
#print axioms BeyondImp037Level.mergeEv_lt
#print axioms BeyondImp037Level.mergeEv_gt
#print axioms BeyondImp037Level.mergeEv_eq
#print axioms BeyondImp037Level.MgInv.scratch
#print axioms BeyondImp037Level.mgEmitA_step
#print axioms BeyondImp037Level.mgEmitB_step
#print axioms BeyondImp037Level.mgEmitAB_step
#print axioms BeyondImp037Level.mgBody_step
#print axioms BeyondImp037Level.merge37_spec
#print axioms BeyondImp037Level.leafIds_eq
#print axioms BeyondImp037Level.leafEv_append
#print axioms BeyondImp037Level.lfIds_snoc
#print axioms BeyondImp037Level.lfIds_length
#print axioms BeyondImp037Level.Stream37.congr
#print axioms BeyondImp037Level.Stream37.snoc2
#print axioms BeyondImp037Level.runPairWords_get
#print axioms BeyondImp037Level.lfRuns_spec
#print axioms BeyondImp037Level.Ls_succ
#print axioms BeyondImp037Level.Ls_mono
#print axioms BeyondImp037Level.Ls_pad
#print axioms BeyondImp037Level.lfRow_step
#print axioms BeyondImp037Level.Ls_zero
#print axioms BeyondImp037Level.Ls_succ_le
#print axioms BeyondImp037Level.sum_reflect_cost
#print axioms BeyondImp037Level.leaf37_spec
#print axioms BeyondImp037Level.cat37_zero
#print axioms BeyondImp037Level.cat37_succ
#print axioms BeyondImp037Level.lvE_succ
#print axioms BeyondImp037Level.lvE_mono
#print axioms BeyondImp037Level.lvE_eq
#print axioms BeyondImp037Level.cat37_length_le
#print axioms BeyondImp037Level.cat37_prefix
#print axioms BeyondImp037Level.cat37_getElem
#print axioms BeyondImp037Level.cat37_toFinset
#print axioms BeyondImp037Level.lvRecs_length
#print axioms BeyondImp037Level.pairs37_dict
#print axioms BeyondImp037Level.mergeEv_vals
#print axioms BeyondImp037Level.lvRecs_vals
#print axioms BeyondImp037Level.lvAB_node
#print axioms BeyondImp037Level.shared_ids
#print axioms BeyondImp037Level.local_numbering_inconsistent
#print axioms BeyondImp037Level.relabel_lvl
#print axioms BeyondImp037Level.lvNodeSetup_spec
#print axioms BeyondImp037Level.lvNodeTail_spec
#print axioms BeyondImp037Level.lvNode_step
#print axioms BeyondImp037Level.lvNodes_spec
#print axioms BeyondImp037Level.level37_spec
#print axioms BeyondImp037Level.leaf37_dir_of_select
#print axioms BeyondImp037Level.leaf37_lvIn
#print axioms BeyondImp037Level.cat37_length_mono
#print axioms BeyondImp037Level.level37_lvIn
#print axioms BeyondImp037Level.level37_lvl
#print axioms BeyondImp037Level.lvE_lvl_le
#print axioms BeyondImp037Level.level37_cost_le
#print axioms BeyondImp037Level.an1_empty_level
#print axioms BeyondImp037Level.an2_empty_row
#print axioms BeyondImp037Level.an3_closing
#print axioms BeyondImp037Level.an4_simultaneous
