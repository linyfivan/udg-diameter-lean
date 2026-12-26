module

public import Piece74RestrictLogicAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def piece74KeysBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 12) 0 (C + 14))
  (.seq (bumpCell (C + 15) (C + 1) (C + 14) 1)
  (.seq (derefWordCell (C + 15) 0 (C + 15))
  (.seq (storeWordDeref (C + 15) (C + 13) 0)
  (.seq (addConstCell (C + 12) (C + 12) 1)
  (.seq (addConstCell (C + 13) (C + 13) 1) (subConstCell (C + 11) (C + 11) 1))))))

@[expose] public def piece74KeysGather (C : ℕ) : Stmt :=
  whileCell (C + 11) (piece74KeysBody C)

public theorem piece74KeysGather_spec {w n C labBase ordBase outBase len : ℕ} {m : Mem w}
    (label : Fin n → ℕ) (xs : List (Fin n)) (hlen : xs.length = len)
    (labAbove : C + 16 ≤ labBase) (labBelow : labBase + n ≤ outBase)
    (ordAbove : C + 16 ≤ ordBase) (ordBelow : ordBase + len ≤ outBase)
    (fits : outBase + len < 2 ^ w)
    (countCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w len)))
    (labCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w labBase)))
    (ordCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w ordBase)))
    (outCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w outBase)))
    (labWords : PositionWords labBase ((List.finRange n).map label) m)
    (ordWords : PositionWords ordBase (xs.map Fin.val) m) :
    MemSpec (piece74KeysGather C) m fun k m' ↦
      PositionWords outBase (xs.map label) m' ∧
      Keeps (C + 16) outBase (outBase + len) m m' ∧ Same 0 (C + 11) m m' ∧
      k ≤ 51 * len + 3 := by
  unfold piece74KeysGather
  refine MemSpec.mono (MemSpec.countdown_const (c := 47)
    (fun i m' ↦ i ≤ len ∧ m' (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w (ordBase + (len - i)))) ∧
      m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (outBase + (len - i)))) ∧
      (∀ s (y : Fin n), xs[s]? = some y → s < len - i →
        m' (BitVec.ofNat w (outBase + s)) = some (.word (BitVec.ofNat w (label y)))) ∧
      Keeps (C + 16) outBase (outBase + len) m m' ∧ Same 0 (C + 11) m m')
    (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, hq, done, f, same⟩
    have ht : len - (i + 1) < len := by omega
    set t := len - (i + 1) with tdef
    have tl : t < xs.length := by omega
    obtain ⟨x, hx⟩ : ∃ x, xs[t] = x := ⟨_, rfl⟩
    have xLt := x.isLt
    have hl : m₁ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w labBase)) :=
      (same.read (by omega) (by omega) (by omega)).trans labCell
    have ordRead : m₁ (BitVec.ofNat w (ordBase + t + 0)) =
        some (.word (BitVec.ofNat w x.val)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
      have := ordWords t (by simpa using tl)
      simpa [hx] using this
    have labRead : m₁ (BitVec.ofNat w (labBase + x.val)) =
        some (.word (BitVec.ofNat w (label x))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]
      have := labWords x.val (by simp)
      simpa using this
    unfold piece74KeysBody
    mstep derefWordCell_spec hp ordRead
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (v := BitVec.ofNat w (label x)) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show ordBase + t + 1 = ordBase + (len - i) by omega]
    · cell_read [show outBase + t + 1 = outBase + (len - i) by omega]
    · intro s y hy hs
      by_cases hst : s < t
      · have := done s y hy hst
        cell_read
      · have st : s = t := by omega
        subst st
        have yx : y = x := by
          rw [List.getElem?_eq_getElem tl, hx] at hy
          exact (Option.some.inj hy).symm
        subst yx
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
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
      exact same
  · simp only [Nat.sub_self, Nat.add_zero]
    exact ⟨le_rfl, countCell, ordCell, outCell, fun s y _ hs ↦ absurd hs (Nat.not_lt_zero _),
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, f, same⟩, hk⟩
    refine ⟨?_, f, same, by omega⟩
    intro j hj
    have hj' : j < xs.length := by simpa using hj
    have := done j xs[j] (List.getElem?_eq_getElem hj') (by omega)
    simpa using this

@[expose] public def piece74KeysSetup (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 6) (C + 4) C 1)
  (.seq (bumpCell (C + 7) (C + 6) C 1)
  (.seq (bumpCell (C + 8) (C + 7) C 3)
  (.seq (bumpCell (C + 9) (C + 8) C 3)
  (.seq (bumpCell (C + 10) (C + 9) (C + 5) 2)
  (.seq (copyWordCell (C + 7) 8)
  (.seq (copyWordCell (C + 9) 9)
  (.seq (copyWordCell (C + 8) 10)
  (.seq (copyWordCell (C + 10) 12)
  (.seq (copyWordCell (C + 9) 13)
  (.seq (copyWordCell C 14) (copyWordCell (C + 4) 15)))))))))))

public theorem piece74KeysSetup_spec {w C c a K : ℕ} {m : Mem w}
    (header : 16 ≤ C) (ctrl : C + 16 < 2 ^ w)
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w c)))
    (keyCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w a)))
    (boundCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w K))) :
    MemSpec (piece74KeysSetup C) m fun k m' ↦
      m' (BitVec.ofNat w 8) = some (.word (BitVec.ofNat w (a + 2 * c))) ∧
      m' (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w (a + 8 * c))) ∧
      m' (BitVec.ofNat w 10) = some (.word (BitVec.ofNat w (a + 5 * c))) ∧
      m' (BitVec.ofNat w 12) = some (.word (BitVec.ofNat w (a + 8 * c + 2 * K))) ∧
      m' (BitVec.ofNat w 13) = some (.word (BitVec.ofNat w (a + 8 * c))) ∧
      m' (BitVec.ofNat w 14) = some (.word (BitVec.ofNat w c)) ∧
      m' (BitVec.ofNat w 15) = some (.word (BitVec.ofNat w a)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (a + c))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (a + 2 * c))) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (a + 5 * c))) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (a + 8 * c))) ∧
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w (a + 8 * c + 2 * K))) ∧
      (∀ i, i < 2 ^ w → (i < 8 ∨ i = 11 ∨ (16 ≤ i ∧ i < C + 6) ∨ C + 11 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k = 73 := by
  have eI : a + 2 * c = a + c + c := by omega
  have eJ : a + 5 * c = a + c + c + 3 * c := by omega
  have eT : a + 8 * c = a + c + c + 3 * c + 3 * c := by omega
  have eP : a + 8 * c + 2 * K = a + c + c + 3 * c + 3 * c + 2 * K := by omega
  rw [eP, eT, eJ, eI]
  unfold piece74KeysSetup
  mstep bumpCell_spec (mult := 1) keyCell countCell
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, ?_, rfl⟩
  intro i fi hi
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def piece74KeysPrep (C ordSlot outSlot : ℕ) : Stmt :=
  .seq (copyWordCell C (C + 11))
  (.seq (copyWordCell ordSlot (C + 12)) (copyWordCell outSlot (C + 13)))

public theorem piece74KeysPrep_spec {w C ordSlot outSlot c o q : ℕ} {m : Mem w}
    (ctrl : C + 13 < 2 ^ w) (ordBelow : ordSlot < C + 11) (outBelow : outSlot < C + 11)
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w c)))
    (ordCell : m (BitVec.ofNat w ordSlot) = some (.word (BitVec.ofNat w o)))
    (outCell : m (BitVec.ofNat w outSlot) = some (.word (BitVec.ofNat w q))) :
    MemSpec (piece74KeysPrep C ordSlot outSlot) m (Writes 12
      (cellUpdate (cellUpdate (cellUpdate m (C + 11) (.word (BitVec.ofNat w c)))
        (C + 12) (.word (BitVec.ofNat w o))) (C + 13) (.word (BitVec.ofNat w q)))) := by
  unfold piece74KeysPrep
  mstep copyWordCell_spec countCell
  mstep copyWordCell_spec (v := BitVec.ofNat w o) (by cell_read)
  mlast copyWordCell_spec (v := BitVec.ofNat w q) (by cell_read)
  exact ⟨rfl, rfl⟩

@[expose] public def piece74Keys (C : ℕ) : Stmt :=
  .seq (piece74KeysSetup C)
  (.seq (piece74KeysPrep C (C + 2) (C + 4))
  (.seq (piece74KeysGather C)
  (.seq (piece74KeysPrep C (C + 3) (C + 6)) (piece74KeysGather C))))

public theorem piece74Keys_spec {w n C labBase ordA ordB a K : ℕ} {m : Mem w}
    (source target : Fin n ≃ Fin n) (R : Finset (Fin n)) (label : Fin n → ℕ)
    (header : 16 ≤ C)
    (labAbove : C + 16 ≤ labBase) (labBelow : labBase + n ≤ a)
    (ordAAbove : C + 16 ≤ ordA) (ordABelow : ordA + R.card ≤ a)
    (ordBAbove : C + 16 ≤ ordB) (ordBBelow : ordB + R.card ≤ a)
    (fits : a + 8 * R.card + 2 * K < 2 ^ w)
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w R.card)))
    (labCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w labBase)))
    (ordACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w ordA)))
    (ordBCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w ordB)))
    (keyCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w a)))
    (boundCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w K)))
    (labWords : PositionWords labBase ((List.finRange n).map label) m)
    (ordAWords : PositionWords ordA ((restrictOrder source R).map Fin.val) m)
    (ordBWords : PositionWords ordB ((restrictOrder target R).map Fin.val) m) :
    MemSpec (piece74Keys C) m fun k m' ↦
      PositionWords a (rankedSignatureKeys (label ∘ restrictAt source R) (Equiv.refl _)) m' ∧
      PositionWords (a + R.card)
        (rankedSignatureKeys (label ∘ restrictAt source R) (transferOrder source target R)) m' ∧
      m' (BitVec.ofNat w 8) = some (.word (BitVec.ofNat w (a + 2 * R.card))) ∧
      m' (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w (a + 8 * R.card))) ∧
      m' (BitVec.ofNat w 10) = some (.word (BitVec.ofNat w (a + 5 * R.card))) ∧
      m' (BitVec.ofNat w 12) = some (.word (BitVec.ofNat w (a + 8 * R.card + 2 * K))) ∧
      m' (BitVec.ofNat w 13) = some (.word (BitVec.ofNat w (a + 8 * R.card))) ∧
      m' (BitVec.ofNat w 14) = some (.word (BitVec.ofNat w R.card)) ∧
      m' (BitVec.ofNat w 15) = some (.word (BitVec.ofNat w a)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (a + R.card))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (a + 2 * R.card))) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (a + 5 * R.card))) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (a + 8 * R.card))) ∧
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w (a + 8 * R.card + 2 * K))) ∧
      Same 0 8 m m' ∧ Same 11 12 m m' ∧ Same 16 C m m' ∧ Same C (C + 6) m m' ∧
      Keeps (C + 16) a (a + 2 * R.card) m m' ∧ k ≤ 102 * R.card + 103 := by
  have lenA : (restrictOrder source R).length = R.card := restrictOrder_length source R
  have lenB : (restrictOrder target R).length = R.card := restrictOrder_length target R
  unfold piece74Keys
  refine MemSpec.bind (piece74KeysSetup_spec header (by omega) countCell keyCell boundCell) ?_
  rintro k₀ m₀ ⟨h8, h9, h10, h12, h13, h14, h15, c6, c7, c8, c9, c10, fr₀, rfl⟩
  have rd₀ : ∀ i, i < 2 ^ w → (C ≤ i ∧ i < C + 6 ∨ C + 16 ≤ i) →
      m₀ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := fun i fi hi ↦ fr₀ i fi (by omega)
  have z₀ : m₀ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w R.card)) :=
    (rd₀ C (by omega) (by omega)).trans countCell
  have l₀ : m₀ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w labBase)) :=
    (rd₀ (C + 1) (by omega) (by omega)).trans labCell
  have oA₀ : m₀ (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w ordA)) :=
    (rd₀ (C + 2) (by omega) (by omega)).trans ordACell
  have oB₀ : m₀ (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w ordB)) :=
    (rd₀ (C + 3) (by omega) (by omega)).trans ordBCell
  have a₀ : m₀ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w a)) :=
    (rd₀ (C + 4) (by omega) (by omega)).trans keyCell

  refine MemSpec.bind (piece74KeysPrep_spec (by omega) (by omega) (by omega) z₀ oA₀ a₀) ?_
  rintro k₁ m₁ ⟨rfl, rfl⟩
  refine MemSpec.bind (piece74KeysGather_spec (len := R.card) (labBase := labBase)
    (ordBase := ordA) (outBase := a) label (restrictOrder source R) lenA
    labAbove (by omega) ordAAbove ordABelow (by omega) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) ?_ ?_) ?_
  · intro j hj
    have hj' : j < n := by simpa using hj
    have := labWords j hj
    rw [← rd₀ (labBase + j) (by omega) (by omega)] at this
    cell_read
  · intro j hj
    have hj' : j < R.card := by simpa [lenA] using hj
    have := ordAWords j hj
    rw [← rd₀ (ordA + j) (by omega) (by omega)] at this
    cell_read
  rintro k₂ m₂ ⟨outA, f₂, same₂, cost₂⟩
  have back₂ : ∀ i, i < 2 ^ w → i < C + 11 → m₂ (BitVec.ofNat w i) = m₀ (BitVec.ofNat w i) := by
    intro i fi hi
    rw [same₂.read fi (by omega) hi]
    simp (disch := omega) only [cellUpdate_other]
  have high₂ : ∀ i, i < 2 ^ w → C + 16 ≤ i → i < a →
      m₂ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
    intro i fi ci hi
    rw [f₂.read fi ci (Or.inl hi)]
    simp (disch := omega) only [cellUpdate_other]
    exact rd₀ i fi (by omega)

  refine MemSpec.bind (piece74KeysPrep_spec (by omega) (by omega) (by omega)
    ((back₂ C (by omega) (by omega)).trans z₀) ((back₂ (C + 3) (by omega) (by omega)).trans oB₀)
    ((back₂ (C + 6) (by omega) (by omega)).trans c6)) ?_
  rintro k₃ m₃ ⟨rfl, rfl⟩
  have l₂ : m₂ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w labBase)) :=
    (back₂ (C + 1) (by omega) (by omega)).trans l₀
  refine MemSpec.mono (piece74KeysGather_spec (len := R.card) (labBase := labBase)
    (ordBase := ordB) (outBase := a + R.card) label (restrictOrder target R) lenB
    labAbove (by omega) ordBAbove (by omega) (by omega) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) ?_ ?_) ?_
  · intro j hj
    have hj' : j < n := by simpa using hj
    have := labWords j hj
    rw [← high₂ (labBase + j) (by omega) (by omega) (by omega)] at this
    cell_read
  · intro j hj
    have hj' : j < R.card := by simpa [lenB] using hj
    have := ordBWords j hj
    rw [← high₂ (ordB + j) (by omega) (by omega) (by omega)] at this
    cell_read
  rintro k₄ m₄ ⟨outB, f₄, same₄, cost₄⟩
  have low : ∀ i, i < 2 ^ w → i < C + 11 → m₄ (BitVec.ofNat w i) = m₀ (BitVec.ofNat w i) := by
    intro i fi hi
    rw [same₄.read fi (by omega) hi]
    simp (disch := omega) only [cellUpdate_other]
    exact back₂ i fi hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [rankedSignatureKeys_refl]
    intro j hj
    have hj' : j < R.card := by simpa [lenA] using hj
    rw [f₄.read (by omega) (by omega) (Or.inl (by omega))]
    simp (disch := omega) only [cellUpdate_other]
    exact outA j hj
  · rw [rankedSignatureKeys_transferOrder]
    exact outB
  · rw [low _ (by omega) (by omega)]; exact h8
  · rw [low _ (by omega) (by omega)]; exact h9
  · rw [low _ (by omega) (by omega)]; exact h10
  · rw [low _ (by omega) (by omega)]; exact h12
  · rw [low _ (by omega) (by omega)]; exact h13
  · rw [low _ (by omega) (by omega)]; exact h14
  · rw [low _ (by omega) (by omega)]; exact h15
  · rw [low _ (by omega) (by omega)]; exact c6
  · rw [low _ (by omega) (by omega)]; exact c7
  · rw [low _ (by omega) (by omega)]; exact c8
  · rw [low _ (by omega) (by omega)]; exact c9
  · rw [low _ (by omega) (by omega)]; exact c10
  · intro i fi lo hi
    rw [low i fi (by omega)]
    exact fr₀ i fi (by omega)
  · intro i fi lo hi
    rw [low i fi (by omega)]
    exact fr₀ i fi (by omega)
  · intro i fi lo hi
    rw [low i fi (by omega)]
    exact fr₀ i fi (by omega)
  · intro i fi lo hi
    rw [low i fi (by omega)]
    exact fr₀ i fi (by omega)
  · intro i fi ci wi
    rw [f₄.read fi ci (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    rw [f₂.read fi ci (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    exact rd₀ i fi (by omega)

public theorem piece74Keys_pieceRegion {n labBase ordA ordB a K : ℕ} {m : Mem (wordWidth 96 n)}
    (source target : Fin n ≃ Fin n) (R : Finset (Fin n)) (label : Fin n → ℕ)
    (labIn : regionBase n .views ≤ labBase) (labEnd : labBase + n ≤ regionBase n .views + seg n)
    (ordAIn : regionBase n .piece ≤ ordA) (ordABelow : ordA + R.card ≤ a)
    (ordBIn : regionBase n .piece ≤ ordB) (ordBBelow : ordB + R.card ≤ a)
    (pieceEnd : a + 8 * R.card + 2 * K < regionBase n .piece + seg n)
    (countCell : m (BitVec.ofNat _ 128) = some (.word (BitVec.ofNat _ R.card)))
    (labCell : m (BitVec.ofNat _ (128 + 1)) = some (.word (BitVec.ofNat _ labBase)))
    (ordACell : m (BitVec.ofNat _ (128 + 2)) = some (.word (BitVec.ofNat _ ordA)))
    (ordBCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (BitVec.ofNat _ ordB)))
    (keyCell : m (BitVec.ofNat _ (128 + 4)) = some (.word (BitVec.ofNat _ a)))
    (boundCell : m (BitVec.ofNat _ (128 + 5)) = some (.word (BitVec.ofNat _ K)))
    (labWords : PositionWords labBase ((List.finRange n).map label) m)
    (ordAWords : PositionWords ordA ((restrictOrder source R).map Fin.val) m)
    (ordBWords : PositionWords ordB ((restrictOrder target R).map Fin.val) m) :
    MemSpec (piece74Keys 128) m fun k m' ↦
      PositionWords a (rankedSignatureKeys (label ∘ restrictAt source R) (Equiv.refl _)) m' ∧
      PositionWords (a + R.card)
        (rankedSignatureKeys (label ∘ restrictAt source R) (transferOrder source target R)) m' ∧
      m' (BitVec.ofNat _ 8) = some (.word (BitVec.ofNat _ (a + 2 * R.card))) ∧
      m' (BitVec.ofNat _ 9) = some (.word (BitVec.ofNat _ (a + 8 * R.card))) ∧
      m' (BitVec.ofNat _ 10) = some (.word (BitVec.ofNat _ (a + 5 * R.card))) ∧
      m' (BitVec.ofNat _ 12) = some (.word (BitVec.ofNat _ (a + 8 * R.card + 2 * K))) ∧
      m' (BitVec.ofNat _ 13) = some (.word (BitVec.ofNat _ (a + 8 * R.card))) ∧
      m' (BitVec.ofNat _ 14) = some (.word (BitVec.ofNat _ R.card)) ∧
      m' (BitVec.ofNat _ 15) = some (.word (BitVec.ofNat _ a)) ∧
      m' (BitVec.ofNat _ (128 + 6)) = some (.word (BitVec.ofNat _ (a + R.card))) ∧
      m' (BitVec.ofNat _ (128 + 7)) = some (.word (BitVec.ofNat _ (a + 2 * R.card))) ∧
      m' (BitVec.ofNat _ (128 + 8)) = some (.word (BitVec.ofNat _ (a + 5 * R.card))) ∧
      m' (BitVec.ofNat _ (128 + 9)) = some (.word (BitVec.ofNat _ (a + 8 * R.card))) ∧
      m' (BitVec.ofNat _ (128 + 10)) = some (.word (BitVec.ofNat _ (a + 8 * R.card + 2 * K))) ∧
      Same 0 8 m m' ∧ Same 11 12 m m' ∧ Same 16 128 m m' ∧ Same 128 (128 + 6) m m' ∧
      Same 160 256 m m' ∧
      Keeps (128 + 16) a (a + 2 * R.card) m m' ∧ k ≤ 102 * R.card + 103 := by
  have low := low_le_seg n
  have zero : regionBase n .lowStack = 0 := by simp [regionBase, segBase, Region74.index]
  have views : regionBase n .lowStack + seg n ≤ regionBase n .views :=
    regionBase_le (by decide)
  have piece : regionBase n .views + seg n ≤ regionBase n .piece :=
    regionBase_le (by decide)
  have top := regionBase_add_lt (n := n) .piece
    (a := a + 8 * R.card + 2 * K - regionBase n .piece) (by omega)
  refine MemSpec.mono (piece74Keys_spec source target R label (by omega) (by omega) (by omega)
    (by omega) ordABelow (by omega) ordBBelow (by omega) countCell labCell ordACell ordBCell
    keyCell boundCell labWords ordAWords ordBWords) ?_
  rintro k m' ⟨kA, kB, h8, h9, h10, h12, h13, h14, h15, c6, c7, c8, c9, c10, s0, s11, s16, sC, f,
    cost⟩
  exact ⟨kA, kB, h8, h9, h10, h12, h13, h14, h15, c6, c7, c8, c9, c10, s0, s11, s16, sC,
    f.same (by omega) (Or.inl (by omega)), f, cost⟩

public theorem piece74Keys_descriptorPremises {s n K : ℕ} (sample : Fin s → Bool)
    (matrix : Fin s → Fin n → Bool) (label : Fin n → ℕ) (source target : Fin n ≃ Fin n)
    (R : Finset (Fin n))
    (exactKey : ∀ x y, label x = label y ↔ SameSignature sample matrix x y)
    (srcRespects : Respects sample (fun i r ↦ matrix i (source.symm r)))
    (dstRespects : Respects sample (fun i r ↦ matrix i (target.symm r)))
    (range : ∀ x, label x < K) :
    (∀ x y, (label ∘ restrictAt source R) x = (label ∘ restrictAt source R) y ↔
      SameSignature sample (fun i j ↦ matrix i (restrictAt source R j)) x y) ∧
    Respects sample (fun i x ↦
      (fun i j ↦ matrix i (restrictAt source R j)) i ((Equiv.refl (Fin R.card)).symm x)) ∧
    Respects sample (fun i x ↦
      (fun i j ↦ matrix i (restrictAt source R j)) i ((transferOrder source target R).symm x)) ∧
    (∀ x, (label ∘ restrictAt source R) x < K) :=
  ⟨restrictAt_exactKey source R sample matrix label exactKey,
    restrictOrder_respects source R sample matrix srcRespects,
    transferOrder_respects source target R sample matrix dstRespects,
    fun _ ↦ range _⟩

#print axioms piece74KeysGather_spec
#print axioms piece74KeysSetup_spec
#print axioms piece74KeysPrep_spec
#print axioms piece74Keys_spec
#print axioms piece74Keys_pieceRegion
#print axioms piece74Keys_descriptorPremises

end BaselineAudit
