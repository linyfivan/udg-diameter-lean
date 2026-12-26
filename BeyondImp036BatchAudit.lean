module

public import BeyondImp036OrdBuildAudit
public import BeyondImp035CallAudit
public import BeyondImp035Step11Audit
public import BeyondImp035TypeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Batch

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5

section Layout

@[expose] public def lay36W (n : ℕ) : ℕ := cv33BaseVal n 0

@[expose] public def lay36Mem (n : ℕ) : ℕ := lay36Sample n + n

@[expose] public def scan36Writes (n a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 60) ∨ (lay36W n ≤ a ∧ a < lay36W n + n) ∨ (lay36Mem n ≤ a ∧ a < lay36Mem n + n)

public theorem lay36_facts (n : ℕ) :
    lay36W n = 28 * seg n + 64 ∧ lay33Route n = 28 * seg n + 3 * n + 64 ∧
    lay33KW n = 28 * seg n + 4 * n + 64 ∧ lay33BW n = 28 * seg n + 5 * n + 64 ∧
    lay36Sample n = 28 * seg n + 6 * n + 64 ∧ lay36Mem n = 28 * seg n + 7 * n + 64 ∧
    lay33X n = 28 * seg n ∧ lay33Draws n = 27 * seg n ∧ lay31OrdRec n = 28 * seg n ∧
    512 * n + 1024 ≤ seg n ∧ 37 * seg n < 2 ^ wordWidth 96 n := by
  have F := lay33_facts n
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
  · unfold lay36W cv33BaseVal; omega
  · unfold lay33KW; omega
  · unfold lay33BW; omega
  · unfold lay36Sample lay33BW; omega
  · unfold lay36Mem lay36Sample lay33BW; omega

end Layout

section ScanLoop

variable {n : ℕ}

private theorem bt_eval_eq {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a = b then 1 else 0))) := by
  rw [evalWordBinary_eq_ofNat ha hb, ss31_bitWord]
  simp

public theorem cs33_get_cnt (L : StaticData74 n) (I : Finset (Fin n)) (i : Fin n)
    (hi : L.member i ∈ I) :
    ∃ h : ss31Cnt L I i < (cs33 L I).length, (cs33 L I)[ss31Cnt L I i] = L.member i := by
  have hc : L.member i ∈ cs33 L I := (mem_cs33 L I _).2 hi
  have e := ss33_idxOf L I hc
  simp only [Equiv.symm_apply_apply] at e
  have hl : (cs33 L I).idxOf (L.member i) < (cs33 L I).length := List.idxOf_lt_length_of_mem hc
  refine ⟨e ▸ hl, ?_⟩
  have := List.getElem_idxOf hl
  simp only [e] at this
  exact this

@[expose] public def sc36A : Stmt :=
  .seq (derefWordCell 48 0 54) (.seq (derefWordCell 49 0 55) (wordOpCells .eq 56 55 53))

@[expose] public def sc36B : Stmt :=
  .seq (mulCells 56 56 57) (.seq (storeWordDeref 56 50 0) (.seq (wordOpCells .add 58 51 52)
  (.seq (storeWordDeref 54 58 0) (.seq (wordOpCells .add 52 52 56) (.seq (addConstCell 48 48 1)
  (.seq (addConstCell 49 49 1) (.seq (addConstCell 50 50 1) (subConstCell 47 47 1))))))))

@[expose] public def sc36Body (tst : Stmt) : Stmt := .seq sc36A (.seq tst sc36B)

@[expose] public def scW (W M a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 60) ∨ (W ≤ a ∧ a < W + n) ∨ (M ≤ a ∧ a < M + n)

@[expose] public def Sc36Inv (L : StaticData74 n) (I : Finset (Fin n)) (ps K mb RT W M : ℕ)
    (c43 c44 c45 : ℕ) (m₀ : Mem (wordWidth 96 n)) (r : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ K ∧ Holds m 47 r ∧ Holds m 48 (mb + (ps + (K - r))) ∧ Holds m 49 (RT + (ps + (K - r))) ∧
  Holds m 50 (W + (ps + (K - r))) ∧ Holds m 51 M ∧ Holds m 52 (ss31Cnt L I (ps + (K - r))) ∧
  Holds m 53 3 ∧ Holds m 43 c43 ∧ Holds m 44 c44 ∧ Holds m 45 c45 ∧
  (∀ i : Fin n, ps ≤ (i : ℕ) → (i : ℕ) < ps + (K - r) →
    Holds m (W + i) (if L.member i ∈ I then 1 else 0)) ∧
  (∀ c (hc : c < (cs33 L I).length), c < ss31Cnt L I (ps + (K - r)) →
    Holds m (M + c) ((cs33 L I)[c]).val) ∧
  FrameOn (scW (n := n) W M) m₀ m

public structure Sc36Hyp (L : StaticData74 n) (p : Fin L.count) (I S : Finset (Fin n))
    (rc : Fin n → ℕ) (mb RT W M : ℕ) (tst : Stmt) (c43 c44 c45 : ℕ) (m₀ : Mem (wordWidth 96 n)) :
    Prop where
  piece : ∀ i : Fin n, L.member i ∈ L.piece p ↔
    L.pieceStart p ≤ (i : ℕ) ∧ (i : ℕ) < L.pieceStart p + (L.piece p).card
  sub : I ⊆ L.piece p
  cntLe : ∀ k, k ≤ (L.piece p).card → ss31Cnt L I (L.pieceStart p + k) ≤ k
  mem : ∀ i : Fin n, Holds m₀ (mb + i) (L.member i)
  route : ∀ i : Fin n, L.member i ∈ L.piece p → Holds m₀ (RT + i) (rc i) ∧ rc i ≤ 3
  sel : ∀ i : Fin n, L.member i ∈ L.piece p → (L.member i ∈ I ↔ rc i = 3 ∧ L.member i ∈ S)
  lay : 256 ≤ mb ∧ mb + n ≤ W ∧ W + n ≤ RT ∧ RT + n ≤ M ∧ M + n < 2 ^ wordWidth 96 n
  test : ∀ (m : Mem (wordWidth 96 n)) (v : Fin n), FrameOn (scW (n := n) W M) m₀ m →
    Holds m 43 c43 → Holds m 44 c44 → Holds m 45 c45 → Holds m 54 v →
    MemSpec tst m fun k m' ↦ Holds m' 57 (if v ∈ S then 1 else 0) ∧
      FrameOn (fun a ↦ 57 ≤ a ∧ a < 60) m m' ∧ k ≤ 60

set_option maxHeartbeats 4000000 in
public theorem sc36Body_spec {L : StaticData74 n} {p : Fin L.count} {I S : Finset (Fin n)}
    {rc : Fin n → ℕ} {mb RT W M : ℕ} {tst : Stmt} {c43 c44 c45 : ℕ}
    {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (H : Sc36Hyp L p I S rc mb RT W M tst c43 c44 c45 m₀)
    (inv : Sc36Inv L I (L.pieceStart p) (L.piece p).card mb RT W M c43 c44 c45 m₀ (r + 1) m) :
    MemSpec (sc36Body tst) m fun k m' ↦
      Sc36Inv L I (L.pieceStart p) (L.piece p).card mb RT W M c43 c44 c45 m₀ r m' ∧ k ≤ 140 := by
  obtain ⟨hr, c47, c48, c49, c50, c51, c52, c53, c43', c44', c45', words, list, F⟩ := inv
  obtain ⟨l1, l2, l3, l4, l5⟩ := H.lay
  have hbig := word_big n
  have PS := L.pieceStart_add_card_le p
  set ps := L.pieceStart p with hps
  set K := (L.piece p).card with hK
  set i := ps + (K - (r + 1)) with hidef
  have hin : i < n := by omega
  set ii : Fin n := ⟨i, hin⟩ with hiidef
  have hP : L.member ii ∈ L.piece p := (H.piece ii).2 ⟨by simp only [ii]; omega, by simp only [ii]; omega⟩
  obtain ⟨hR, hrc⟩ := H.route ii hP
  set v := L.member ii with hvdef
  have hv := v.isLt
  have cntLe := H.cntLe (K - (r + 1)) (by omega)
  set cnt := ss31Cnt L I i with hcnt
  have mi := holds_frame F (H.mem ii) (by simp only [ii]; omega) (fun w ↦ by
    unfold scW at w; simp only [ii] at w; omega)
  have ri := holds_frame F hR (by simp only [ii]; omega) (fun w ↦ by
    unfold scW at w; simp only [ii] at w; omega)
  simp only [ii] at mi ri
  unfold Holds at c47 c48 c49 c50 c51 c52 c53 mi ri
  unfold sc36Body

  refine MemSpec.bind (Q₁ := fun k m₁ ↦ m₁ = cellUpdate (cellUpdate (cellUpdate m 54
      (.word (BitVec.ofNat _ v))) 55 (.word (BitVec.ofNat _ (rc ii))))
      56 (.word (BitVec.ofNat _ (if rc ii = 3 then 1 else 0))) ∧ k = 21) ?_ ?_
  · unfold sc36A
    mstep derefWordCell_spec (off := 0) (dst := 54) (p := mb + i) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (off := 0) (dst := 55) (p := RT + i) (by cell_read) (by cell_read)
    mlast wordOpCells_spec (dst := 56) (by cell_read) (by cell_read)
      (bt_eval_eq (a := rc ii) (b := 3) (by omega) (by omega))
    exact ⟨rfl, rfl⟩
  rintro k₁ m₁ ⟨rfl, rfl⟩
  have F₁ : FrameOn (scW (n := n) W M) m₀ (cellUpdate (cellUpdate (cellUpdate m 54
      (.word (BitVec.ofNat _ v))) 55 (.word (BitVec.ofNat _ (rc ii))))
      56 (.word (BitVec.ofNat _ (if rc ii = 3 then 1 else 0)))) := by
    refine FrameOn.update (FrameOn.update (FrameOn.update F ?_ ?_) ?_ ?_) ?_ ?_ <;>
      first | omega | (unfold scW; omega)

  refine MemSpec.bind (H.test _ v F₁ (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds])) ?_
  rintro k₂ m₂ ⟨t57, F₂, hk₂⟩
  have R2 : ∀ a x, a < 57 ∨ 60 ≤ a → a < 2 ^ wordWidth 96 n →
      Holds (cellUpdate (cellUpdate (cellUpdate m 54 (.word (BitVec.ofNat _ v))) 55
        (.word (BitVec.ofNat _ (rc ii)))) 56
        (.word (BitVec.ofNat _ (if rc ii = 3 then 1 else 0)))) a x → Holds m₂ a x :=
    fun a x h fa hh ↦ holds_frame F₂ hh fa (by omega)
  have d47 := R2 47 (r + 1) (by omega) (by omega) (by cell_read [Holds])
  have d48 := R2 48 _ (by omega) (by omega) (by cell_read [Holds])
  have d49 := R2 49 _ (by omega) (by omega) (by cell_read [Holds])
  have d50 := R2 50 _ (by omega) (by omega) (by cell_read [Holds])
  have d51 := R2 51 _ (by omega) (by omega) (by cell_read [Holds])
  have d52 := R2 52 _ (by omega) (by omega) (by cell_read [Holds])
  have d53 := R2 53 _ (by omega) (by omega) (by cell_read [Holds])
  have d43 := R2 43 _ (by omega) (by omega) (by cell_read [Holds])
  have d44 := R2 44 _ (by omega) (by omega) (by cell_read [Holds])
  have d45 := R2 45 _ (by omega) (by omega) (by cell_read [Holds])
  have d54 := R2 54 v (by omega) (by omega) (by cell_read [Holds])
  have d56 := R2 56 _ (by omega) (by omega) (by cell_read [Holds])
  have F₂' : FrameOn (scW (n := n) W M) m₀ m₂ := F₁.trans (F₂.mono fun a h ↦ by unfold scW; omega)
  have R12 : ∀ a x, a < 54 ∨ 60 ≤ a → a < 2 ^ wordWidth 96 n → Holds m a x → Holds m₂ a x :=
    fun a x h fa hh ↦ R2 a x (by omega) fa (by
      simp (disch := omega) only [Holds, cellUpdate_other]; exact hh)
  set b : ℕ := (if rc ii = 3 then 1 else 0) * (if v ∈ S then 1 else 0) with hb
  have hbI : b = if v ∈ I then 1 else 0 := by
    have hsel : v ∈ I ↔ rc ii = 3 ∧ v ∈ S := H.sel ii hP
    by_cases h3 : v ∈ I
    · obtain ⟨h1, h2⟩ := hsel.1 h3
      simp only [hb, h1, h2, h3, ite_true]
    · have hn : ¬ (rc ii = 3 ∧ v ∈ S) := fun h ↦ h3 (hsel.2 h)
      by_cases h1 : rc ii = 3
      · have h2 : v ∉ S := fun h2 ↦ hn ⟨h1, h2⟩
        simp only [hb, h1, h2, h3, ite_true, ite_false]
      · simp only [hb, h1, h3, ite_false, zero_mul]
  have hb1 : b ≤ 1 := by
    rw [hbI]
    by_cases h3 : v ∈ I
    · simp only [h3, ite_true]; omega
    · simp only [h3, ite_false]; omega
  unfold Holds at d47 d48 d49 d50 d51 d52 d53 d43 d44 d45 d54 d56 t57
  unfold sc36B
  mstep mulCells_spec (dst := 56) d56 t57
  rw [← hb]
  mstep storeWordDeref_spec (off := 0) (p := W + i) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 58) (r := BitVec.ofNat _ (M + cnt)) (by cell_read) (by cell_read)
    (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep storeWordDeref_spec (off := 0) (p := M + cnt) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 52) (a := BitVec.ofNat _ cnt) (b := BitVec.ofNat _ b)
    (r := BitVec.ofNat _ (cnt + b)) (by cell_read)
    (by simp (disch := omega) only [cellUpdate_other, cellUpdate_same])
    (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep addConstCell_spec (dst := 48) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 49) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 50) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 47) (k := 1) (by cell_read)) ?_
  rintro c m' ⟨rfl, rfl⟩
  have ecnt : ss31Cnt L I (ps + (K - r)) = cnt + b := by
    have e1 : ps + (K - r) = i + 1 := by omega
    rw [e1, ss31Cnt_succ L I i hin, hbI]
  refine ⟨⟨by omega, by vr_val, ?_, ?_, ?_, by vr_read d51, ?_, by vr_read d53, by vr_read d43,
    by vr_read d44, by vr_read d45, ?_, ?_, ?_⟩, by omega⟩
  · vr_val
  · vr_val
  · vr_val
  · rw [ecnt]; vr_val
  ·
    intro i' l u
    by_cases e : (i' : ℕ) = i
    · have ei : i' = ii := Fin.ext e
      subst ei
      show Holds _ (W + i) (if v ∈ I then 1 else 0)
      rw [← hbI]
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
    · have := words i' l (by omega)
      have hl := i'.isLt
      have h' := R12 _ _ (by omega) (by omega) this
      unfold Holds at h'
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact h'
  ·
    intro c hc hcl
    rw [ecnt] at hcl
    by_cases e : c = cnt
    · subst e
      have hI' : v ∈ I := by
        by_contra hn
        have : b = 0 := by rw [hbI]; simp [hn]
        omega
      obtain ⟨hlen, hget⟩ := cs33_get_cnt L I ii hI'
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
      rw [show (cs33 L I)[ss31Cnt L I i] = (cs33 L I)[ss31Cnt L I (ii : ℕ)] from rfl, hget]
    · have := list c hc (by omega)
      have hcl' : c < (cs33 L I).length := hc
      have := cs33_length L I
      have h' := R12 _ _ (by omega) (by omega) (list c hc (by omega))
      unfold Holds at h'
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact h'
  · refine F₂'.trans ?_
    unfold scW
    vr_frame

public theorem ss31Cnt_block_top (L : StaticData74 n) (p : Fin L.count) {I : Finset (Fin n)}
    (hI : I ⊆ L.piece p) (hP : ∀ i : Fin n, L.member i ∈ L.piece p ↔
      L.pieceStart p ≤ (i : ℕ) ∧ (i : ℕ) < L.pieceStart p + (L.piece p).card) :
    ss31Cnt L I (L.pieceStart p + (L.piece p).card) = I.card := by
  unfold ss31Cnt
  congr 1
  rw [filter_eq_self]
  intro u hu
  have := (hP (L.member.symm u)).1 (by simpa using hI hu)
  exact this.2

public theorem sc36Loop_spec {L : StaticData74 n} {p : Fin L.count} {I S : Finset (Fin n)}
    {rc : Fin n → ℕ} {mb RT W M : ℕ} {tst : Stmt} {c43 c44 c45 : ℕ}
    {m₀ : Mem (wordWidth 96 n)} (H : Sc36Hyp L p I S rc mb RT W M tst c43 c44 c45 m₀)
    (inv : Sc36Inv L I (L.pieceStart p) (L.piece p).card mb RT W M c43 c44 c45 m₀
      (L.piece p).card m₀) :
    MemSpec (whileCell 47 (sc36Body tst)) m₀ fun k m' ↦
      (∀ i : Fin n, L.member i ∈ L.piece p → Holds m' (W + i) (if L.member i ∈ I then 1 else 0)) ∧
      (∀ c (hc : c < (cs33 L I).length), Holds m' (M + c) ((cs33 L I)[c]).val) ∧
      Holds m' 52 I.card ∧ FrameOn (scW (n := n) W M) m₀ m' ∧
      k ≤ 144 * (L.piece p).card + 3 := by
  have hbig := word_big n
  have PS := L.pieceStart_add_card_le p
  refine MemSpec.mono (MemSpec.countdown_const (c := 140)
    (Sc36Inv L I (L.pieceStart p) (L.piece p).card mb RT W M c43 c44 c45 m₀) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ sc36Body_spec H h) (N := (L.piece p).card) inv) ?_
  rintro k m' ⟨⟨-, -, -, -, -, -, c52, -, -, -, -, words, list, F⟩, hk⟩
  have eK : L.pieceStart p + ((L.piece p).card - 0) = L.pieceStart p + (L.piece p).card := by
    omega
  refine ⟨fun i hi ↦ words i ((H.piece i).1 hi).1 (by rw [eK]; exact ((H.piece i).1 hi).2),
    fun c hc ↦ list c hc ?_, ?_, F, by omega⟩
  · rw [eK, ss31Cnt_block_top L p H.sub H.piece]; rw [cs33_length] at hc; exact hc
  · rw [eK, ss31Cnt_block_top L p H.sub H.piece] at c52; exact c52

end ScanLoop

section Scan

variable {n : ℕ}

@[expose] public def sc36Setup : Stmt :=
  .seq (addConstCell 40 227 16) (.seq (addConstCell 41 193 1) (.seq (bumpCell 42 40 41 3)
  (.seq (bumpCell 46 40 41 7) (.seq (wordOpCells .add 46 46 178) (.seq (derefWordCell 46 0 46)
  (.seq (bumpCell 47 40 41 8) (.seq (wordOpCells .add 47 47 178) (.seq (derefWordCell 47 0 47)
  (.seq (wordOpCells .add 48 42 46) (.seq (bumpCell 49 212 193 3) (.seq (addConstCell 49 49 64)
  (.seq (wordOpCells .add 49 49 46) (.seq (addConstCell 50 212 64) (.seq (wordOpCells .add 50 50 46)
  (.seq (bumpCell 51 212 193 7) (.seq (addConstCell 51 51 64) (.seq (storeConstCell 0 52)
    (storeConstCell 3 53))))))))))))))))))

@[expose] public def scan36 (setT tst : Stmt) : Stmt :=
  .seq sc36Setup (.seq setT (whileCell 47 (sc36Body tst)))

@[expose] public def setTD (gC : ℕ) : Stmt :=
  .seq (bumpCell 43 40 41 5) (.seq (storeConstCell 0 44) (copyWordCell gC 45))

@[expose] public def tstD : Stmt :=
  .seq (wordOpCells .add 57 43 54) (.seq (derefWordCell 57 0 57) (wordOpCells .eq 57 57 45))

@[expose] public def setTS : Stmt :=
  .seq (bumpCell 43 40 41 5) (.seq (bumpCell 44 40 41 18) (copyWordCell 198 45))

@[expose] public def tstS : Stmt :=
  .seq (wordOpCells .add 57 43 54) (.seq (derefWordCell 57 0 57) (.seq (wordOpCells .add 57 44 57)
  (.seq (derefWordCell 57 0 57) (.seq (mulCells 57 57 45) (wordOpCells .le 57 57 193)))))

@[expose] public def BatchWords36 (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ i : Fin n, L.member i ∈ L.piece p → Holds m (lay36W n + i) (if L.member i ∈ I then 1 else 0)

@[expose] public def MemList36 (L : StaticData74 n) (I : Finset (Fin n))
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ c (hc : c < (cs33 L I).length), Holds m (lay36Mem n + c) ((cs33 L I)[c]).val

@[expose] public def ScanOut36 (L : StaticData74 n) (p : Fin L.count) (I : Finset (Fin n))
    (m : Mem (wordWidth 96 n)) : Prop :=
  BatchWords36 L p I m ∧ MemList36 L I m ∧ Holds m 52 I.card

public theorem mem_hBatch_route (ctx : Section74Context n) (L : StaticData74 n) (D j τ : ℕ)
    (p : Fin L.count) (b : Option (Fin L.G)) {v : Fin n} (hv : v ∈ L.piece p) :
    v ∈ hBatch ctx L D j τ p b ↔
      routeCode33 (route33 ctx L j τ p v) = 3 ∧ batchOf L D v = b := by
  rw [mem_hBatch, mem_routeSet33]
  constructor
  · rintro ⟨⟨-, -, e⟩, hb⟩
    exact ⟨by rw [e]; rfl, hb⟩
  · rintro ⟨e, hb⟩
    have e' : route33 ctx L j τ p v = .h := routeCode33_injective (e.trans rfl)
    exact ⟨⟨hv, route33_not_bd ctx L j τ p (by decide) e', e'⟩, hb⟩

public theorem batchOf_none_iff (L : StaticData74 n) (D : ℕ) (v : Fin n) :
    batchOf L D v = none ↔ L.groupSize (L.grpOf v) * D ^ 2 ≤ n := by
  have e : DenseGrp L D (L.grpOf v) ↔ n < L.groupSize (L.grpOf v) * D ^ 2 := Iff.rfl
  unfold batchOf
  by_cases h : DenseGrp L D (L.grpOf v)
  · simp only [h, ↓reduceIte]; have := e.1 h; constructor <;> intro hh
    · exact absurd hh (by simp)
    · omega
  · simp only [h, ↓reduceIte]; have := mt e.2 h; constructor <;> intro <;> first | omega | trivial

set_option maxHeartbeats 4000000 in

public theorem sc36Setup_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n) {p : Fin L.count}
    (c178 : Holds m 178 p) :
    MemSpec sc36Setup m fun k m' ↦
      Holds m' 40 (regionBase n .staticData + 16) ∧ Holds m' 41 (n + 1) ∧
      Holds m' 47 (L.piece p).card ∧
      Holds m' 48 (regionBase n .staticData + stVec n 3 + L.pieceStart p) ∧
      Holds m' 49 (lay33Route n + L.pieceStart p) ∧ Holds m' 50 (lay36W n + L.pieceStart p) ∧
      Holds m' 51 (lay36Mem n) ∧ Holds m' 52 0 ∧ Holds m' 53 3 ∧
      FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m' ∧ k ≤ 160 := by
  obtain ⟨eW, eR, -, -, -, eM, -, -, eO, hseg, big⟩ := lay36_facts n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have hbig := word_big n
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have dO : Holds m 212 (lay31OrdRec n) := dx.2.1
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have a7 : regionBase n .staticData + 16 + 7 * (n + 1) + (p : ℕ) + 0 =
      regionBase n .staticData + stVec n 7 + p := by rw [sv]; ring
  have a8 : regionBase n .staticData + 16 + 8 * (n + 1) + (p : ℕ) + 0 =
      regionBase n .staticData + stVec n 8 + p := by rw [sv]; ring
  have r7 := st.pStart p
  have r8 := st.pSize p
  rw [← a7] at r7
  rw [← a8] at r8
  unfold Holds at dN dS dO c178 r7 r8
  unfold sc36Setup
  mstep addConstCell_spec (dst := 40) (k := 16) (by cell_read)
  mstep addConstCell_spec (dst := 41) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 42) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 46) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 46)
    (r := BitVec.ofNat _ (regionBase n .staticData + 16 + 7 * (n + 1) + (p : ℕ)))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 46) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 8) (dst := 47) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 47)
    (r := BitVec.ofNat _ (regionBase n .staticData + 16 + 8 * (n + 1) + (p : ℕ)))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 47) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 48)
    (r := BitVec.ofNat _ (regionBase n .staticData + 16 + 3 * (n + 1) + L.pieceStart p))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep bumpCell_spec (mult := 3) (dst := 49) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 49) (k := 64) (by cell_read)
  mstep wordOpCells_spec (dst := 49)
    (r := BitVec.ofNat _ (lay31OrdRec n + 3 * n + 64 + L.pieceStart p))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep addConstCell_spec (dst := 50) (k := 64) (by cell_read)
  mstep wordOpCells_spec (dst := 50)
    (r := BitVec.ofNat _ (lay31OrdRec n + 64 + L.pieceStart p))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep bumpCell_spec (mult := 7) (dst := 51) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 51) (k := 64) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 52)
  mlast storeConstCell_spec (k := 3) (dst := 53)
  refine ⟨by vr_val, by vr_val, by vr_val, ?_, ?_, ?_, ?_, by vr_val, by vr_val, by vr_frame,
    by omega⟩
  · rw [sv]; vr_val
  · vr_val
  · vr_val
  · vr_val

set_option maxHeartbeats 8000000 in

public theorem scan36_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n) {p : Fin L.count}
    (c178 : Holds m 178 p) {j τ : ℕ} (words : RouteWords33 ctx L j τ p (lay33Route n) m)
    {I S : Finset (Fin n)} (hIP : I ⊆ L.piece p)
    (hsel : ∀ v ∈ L.piece p, v ∈ I ↔ routeCode33 (route33 ctx L j τ p v) = 3 ∧ v ∈ S)
    {setT tst : Stmt} {c43 c44 c45 cT : ℕ}
    (hset : ∀ m₁ : Mem (wordWidth 96 n), FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m₁ →
      Holds m₁ 40 (regionBase n .staticData + 16) → Holds m₁ 41 (n + 1) →
      MemSpec setT m₁ fun k m₂ ↦ Holds m₂ 43 c43 ∧ Holds m₂ 44 c44 ∧ Holds m₂ 45 c45 ∧
        FrameOn (fun a ↦ 43 ≤ a ∧ a < 46) m₁ m₂ ∧ k ≤ cT)
    (htst : ∀ (m₁ : Mem (wordWidth 96 n)) (v : Fin n), Static74 m₁ ctx L → Holds m₁ 193 n →
      Holds m₁ 43 c43 → Holds m₁ 44 c44 → Holds m₁ 45 c45 → Holds m₁ 54 v →
      MemSpec tst m₁ fun k m₂ ↦ Holds m₂ 57 (if v ∈ S then 1 else 0) ∧
        FrameOn (fun a ↦ 57 ≤ a ∧ a < 60) m₁ m₂ ∧ k ≤ 60) :
    MemSpec (scan36 setT tst) m fun k m' ↦
      ScanOut36 L p I m' ∧ FrameOn (scan36Writes n) m m' ∧
        k ≤ 144 * (L.piece p).card + cT + 163 := by
  obtain ⟨eW, eR, -, -, -, eM, -, -, eO, hseg, big⟩ := lay36_facts n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hbig := word_big n
  have PS := L.pieceStart_add_card_le p
  have c193 : Holds m 193 n := st.dirs.dir.1
  have e3 : stVec n 3 = 3 * n + 19 := by unfold stVec; ring
  unfold scan36
  refine MemSpec.bind (sc36Setup_spec st dx c178) ?_
  rintro k₁ m₁ ⟨a40, a41, a47, a48, a49, a50, a51, a52, a53, F₁, hk₁⟩
  refine MemSpec.bind (hset m₁ F₁ a40 a41) ?_
  rintro k₂ m₂ ⟨b43, b44, b45, F₂, hk₂⟩
  have F₁₂ : FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m₂ := F₁.trans (F₂.mono fun a h ↦ by omega)
  have R : ∀ a x, a < 40 ∨ 60 ≤ a → a < 2 ^ wordWidth 96 n → Holds m a x → Holds m₂ a x :=
    fun a x h f hh ↦ holds_frame F₁₂ hh f (by omega)
  have R2 : ∀ a x, a < 43 ∨ 46 ≤ a → a < 256 → Holds m₁ a x → Holds m₂ a x :=
    fun a x h h' hh ↦ holds_frame F₂ hh (by omega) (by omega)
  have hH : Sc36Hyp L p I S (fun i ↦ routeCode33 (route33 ctx L j τ p (L.member i)))
      (regionBase n .staticData + stVec n 3) (lay33Route n) (lay36W n) (lay36Mem n) tst
      c43 c44 c45 m₂ := by
    refine ⟨fun i ↦ (L.mem_piece).trans (ss31_block L st.valid p i), hIP,
      ss33Cnt_le L st.valid hIP, fun i ↦ ?_, fun i hi ↦ ⟨?_, ?_⟩, fun i hi ↦ hsel _ hi, ?_, ?_⟩
    · have := i.isLt
      exact R _ _ (by omega) (by omega) (st.member i)
    · have := i.isLt
      exact R _ _ (by omega) (by omega) (words i hi)
    · cases route33 ctx L j τ p (L.member i) <;> simp [routeCode33]
    · omega
    · intro m₃ v F c43' c44' c45' c54
      have F' : FrameOn (fun a ↦ a < 192 ∨ regionBase n .labels ≤ a) m m₃ :=
        (F₁₂.mono fun a h ↦ Or.inl (by omega)).trans
          (F.mono fun a h ↦ by unfold scW at h; omega)
      exact htst m₃ v (go31_static_of_frame st F') (holds_frame F' c193 (by omega) (by omega))
        c43' c44' c45' c54
  have inv : Sc36Inv L I (L.pieceStart p) (L.piece p).card (regionBase n .staticData + stVec n 3)
      (lay33Route n) (lay36W n) (lay36Mem n) c43 c44 c45 m₂ (L.piece p).card m₂ := by
    have e0 : (L.piece p).card - (L.piece p).card = 0 := Nat.sub_self _
    unfold Sc36Inv
    rw [e0, Nat.add_zero]
    refine ⟨le_rfl, R2 _ _ (by omega) (by omega) a47, R2 _ _ (by omega) (by omega) a48, R2 _ _ (by omega) (by omega) a49,
      R2 _ _ (by omega) (by omega) a50, R2 _ _ (by omega) (by omega) a51, ?_, R2 _ _ (by omega) (by omega) a53, b43, b44, b45,
      fun i l u ↦ by omega, fun c hc hc' ↦ by
        rw [(ss33Cnt_block L st.valid hIP).1] at hc'; omega,
      fun _ _ _ ↦ rfl⟩
    rw [(ss33Cnt_block L st.valid hIP).1]
    exact R2 _ _ (by omega) (by omega) a52
  refine MemSpec.mono (sc36Loop_spec hH inv) ?_
  rintro k₃ m₃ ⟨w₃, l₃, c₃, F₃, hk₃⟩
  refine ⟨⟨w₃, l₃, c₃⟩, (F₁₂.mono fun a h ↦ Or.inl h).trans (F₃.mono fun a h ↦ by
    unfold scW at h; omega), by omega⟩

public theorem setTD_spec {gC g : ℕ} {m : Mem (wordWidth 96 n)} (hg : 60 ≤ gC ∧ gC < 256)
    (c40 : Holds m 40 (regionBase n .staticData + 16)) (c41 : Holds m 41 (n + 1))
    (cg : Holds m gC g) :
    MemSpec (setTD gC) m fun k m' ↦ Holds m' 43 (regionBase n .staticData + stVec n 5) ∧
      Holds m' 44 0 ∧ Holds m' 45 g ∧ FrameOn (fun a ↦ 43 ≤ a ∧ a < 46) m m' ∧ k ≤ 30 := by
  have hbig := word_big n
  have e5 : stVec n 5 = 16 + 5 * (n + 1) := rfl
  unfold Holds at c40 c41 cg
  unfold setTD
  mstep bumpCell_spec (mult := 5) (dst := 43) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 44)
  mlast copyWordCell_spec (dst := 45) (by cell_read)
  refine ⟨?_, by vr_val, by vr_val, by vr_frame, by omega⟩
  rw [e5, ← Nat.add_assoc]; vr_val

public theorem setTS_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    (c40 : Holds m 40 (regionBase n .staticData + 16)) (c41 : Holds m 41 (n + 1)) :
    MemSpec setTS m fun k m' ↦ Holds m' 43 (regionBase n .staticData + stVec n 5) ∧
      Holds m' 44 (regionBase n .staticData + stVec n 18) ∧ Holds m' 45 (ctx.Δ ^ 2) ∧
      FrameOn (fun a ↦ 43 ≤ a ∧ a < 46) m m' ∧ k ≤ 50 := by
  have hbig := word_big n
  have e5 : stVec n 5 = 16 + 5 * (n + 1) := rfl
  have e18 : stVec n 18 = 16 + 18 * (n + 1) := rfl
  have c198 : Holds m 198 (ctx.Δ ^ 2) := st.dirs.rho
  unfold Holds at c40 c41 c198
  unfold setTS
  mstep bumpCell_spec (mult := 5) (dst := 43) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 18) (dst := 44) (by cell_read) (by cell_read)
  mlast copyWordCell_spec (dst := 45) (by cell_read)
  refine ⟨?_, ?_, by vr_val, by vr_frame, by omega⟩
  · rw [e5, ← Nat.add_assoc]; vr_val
  · rw [e18, ← Nat.add_assoc]; vr_val

set_option maxHeartbeats 4000000 in

public theorem tstD_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {g : Fin L.G} {v : Fin n}
    (c43 : Holds m 43 (regionBase n .staticData + stVec n 5)) (c45 : Holds m 45 g)
    (c54 : Holds m 54 v) :
    MemSpec tstD m fun k m' ↦ Holds m' 57 (if L.grpOf v = g then 1 else 0) ∧
      FrameOn (fun a ↦ 57 ≤ a ∧ a < 60) m m' ∧ k ≤ 60 := by
  have hbig := word_big n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have fit := static74_fits n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hG⟩ := st.sizes
  have hv := v.isLt
  have hgg := g.isLt
  have hgv := (L.grpOf v).isLt
  have e5 : stVec n 5 = 5 * n + 21 := by unfold stVec; ring
  have gv := st.grpOf v
  unfold Holds at c43 c45 c54 gv
  unfold tstD
  mstep wordOpCells_spec (dst := 57)
    (r := BitVec.ofNat _ (regionBase n .staticData + stVec n 5 + v)) (by cell_read)
    (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 57)
    (p := regionBase n .staticData + stVec n 5 + v) (by cell_read) (by cell_read)
  mlast wordOpCells_spec (dst := 57) (by cell_read) (by cell_read)
    (bt_eval_eq (a := L.grpOf v) (b := g) (by omega) (by omega))
  refine ⟨?_, by vr_frame, by omega⟩
  simp only [Fin.val_inj]
  vr_val

set_option maxHeartbeats 4000000 in

public theorem tstS_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (hΔ : ctx.Δ ^ 2 ≤ n) {v : Fin n}
    (c43 : Holds m 43 (regionBase n .staticData + stVec n 5))
    (c44 : Holds m 44 (regionBase n .staticData + stVec n 18)) (c45 : Holds m 45 (ctx.Δ ^ 2))
    (c54 : Holds m 54 v) (c193 : Holds m 193 n) :
    MemSpec tstS m fun k m' ↦
      Holds m' 57 (if L.groupSize (L.grpOf v) * ctx.Δ ^ 2 ≤ n then 1 else 0) ∧
      FrameOn (fun a ↦ 57 ≤ a ∧ a < 60) m m' ∧ k ≤ 60 := by
  have hbig := word_big n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have fit := static74_fits n
  have hq := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, hG⟩ := st.sizes
  have hv := v.isLt
  have hgv := (L.grpOf v).isLt
  have hgs : L.groupSize (L.grpOf v) ≤ n := by
    unfold StaticData74.groupSize
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hprod : L.groupSize (L.grpOf v) * ctx.Δ ^ 2 ≤ n * n := Nat.mul_le_mul hgs hΔ
  have e5 : stVec n 5 = 5 * n + 21 := by unfold stVec; ring
  have e18 : stVec n 18 = 18 * n + 34 := by unfold stVec; ring
  have gv := st.grpOf v
  have sv := st.grpSize (L.grpOf v)
  unfold Holds at c43 c44 c45 c54 c193 gv sv
  unfold tstS
  mstep wordOpCells_spec (dst := 57)
    (r := BitVec.ofNat _ (regionBase n .staticData + stVec n 5 + v)) (by cell_read)
    (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 57)
    (p := regionBase n .staticData + stVec n 5 + v) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 57)
    (r := BitVec.ofNat _ (regionBase n .staticData + stVec n 18 + L.grpOf v)) (by cell_read)
    (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 57)
    (p := regionBase n .staticData + stVec n 18 + L.grpOf v) (by cell_read) (by cell_read)
  mstep mulCells_spec (dst := 57) (by cell_read) (by cell_read)
  mlast wordOpCells_spec (dst := 57) (by cell_read) (by cell_read)
    (eval_le_ofNat (a := L.groupSize (L.grpOf v) * ctx.Δ ^ 2) (b := n) (by omega) (by omega))
  exact ⟨by vr_val, by vr_frame, by omega⟩

end Scan

section Calls

variable {n : ℕ}

@[expose] public def bt36HA : Stmt :=
  .seq (cv33Set 1 35 0 1 1 36 0 1 0 238 242 false) (conv31Full c33Sel c33Sc)

@[expose] public def bt36HB : Stmt :=
  .seq (cv33Set 0 2 0 1 1 0 0 1 0 239 243 false) (conv31Full c33Sel c33Sc)

@[expose] public def bt36HU : Stmt :=
  .seq (cv33Set 0 1 1 36 1 37 0 1 0 244 245 true) (conv31Full c33Sel c33Sc)

@[expose] public def bt36Calls : Stmt := .seq bt36HA (.seq bt36HB (.seq step11Union74 bt36HU))

public theorem BatchWords36.frame {L : StaticData74 n} {p : Fin L.count} {I : Finset (Fin n)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : BatchWords36 L p I m) (F : FrameOn W m m')
    (hW : ∀ a, lay36W n ≤ a → a < lay36W n + n → ¬ W a) : BatchWords36 L p I m' := by
  have Fa := lay33_facts n
  intro i hi
  have := i.isLt
  exact holds_frame F (h i hi) (by unfold lay36W cv33BaseVal; omega)
    (hW _ (by omega) (by omega))

public theorem lay36W_off_conv (dst : Fin 10) (a : ℕ) (l : lay36W n ≤ a) (u : a < lay36W n + n) :
    ¬ ty31CW n dst a ∧ ¬ ty33S11W n a := by
  have Fa := lay33_facts n
  have top := repIdTop31 n
  have q := slotBase74_query n dst
  have le := legEnd74_le n
  have e : lay36W n = 28 * seg n + 64 := by unfold lay36W cv33BaseVal; omega
  have S := ty33_slots n
  have hd : slotBase74 n dst + seg n ≤ 23 * seg n := by omega
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · unfold ty31CW conv31Writes at h
    omega
  · unfold ty33S11W at h; omega

public theorem selB36 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {I : Finset (Fin n)} {m m' : Mem (wordWidth 96 n)} (bw : BatchWords36 L p I m)
    (F : FrameOn cv33SetW m m') (c190 : Holds m' ctl31ConvCenter 1)
    (c191 : Holds m' ctl33SelBase (cv33BaseVal n 0)) : selWords33 n ctx L p I m' := by
  have Fa := lay33_facts n
  have hb := word_big n
  have e : lay36W n = 28 * seg n + 64 := by unfold lay36W cv33BaseVal; omega
  have bw' := bw.frame F fun a l u w ↦ by unfold cv33SetW at w; omega
  refine ⟨cv33BaseVal n 0, 1, c190, c191, ?_, ?_, by omega, fun i hi ↦ ?_⟩
  · unfold cv33BaseVal; omega
  · unfold cv33BaseVal; omega
  · refine ⟨if L.member i ∈ I then 1 else 0, by split_ifs <;> omega, bw' i hi, ?_⟩
    split_ifs with h <;> simp [h]

public theorem cell_keep_t33 {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (F : FrameOn W m m')
    (hW : ∀ a, W a → type33Writes n a) {a x : ℕ} (l : 176 ≤ a) (u : a < 256)
    (hc : a < 185 ∨ 191 < a) (h : Holds m a x) : Holds m' a x := by
  have := low_le_seg n
  have hb := word_big n
  have Fa := lay33_facts n
  exact holds_frame F h (by omega) fun w ↦ by have := type33W_num n a (hW a w); omega

public structure Batch36Ok (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (I : Finset (Fin n))
    (π : Fin n ≃ Fin n) (oA oB uu oU : Fin n → List (ℕ × ℕ)) : Prop where
  ha : ∀ v ∈ I, RunsOk31 π (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (oA v)
  hb : ∀ v ∈ I, RunsOk31 π (pieceGround74 ctx L p) (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v)
    (oB v)
  s11 : ∀ v ∈ I, RunsOk31 π (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v)
  hu : ∀ v ∈ I, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (oU v)
  haOff : ∀ v ∈ L.piece p, v ∉ I → oA v = []
  hbOff : ∀ v ∈ L.piece p, v ∉ I → oB v = []
  huOff : ∀ v ∈ L.piece p, v ∉ I → oU v = []
  huCanon : ∀ v ∈ L.piece p, CanonicalRuns (oU v) ∧ ∀ x ∈ oU v, x.2 ≤ (pieceGround74 ctx L p).card

@[expose] public def bt36CW (n a : ℕ) : Prop :=
  ty31CW n 5 a ∨ ty31CW n 6 a ∨ ty33S11W n a ∨ ty31CW n 8 a

public theorem bt36CW_type (n a : ℕ) (h : bt36CW n a) : type31Writes n a := by
  rcases h with h | h | h | h
  · exact ty31CW_type n 5 a h
  · exact ty31CW_type n 6 a h
  · exact ((ty33W_facts n a).2.1 h).1
  · exact ty31CW_type n 8 a h

public theorem cell_keep_t31 {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (F : FrameOn W m m')
    (hW : ∀ a, W a → type31Writes n a) {a x : ℕ} (l : 176 ≤ a) (u : a < 256)
    (hc : a < 185 ∨ 191 < a) (h : Holds m a x) : Holds m' a x :=
  cell_keep_t33 F (fun a w ↦ Or.inl (hW a w)) l u hc h

set_option maxHeartbeats 8000000 in

public theorem bt36Calls_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {I : Finset (Fin n)} {π : Fin n ≃ Fin n} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ))
    (hIH : I ⊆ routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (stπ : SlotWords33 m slot33StageSrc π) (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (bw : BatchWords36 L p I m)
    (l1 : RowList74 m (slotBase74 n 1) (L.pieceRows74 p crow))
    (canon1 : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr1 : ∀ v ∈ I, LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (canon2 : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr2 : ∀ v ∈ I, LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec bt36Calls m fun k m' ↦ ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p I π oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      Keep33 ctx L raw u j m' ∧ SlotWords33 m' slot33StageSrc π ∧
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧ BatchWords36 L p I m' ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p crow) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p rowB) ∧
      Holds m' ctl31ConvCenter 1 ∧ Holds m' ctl33SelBase (lay36W n) ∧
      FrameOn (bt36CW n) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1)) I
          (ordC33 ctx u j (prevType31 t)) π +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1)) I (ordS33 ctx u j t) π +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1)) I π (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  have hbig := word_big n
  have S := ty33_slots n
  have low := low_le_seg n
  have hIP : I ⊆ L.piece p := hIH.trans (routeSet33_sub ctx L j _ p _)
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d242 : Holds m 242 (slotBase74 n 5) := dB (.slot 5)
  have d243 : Holds m 243 (slotBase74 n 6) := dB (.slot 6)
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d245 : Holds m 245 (slotBase74 n 8) := dB (.slot 8)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  have cells1 := type74_cells K.static canon1
  have cells2 := type74_cells K.static canon2
  unfold bt36Calls bt36HA

  refine MemSpec.bind (cv35Call_spec (sM := 1) (s0 := 35) (dM := 0) (d0 := 1) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 1) (bM := 0) (srcCell := 238) (dstCell := 242) (wrap := false)
    (src := .slot 1) (dst := 5) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := slot33StageSrc) hcg (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    hIP hp K.static K.dir (keep33_slotC K (prevType31 t)) stπ K.reps K.posClean
    ⟨by decide, Or.inr ⟨1, rfl, by decide, by decide⟩⟩ le_rfl
    (by have e : slotBase74 n 1 = regionBase n (.slot 1) := rfl; omega) l1 canon1 lr1
    (fun m' F c190 c191 ↦ selB36 bw F (by simpa using c190) c191) c178 c182 (by simp) d238 d242
    (by decide) (by decide) (by rw [eP]; omega) (by simp [slot33StageSrc]) (by rw [eP]; omega)
    (by decide) ?_ (by decide) (by simp)) ?_
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  rintro k₁ m₁ ⟨oA, oAo, -, -, F₁, hk₁⟩
  have W₁ : ∀ a, ty31CW n 5 a → type31Writes n a := ty31CW_type n 5
  have K₁ := oAo.keep K F₁
  have stπ₁ := slotWords33_staged_keep stπ (Or.inl rfl) F₁ fun a h ↦ Or.inl (W₁ a h)
  have stS₁ := slotWords33_staged_keep stS (Or.inr rfl) F₁ fun a h ↦ Or.inl (W₁ a h)
  have bw₁ := bw.frame F₁ fun a l u ↦ (lay36W_off_conv 5 a l u).1
  have l1₁ := rowList_frame F₁ l1 (ty31CW_off (by decide) cells1)
  have l2₁ := rowList_frame F₁ l2 (ty31CW_off (by decide) cells2)
  have c178₁ := cell_keep_t31 F₁ W₁ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) c178
  have c182₁ := cell_keep_t31 F₁ W₁ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) c182
  have d239₁ := cell_keep_t31 F₁ W₁ (a := 239) (by omega) (by omega) (by omega) d239
  have d243₁ := cell_keep_t31 F₁ W₁ (a := 243) (by omega) (by omega) (by omega) d243
  have cellsA := type74_cells K₁.static oAo.2.1

  unfold bt36HB
  refine MemSpec.bind (cv35Call_spec (sM := 0) (s0 := 2) (dM := 0) (d0 := 1)
    (fM := 1) (f0 := 0) (cM := 0) (c0 := 1) (bM := 0) (srcCell := 239) (dstCell := 243)
    (wrap := false) (src := .slot 2) (dst := 6) (kSo := slot33StageDst) (kTa := slot33StageSrc)
    hcg (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩ hIP hp K₁.static K₁.dir stS₁ stπ₁
    K₁.reps K₁.posClean ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by have e : slotBase74 n 2 = regionBase n (.slot 2) := rfl; omega) l2₁ canon2
    lr2 (fun m' F c190 c191 ↦ selB36 bw₁ F (by simpa using c190) c191) c178₁ c182₁ (by simp)
    d239₁ d243₁ (by decide) (by decide) (by simp [slot33StageDst]) (by simp [slot33StageSrc])
    (by decide) (by decide) (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide) (by simp)) ?_
  rintro k₂ m₂ ⟨oB, oBo, -, -, F₂, hk₂⟩
  have W₂ : ∀ a, ty31CW n 6 a → type31Writes n a := ty31CW_type n 6
  have K₂ := oBo.keep K₁ F₂
  have stπ₂ := slotWords33_staged_keep stπ₁ (Or.inl rfl) F₂ fun a h ↦ Or.inl (W₂ a h)
  have stS₂ := slotWords33_staged_keep stS₁ (Or.inr rfl) F₂ fun a h ↦ Or.inl (W₂ a h)
  have bw₂ := bw₁.frame F₂ fun a l u ↦ (lay36W_off_conv 6 a l u).1
  have l1₂ := rowList_frame F₂ l1₁ (ty31CW_off (by decide) cells1)
  have l2₂ := rowList_frame F₂ l2₁ (ty31CW_off (by decide) cells2)
  have lA₂ := rowList_frame F₂ oAo.1 (ty31CW_off (by decide) cellsA)
  have c178₂ := cell_keep_t31 F₂ W₂ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) c178₁
  have c182₂ := cell_keep_t31 F₂ W₂ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) c182₁

  have hA : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oA v) ∧
      (∀ x ∈ oA v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns π (pieceGround74 ctx L p)
        (if v ∈ I then clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅) (oA v) := by
    intro v hv
    have hvP := (Finset.mem_sdiff.mp hv).1
    refine ⟨(oAo.2.1 v hvP).1, (oAo.2.1 v hvP).2, ?_⟩
    by_cases hh : v ∈ I
    · simp only [hh, ↓reduceIte]
      exact oAo.2.2.1 v hh
    · simp only [hh, ↓reduceIte]
      rw [oAo.2.2.2.1 v hvP hh]
      exact (runsOk33_empty _ _).2.2
  have hB : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oB v) ∧
      (∀ x ∈ oB v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns π (pieceGround74 ctx L p)
        (if v ∈ I then clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) (oB v) := by
    intro v hv
    have hvP := (Finset.mem_sdiff.mp hv).1
    refine ⟨(oBo.2.1 v hvP).1, (oBo.2.1 v hvP).2, ?_⟩
    by_cases hh : v ∈ I
    · simp only [hh, ↓reduceIte]
      exact oBo.2.2.1 v hh
    · simp only [hh, ↓reduceIte]
      rw [oBo.2.2.2.1 v hvP hh]
      exact (runsOk33_empty _ _).2.2
  refine MemSpec.bind (step11Union74Sel35_spec ctx L p π oA oB
    (fun v ↦ if v ∈ I then clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅)
    (fun v ↦ if v ∈ I then clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) m₂ hp
    K₂.static lA₂ oBo.1 hA hB c178₂ oBo.2.2.2.2.2.1) ?_
  rintro k₃ m₃ ⟨uc, uu, hu, hbd, ulist, st₃, F₃, hk₃⟩
  have F₃' : FrameOn (ty33S11W n) m₂ m₃ := F₃
  have W₃ : ∀ a, ty33S11W n a → type31Writes n a := fun a h ↦ ((ty33W_facts n a).2.1 h).1
  have K₃ := keep33_low K₂ F₃' (fun a h ↦ Or.inl (W₃ a h))
    (fun a h ↦ by have := ((ty33W_facts n a).2.1 h).2; omega)
  have stπ₃ := slotWords33_staged_keep stπ₂ (Or.inl rfl) F₃' fun a h ↦ Or.inl (W₃ a h)
  have stS₃ := slotWords33_staged_keep stS₂ (Or.inr rfl) F₃' fun a h ↦ Or.inl (W₃ a h)
  have bw₃ := bw₂.frame F₃' fun a l u ↦ (lay36W_off_conv 6 a l u).2
  have l1₃ := ty33_slotKeep F₃' l1₂ cells1 fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have l2₃ := ty33_slotKeep F₃' l2₂ cells2 fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have c178₃ := cell_keep_t31 F₃' W₃ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) c178₂
  have c182₃ := cell_keep_t31 F₃' W₃ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) c182₂
  have d244₃ := cell_keep_t31 F₃' W₃ (a := 244) (by omega) (by omega) (by omega)
    (cell_keep_t31 F₂ W₂ (a := 244) (by omega) (by omega) (by omega)
      (cell_keep_t31 F₁ W₁ (a := 244) (by omega) (by omega) (by omega) d244))
  have d245₃ := cell_keep_t31 F₃' W₃ (a := 245) (by omega) (by omega) (by omega)
    (cell_keep_t31 F₂ W₂ (a := 245) (by omega) (by omega) (by omega)
      (cell_keep_t31 F₁ W₁ (a := 245) (by omega) (by omega) (by omega) d245))
  have oU : ∀ v ∈ I, RunsOk31 π (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v) := by
    intro v hv
    obtain ⟨-, c1, c2, c3⟩ := hu v (routeSet33_sdiff (hIH hv))
    refine ⟨c1, c2, ?_⟩
    simp only [hv, ↓reduceIte] at c3
    rw [route33_union_clip_eq ctx L j ((t : ℕ) + 1) p v]
    exact c3
  have canonU : ∀ v ∈ L.piece p, CanonicalRuns (uu v) ∧
      ∀ x ∈ uu v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [hbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨by simp [CanonicalRuns], by simp⟩
    · obtain ⟨-, c1, c2, -⟩ := hu v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨c1, c2⟩
  have cellsU := type74_cells st₃ canonU

  have eF : cv33FamVal 1 37 true ((t : ℕ) + 1) = famIdx33 ctx.σ (.cumulative ((t : ℕ) + 1)) := by
    exact (cv33FamVal_T9 (by omega) (by omega)).2.trans
      (congrArg (fun s ↦ famIdx33 s (.cumulative ((t : ℕ) + 1))) σ36.symm)
  unfold bt36HU
  refine MemSpec.mono (cv35Call_spec (sM := 0) (s0 := 1) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 37) (cM := 0) (c0 := 1) (bM := 0) (srcCell := 244) (dstCell := 245) (wrap := true)
    (src := .slot 7) (dst := 8) (kSo := slot33StageSrc) (kTa := 36 + ((t : ℕ) + 1)) hcg
    (f := .cumulative ((t : ℕ) + 1)) ⟨by omega, by omega⟩ hIP hp K₃.static K₃.dir stπ₃
    (keep33_slotC K₃ t) K₃.reps K₃.posClean ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩
    le_rfl (by have e : slotBase74 n 7 = regionBase n (.slot 7) := rfl; omega) ulist canonU
    (fun v hv ↦ (oU v hv).2.2) (fun m' F c190 c191 ↦ selB36 bw₃ F (by simpa using c190) c191)
    c178₃ c182₃ (fun _ ↦ by omega) d244₃ d245₃ (by decide) (by decide) (by simp [slot33StageSrc])
    (by omega) (by decide) (by omega) eF (by decide) (fun _ _ ↦ by omega)) ?_
  rintro k₄ m₄ ⟨oHU, oUo, c190₄, c191₄, F₄, hk₄⟩
  have W₄ : ∀ a, ty31CW n 8 a → type31Writes n a := ty31CW_type n 8
  refine ⟨oA, oB, uu, oHU, uc,
    ⟨oAo.runsOk hIP, oBo.runsOk hIP, oU, oUo.runsOk hIP, oAo.2.2.2.1, oBo.2.2.2.1,
      oUo.2.2.2.1, oUo.2.1⟩,
    fun v hv ↦ (hu v hv).1, oUo.1, oUo.keep K₃ F₄,
    slotWords33_staged_keep stπ₃ (Or.inl rfl) F₄ fun a h ↦ Or.inl (W₄ a h),
    slotWords33_staged_keep stS₃ (Or.inr rfl) F₄ fun a h ↦ Or.inl (W₄ a h),
    bw₃.frame F₄ fun a l u ↦ (lay36W_off_conv 8 a l u).1,
    rowList_frame F₄ l1₃ (ty31CW_off (by decide) cells1),
    rowList_frame F₄ l2₃ (ty31CW_off (by decide) cells2), by simpa using c190₄, c191₄,
    ((((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
      (F₃'.mono fun a h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      (F₄.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))), ?_⟩
  unfold cv33SetCost at hk₁ hk₂ hk₄ ⊢
  omega

end Calls

section Local

variable {n : ℕ}

@[expose] public def local36Writes (n a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 70) ∨ a = 189 ∨ a = 190 ∨ (lay36W n ≤ a ∧ a < lay36W n + n) ∨
    (lay36Sample n ≤ a ∧ a < lay36Sample n + 2 * n)

public theorem local36_num (n a : ℕ) (h : local36Writes n a) :
    (40 ≤ a ∧ a < 70) ∨ a = 189 ∨ a = 190 ∨ (28 * seg n + 64 ≤ a ∧ a < 28 * seg n + n + 64) ∨
      (28 * seg n + 6 * n + 64 ≤ a ∧ a < 28 * seg n + 8 * n + 64) := by
  obtain ⟨eW, -, -, -, eS, -⟩ := lay36_facts n
  unfold local36Writes at h
  omega

public theorem scan36Writes_local (n a : ℕ) (h : scan36Writes n a) : local36Writes n a := by
  obtain ⟨eW, -, -, -, eS, eM, -⟩ := lay36_facts n
  unfold scan36Writes at h
  unfold local36Writes
  omega

set_option maxHeartbeats 4000000 in

public theorem cur36_local_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur36 Ready ctx L raw padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → local36Writes n a) : Cur36 Ready ctx L raw padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have top := repIdTop31 n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have off := fun a w ↦ local36_num n a (hW a w)
  have st' : Static74 m' ctx L := go31_static_of_frame c.keep.static (F.mono fun a h ↦ by
    have := off a h; omega)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ W a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := off a w
    omega
  refine ⟨?_, keep33_of_off c.keep F st' (fun a l u w ↦ by have := off a w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := off a w; omega) (fun a l u w ↦ by have := off a w; omega)
      (fun a l u w ↦ by have := off a w; have LF := lay36_facts n; omega),
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ by have := off a w; omega⟩
  · have off' : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) → ¬ W a :=
      fun a ha w ↦ by have := off a w; omega
    refine hbfs.ready_frame ctx m m' c.ready (F.same fun i l u ↦ off' i ?_)
      (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_)
    all_goals (try simp only [low74Dir, cstackBase] at l u)
    all_goals omega
  · have := t.isLt
    obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
    exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦ slotOff _ a (by omega) l u

public structure BatchPre36 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow rowB : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop where
  cur : Cur36 Ready ctx L raw padS u j m
  jc : Holds m 176 (j : ℕ)
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item ((t : ℕ) + 1)
  stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t)
  words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m
  l1 : RowList74 m (slotBase74 n 1) (L.pieceRows74 p crow)
  canon1 : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
    ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card
  lr1 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v)
  l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB)
  canon2 : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
    ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card
  lr2 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v)

public theorem BatchPre36.frame {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (F : FrameOn W m m')
    (cur' : Cur36 Ready ctx L raw padS u j m')
    (hc : ∀ a, W a → a ≠ 176 ∧ a ≠ 178 ∧ a ≠ 182)
    (hS : ∀ a, lay31OrdSlot n slot33StageDst ≤ a → a < lay31OrdSlot n slot33StageDst + n → ¬ W a)
    (hR : ∀ a, lay33Route n ≤ a → a < lay33Route n + n → ¬ W a)
    (hL : ∀ a, slotBase74 n 1 ≤ a → a < slotBase74 n 3 → ¬ W a) :
    BatchPre36 Ready ctx L raw padS u j t p crow rowB m' := by
  have hbig := word_big n
  have Fa := lay33_facts n
  have S := ty33_slots n
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  have cells1 := type74_cells h.cur.keep.static h.canon1
  have cells2 := type74_cells h.cur.keep.static h.canon2
  refine ⟨cur', holds_frame F h.jc (by omega) fun w ↦ (hc _ w).1 rfl,
    holds_frame F h.c178 (by unfold ctl74Piece; omega) fun w ↦ (hc _ w).2.1 rfl,
    holds_frame F h.c182 (by unfold ctl74Item; omega) fun w ↦ (hc _ w).2.2 rfl,
    h.stS.frame (by decide) F hS, routeWords33_frame h.words F (by omega) hR,
    rowList_frame F h.l1 fun a l u ↦ hL a l (by omega), h.canon1, h.lr1,
    rowList_frame F h.l2 fun a l u ↦ hL a (by omega) (by omega), h.canon2, h.lr2⟩

public theorem BatchPre36.local
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (F : FrameOn W m m')
    (hW : ∀ a, W a → local36Writes n a) :
    BatchPre36 Ready ctx L raw padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have off := fun a w ↦ local36_num n a (hW a w)
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e' : lay31OrdSlot n slot33StageDst = 29 * seg n + 4 * n := by
    rw [e]; unfold slot33StageDst; ring
  refine h.frame F (cur36_local_frame hbfs h.cur F hW) (fun a w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega) (fun a l u w ↦ by have := off a w; omega)

end Local

section Sample

variable {n : ℕ}

@[expose] public def smp36Setup : Stmt :=
  .seq (copyWordCell 52 60) (.seq (copyWordCell 213 61) (.seq (bumpCell 62 212 193 6)
  (.seq (addConstCell 62 62 64) (.seq (bumpCell 63 212 193 7) (.seq (addConstCell 63 63 64)
    (copyWordCell 196 64))))))

@[expose] public def smp36Body : Stmt :=
  .seq (derefWordCell 61 0 65) (.seq (wordOpCells .rem 66 65 60)
  (.seq (wordOpCells .add 67 63 66) (.seq (derefWordCell 67 0 68)
  (.seq (storeWordDeref 68 62 0) (.seq (addConstCell 61 61 1)
  (.seq (addConstCell 62 62 1) (subConstCell 64 64 1)))))))

@[expose] public def smp36 : Stmt := .seq smp36Setup (whileCell 64 smp36Body)

@[expose] public noncomputable def dEntry36 (L : StaticData74 n) (I : Finset (Fin n))
    (hc : 0 < I.card) {K : ℕ} (u : Fin K → Fin n) (i : Fin K) : Fin n :=
  denseMem L I ⟨(u i).val % I.card, Nat.mod_lt _ hc⟩

@[expose] public def SmInv36 (L : StaticData74 n) (I : Finset (Fin n)) (hc : 0 < I.card)
    (D K : ℕ) (u : Fin K → Fin n) (DR B M : ℕ) (m₀ : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ D ∧ Holds m 64 r ∧ Holds m 61 (DR + (D - r)) ∧ Holds m 62 (B + (D - r)) ∧
    Holds m 60 I.card ∧ Holds m 63 M ∧
    (∀ i : Fin K, (i : ℕ) < D - r → Holds m (B + i) (dEntry36 L I hc u i).val) ∧
    FrameOn (fun a ↦ (60 ≤ a ∧ a < 70) ∨ (B ≤ a ∧ a < B + n)) m₀ m

set_option maxHeartbeats 4000000 in

public theorem smp36Body_spec {L : StaticData74 n} {I : Finset (Fin n)} {hc : 0 < I.card}
    {D K : ℕ} {u : Fin K → Fin n} {DR B M : ℕ} {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (hDK : D ≤ K) (hDn : D ≤ n) (l1 : 256 ≤ DR) (l2 : DR + K ≤ B) (l3 : B + n ≤ M)
    (l4 : M + n < 2 ^ wordWidth 96 n)
    (draws : ∀ i : Fin K, Holds m₀ (DR + i) (u i))
    (list : ∀ c (h : c < (cs33 L I).length), Holds m₀ (M + c) ((cs33 L I)[c]).val)
    (inv : SmInv36 L I hc D K u DR B M m₀ (r + 1) m) :
    MemSpec smp36Body m fun k m' ↦ SmInv36 L I hc D K u DR B M m₀ r m' ∧ k ≤ 53 := by
  obtain ⟨hr, c64, c61, c62, c60, c63, samp, F⟩ := inv
  have hbig := word_big n
  set i := D - (r + 1) with hidef
  have hiK : i < K := by omega
  set ii : Fin K := ⟨i, hiK⟩ with hiidef
  have hu := (u ii).isLt
  have hcard : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hmod : (u ii).val % I.card < I.card := Nat.mod_lt _ hc
  have hlen : (u ii).val % I.card < (cs33 L I).length := by rw [cs33_length]; exact hmod
  have dv : Holds m (DR + i) (u ii) :=
    holds_frame F (draws ii) (by have : (ii : ℕ) = i := rfl; omega)
      (by have : (ii : ℕ) = i := rfl; omega)
  have lv : Holds m (M + (u ii).val % I.card) ((cs33 L I)[(u ii).val % I.card]).val :=
    holds_frame F (list _ hlen) (by omega) (by omega)
  have hx := ((cs33 L I)[(u ii).val % I.card]).isLt
  have eE : (dEntry36 L I hc u ii).val = ((cs33 L I)[(u ii).val % I.card]).val := rfl
  unfold Holds at c64 c61 c62 c60 c63 dv lv
  unfold smp36Body
  mstep derefWordCell_spec (off := 0) (dst := 65) (p := DR + i) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 66) (by cell_read) (by cell_read)
    (olv_eval_rem_ofNat (a := u ii) (b := I.card) (by omega) (by omega) hc)
  mstep wordOpCells_spec (dst := 67) (r := BitVec.ofNat _ (M + (u ii).val % I.card))
    (by cell_read) (by cell_read) (by rw [evalWordBinary]; simp [BitVec.ofNat_add])
  mstep derefWordCell_spec (off := 0) (dst := 68) (p := M + (u ii).val % I.card) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := B + i) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 61) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 62) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 64) (k := 1) (by cell_read)) ?_
  rintro c m' ⟨rfl, rfl⟩
  refine ⟨⟨by omega, by vr_val, ?_, ?_, by vr_read c60, by vr_read c63, ?_, ?_⟩, by omega⟩
  · have e : DR + i + 1 = DR + (D - r) := by omega
    rw [← e]; vr_val
  · have e : B + i + 1 = B + (D - r) := by omega
    rw [← e]; vr_val
  · intro i' hi'
    by_cases e : (i' : ℕ) = i
    · have ei : i' = ii := Fin.ext e
      subst ei
      show Holds _ (B + i) _
      rw [eE]
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
    · have h' := samp i' (by omega)
      have hl := i'.isLt
      unfold Holds at h'
      simp (disch := omega) only [Holds, cellUpdate_other]
      exact h'
  · refine F.trans ?_
    vr_frame

set_option maxHeartbeats 4000000 in

public theorem smp36_spec {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {I : Finset (Fin n)} (hc : 0 < I.card) {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    (dx : Dir31Extra m n) (dw : DrawsAt33 ctx u m) (hΔ : ctx.Δ ^ 2 ≤ n)
    (ml : MemList36 L I m) (c52 : Holds m 52 I.card) :
    MemSpec smp36 m fun k m' ↦
      (∀ i : Fin (ctx.Δ ^ 2), (i : ℕ) < ctx.Δ →
        Holds m' (lay36Sample n + i) (dEntry36 L I hc u i).val) ∧
      FrameOn (fun a ↦ (60 ≤ a ∧ a < 70) ∨ sample36Writes n a) m m' ∧
      k ≤ 57 * ctx.Δ + 60 := by
  obtain ⟨eW, eR, -, -, eS, eM, -, eD, eO, hseg, big⟩ := lay36_facts n
  have hbig := word_big n
  have Fa := lay33_facts n
  have hDD : ctx.Δ ≤ ctx.Δ ^ 2 := by
    rcases Nat.eq_zero_or_pos ctx.Δ with h | h
    · simp [h]
    · nlinarith
  have hDn : ctx.Δ ≤ n := hDD.trans hΔ
  have c193 : Holds m 193 n := st.dirs.dir.1
  have c196 : Holds m 196 ctx.Δ := st.dirs.dir.2.2.2.1
  have c212 : Holds m 212 (lay31OrdRec n) := dx.2.1
  have c213 : Holds m 213 (lay31Draws n) := dx.2.2.1
  have eDr : lay31Draws n = lay33Draws n := by omega
  have hu : ∀ i : Fin (ctx.Δ ^ 2), Holds m (lay31Draws n + i) (u i) := fun i ↦ by
    rw [eDr]; exact dw.2 i
  unfold Holds at c193 c196 c212 c213 c52
  unfold smp36
  refine MemSpec.bind (Q₁ := fun k m₁ ↦ Holds m₁ 60 I.card ∧ Holds m₁ 61 (lay31Draws n) ∧
      Holds m₁ 62 (lay36Sample n) ∧ Holds m₁ 63 (lay36Mem n) ∧ Holds m₁ 64 ctx.Δ ∧
      FrameOn (fun a ↦ 60 ≤ a ∧ a < 65) m m₁ ∧ k ≤ 57) ?_ ?_
  · unfold smp36Setup
    mstep copyWordCell_spec (dst := 60) (by cell_read)
    mstep copyWordCell_spec (dst := 61) (by cell_read)
    mstep bumpCell_spec (mult := 6) (dst := 62) (by cell_read) (by cell_read)
    mstep addConstCell_spec (dst := 62) (k := 64) (by cell_read)
    mstep bumpCell_spec (mult := 7) (dst := 63) (by cell_read) (by cell_read)
    mstep addConstCell_spec (dst := 63) (k := 64) (by cell_read)
    mlast copyWordCell_spec (dst := 64) (by cell_read)
    refine ⟨by vr_val, by vr_val, ?_, ?_, by vr_val, by vr_frame, by omega⟩
    · rw [show lay36Sample n = lay31OrdRec n + 6 * n + 64 by omega]; vr_val
    · rw [show lay36Mem n = lay31OrdRec n + 7 * n + 64 by omega]; vr_val
  rintro k₁ m₁ ⟨a60, a61, a62, a63, a64, F₁, hk₁⟩
  have R : ∀ a x, (a < 60 ∨ 65 ≤ a) → a < 2 ^ wordWidth 96 n → Holds m a x → Holds m₁ a x :=
    fun a x h f hh ↦ holds_frame F₁ hh f (by omega)
  have dr₁ : ∀ i : Fin (ctx.Δ ^ 2), Holds m₁ (lay31Draws n + i) (u i) := fun i ↦
    R _ _ (by omega) (by have := i.isLt; omega) (hu i)
  have ml₁ : ∀ c (h : c < (cs33 L I).length), Holds m₁ (lay36Mem n + c) ((cs33 L I)[c]).val :=
    fun c h ↦ R _ _ (by omega) (by rw [cs33_length] at h; have := hc; have : I.card ≤ n :=
      (Finset.card_le_univ _).trans (by simp); omega) (ml c h)
  have inv : SmInv36 L I hc ctx.Δ (ctx.Δ ^ 2) u (lay31Draws n) (lay36Sample n) (lay36Mem n) m₁
      ctx.Δ m₁ := by
    unfold SmInv36
    rw [Nat.sub_self, Nat.add_zero, Nat.add_zero]
    exact ⟨le_rfl, a64, a61, a62, a60, a63, fun i h ↦ absurd h (by omega), fun _ _ _ ↦ rfl⟩
  refine MemSpec.mono (MemSpec.countdown_const (c := 53)
    (SmInv36 L I hc ctx.Δ (ctx.Δ ^ 2) u (lay31Draws n) (lay36Sample n) (lay36Mem n) m₁)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ smp36Body_spec hDD hDn (by omega) (by omega) (by omega) (by omega) dr₁ ml₁ h)
    inv) ?_
  rintro k₂ m₂ ⟨⟨-, -, -, -, -, -, samp, F₂⟩, hk₂⟩
  refine ⟨fun i hi ↦ samp i (by omega), (F₁.mono fun a h ↦ Or.inl (by omega)).trans
    (F₂.mono fun a h ↦ by unfold sample36Writes; omega), by omega⟩

end Sample

section Batch

variable {n : ℕ}

@[expose] public def ordCells36 : Stmt :=
  .seq (bumpCell 189 212 193 6) (.seq (addConstCell 189 189 64) (copyWordCell 196 190))

@[expose] public def bt36Dense (bfs : Stmt) (sp : SymPar33) (gC : ℕ) : Stmt :=
  .seq (scan36 (setTD gC) tstD) (iteCell 52 skipStmt
    (.seq smp36 (.seq ordCells36 (.seq (ord36Call bfs sp slot33StageSrc 189 190)
      (.seq (scan36 (setTD gC) tstD) bt36Calls)))))

@[expose] public def bt36Sparse : Stmt :=
  .seq (stage33Copy 72 slot33StageSrc) (.seq (scan36 setTS tstS) (iteCell 52 skipStmt bt36Calls))

@[expose] public def batch36Writes (n a : ℕ) : Prop :=
  local36Writes n a ∨ build33Writes n slot33StageSrc a ∨
    ((140 ≤ a ∧ a < 151) ∨
      (lay31OrdSlot n slot33StageSrc ≤ a ∧ a < lay31OrdSlot n slot33StageSrc + n)) ∨
    bt36CW n a

public theorem batch36Writes_off (n a : ℕ) (h : batch36Writes n a) :
    ¬ (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 5) ∧
    ¬ (22 * seg n ≤ a ∧ a < 23 * seg n) ∧
    ¬ (lay33Route n ≤ a ∧ a < lay33BW n + n) ∧
    ¬ (segBase n 27 ≤ a ∧ a < segBase n 28) ∧
    (∀ s, s ≤ 180 → s ≠ slot33StageSrc → ¬ (lay31OrdSlot n s ≤ a ∧ a < lay31OrdSlot n s + n)) ∧
    ¬ (regionBase n .staticData ≤ a ∧ a < regionBase n .bfsWork) := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have LF := lay36_facts n
  have top := repIdTop31 n
  have q := slotBase74_query n 8
  have le := legEnd74_le n
  have e0 : slotBase74 n 0 = 13 * seg n := rfl
  have e5 : slotBase74 n 5 = 18 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have h1 : ∀ s, s ≤ 180 → lay31OrdSlot n s = 29 * seg n + s * (2 * n) ∧
      s * (2 * n) + 2 * n ≤ 362 * n := fun s hs ↦ slot33_bounds n hs
  rcases h with h | h | h | h
  · have := local36_num n a h
    refine ⟨by omega, by omega, by omega, by omega, fun s hs _ ↦ ?_, by omega⟩
    have := h1 s hs; omega
  · obtain ⟨o1, o2, o3, o4, o5, o6⟩ := build33_off (show slot33StageSrc ≤ 180 by decide) h
    refine ⟨by omega, by omega, fun h' ↦ o4 ⟨h'.1, by omega⟩, by omega,
      fun s hs hne h' ↦ o5 s hs hne ⟨h'.1, by omega⟩, by omega⟩
  · have e1 := h1 slot33StageSrc (by decide)
    refine ⟨by omega, by omega, by omega, by omega, fun s hs hne h' ↦ ?_, by omega⟩
    have := h1 s hs
    rcases h with h | h
    · omega
    · rcases Nat.lt_or_gt_of_ne hne with lt | gt
      · have := lay31_ordSlot_le (n := n) lt; omega
      · have := lay31_ordSlot_le (n := n) gt; omega
  · unfold bt36CW ty31CW conv31Writes ty33S11W ctl31ConvSrcOrd ctl31Leg cstackBase at h
    have pv : regionBase n .piece = 11 * seg n := rfl
    refine ⟨by omega, by omega, by omega, by omega, fun s hs _ h' ↦ ?_, by omega⟩
    have := h1 s hs
    omega

set_option maxHeartbeats 8000000 in

public theorem calls36_post {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {I : Finset (Fin n)} {π : Fin n ≃ Fin n} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) (hIH : I ⊆ routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (stπ : SlotWords33 m slot33StageSrc π) (bw : BatchWords36 L p I m) :
    MemSpec bt36Calls m fun k m' ↦ ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p I π oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧ SlotWords33 m' slot33StageSrc π ∧
      FrameOn (bt36CW n) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1)) I
          (ordC33 ctx u j (prevType31 t)) π +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1)) I (ordS33 ctx u j t) π +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1)) I π (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) := by
  refine MemSpec.mono (bt36Calls_spec hcg pre.cur.keep hp ht hIH stπ pre.stS bw pre.l1 pre.canon1
    (fun v hv ↦ pre.lr1 v (hIH hv)) pre.l2 pre.canon2 (fun v hv ↦ pre.lr2 v (hIH hv)) pre.c178
    pre.c182) ?_
  rintro k m' ⟨oA, oB, uu, oU, uc, ok, huc, l8, K', stπ', stS', -, l1', l2', -, -, F, hk⟩
  have hbig := word_big n
  have Fa := lay33_facts n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have W : ∀ a, bt36CW n a → type31Writes n a := bt36CW_type n
  have cur' := cur36_type33_frame hbfs pre.cur (F.mono fun a h ↦ Or.inl (W a h)) K'.static
    K'.posClean
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, ⟨cur', cell_keep_t31 F W (a := 176) (by omega)
    (by omega) (by omega) pre.jc, cell_keep_t31 F W (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega) pre.c178,
    cell_keep_t31 F W (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) pre.c182, stS',
    routeWords33_type31 pre.words (by omega) (by omega) (F.mono W), l1', pre.canon1, pre.lr1, l2',
    pre.canon2, pre.lr2⟩, stπ', F, hk⟩

public theorem ordCells36_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n) :
    MemSpec ordCells36 m fun k m' ↦ Holds m' 189 (lay36Sample n) ∧ Holds m' 190 ctx.Δ ∧
      FrameOn (fun a ↦ a = 189 ∨ a = 190) m m' ∧ k ≤ 30 := by
  have hbig := word_big n
  have LF := lay36_facts n
  have c193 : Holds m 193 n := st.dirs.dir.1
  have c196 : Holds m 196 ctx.Δ := st.dirs.dir.2.2.2.1
  have c212 : Holds m 212 (lay31OrdRec n) := dx.2.1
  unfold Holds at c193 c196 c212
  unfold ordCells36
  mstep bumpCell_spec (mult := 6) (dst := 189) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 189) (k := 64) (by cell_read)
  mlast copyWordCell_spec (dst := 190) (by cell_read)
  refine ⟨?_, by vr_val, by vr_frame, by omega⟩
  rw [show lay36Sample n = lay31OrdRec n + 6 * n + 64 by omega]
  vr_val

public theorem sample_dense36 {L : StaticData74 n} {I J : Finset (Fin n)} (e : J = I)
    (hJ : J.Nonempty) (hc : 0 < I.card) {D : ℕ} {u : Fin (D ^ 2) → Fin n}
    {m : Mem (wordWidth 96 n)} {B : ℕ} (hDD : D ≤ D ^ 2) (lB : 256 ≤ B)
    (cap : B + D ≤ segBase n 37)
    (h : ∀ i : Fin (D ^ 2), (i : ℕ) < D → Holds m (B + i) (dEntry36 L I hc u i).val) :
    SampleAt36 n B (denseSample36 L J hJ u D ++ []).length (denseSample36 L J hJ u D ++ []).get
      m := by
  subst e
  have hl : (denseSample36 L J hJ u D ++ []).length = D := by
    rw [List.append_nil, denseSample36_length, Nat.min_eq_left hDD]
  refine ⟨lB, by rw [hl]; exact cap, fun i ↦ ?_⟩
  have hi : (i : ℕ) < D := by have := i.isLt; omega
  have hi2 : (i : ℕ) < D ^ 2 := by omega
  have hi' : (i : ℕ) < (denseSample36 L J hJ u D).length := by
    rw [denseSample36_length, Nat.min_eq_left hDD]; exact hi
  have := h ⟨i, hi2⟩ hi
  simp only [List.get_eq_getElem, List.getElem_append_left hi']
  rw [denseSample36_getElem]
  exact this

public theorem hBatch_sel (ctx : Section74Context n) (L : StaticData74 n) (D j τ : ℕ)
    (p : Fin L.count) (b : Option (Fin L.G)) :
    ∀ v ∈ L.piece p, v ∈ hBatch ctx L D j τ p b ↔
      routeCode33 (route33 ctx L j τ p v) = 3 ∧ v ∈ univ.filter fun v ↦ batchOf L D v = b :=
  fun v hv ↦ by rw [mem_hBatch_route ctx L D j τ p b hv]; simp

public theorem hBatch_sub_piece (ctx : Section74Context n) (L : StaticData74 n) (D j τ : ℕ)
    (p : Fin L.count) (b : Option (Fin L.G)) : hBatch ctx L D j τ p b ⊆ L.piece p :=
  fun _ hv ↦ routeSet33_sub ctx L j τ p _ ((mem_hBatch ctx L D j τ p).1 hv).1

public theorem hBatch_sub_H (ctx : Section74Context n) (L : StaticData74 n) (D j τ : ℕ)
    (p : Fin L.count) (b : Option (Fin L.G)) : hBatch ctx L D j τ p b ⊆ routeSet33 ctx L j τ p .h :=
  fun _ hv ↦ ((mem_hBatch ctx L D j τ p).1 hv).1

public theorem scanD36_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n) {p : Fin L.count}
    (c178 : Holds m 178 p) {j τ : ℕ} (words : RouteWords33 ctx L j τ p (lay33Route n) m)
    {gC : ℕ} {g : Fin L.G} (hgC : 60 ≤ gC ∧ gC < 256) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) :
    MemSpec (scan36 (setTD gC) tstD) m fun k m' ↦
      ScanOut36 L p (hBatch ctx L ctx.Δ j τ p (some g)) m' ∧ FrameOn (scan36Writes n) m m' ∧
        k ≤ 144 * (L.piece p).card + 193 := by
  have hbig := word_big n
  have hS : ∀ v, (if v ∈ univ.filter (fun v ↦ batchOf L ctx.Δ v = some g) then 1 else 0) =
      (if L.grpOf v = g then 1 else 0) := fun v ↦ by
    by_cases h : L.grpOf v = g <;> simp [h, batchOf_eq_some_iff, hg]
  refine MemSpec.mono (scan36_spec st dx c178 words (hBatch_sub_piece ctx L _ j τ p _)
    (hBatch_sel ctx L _ j τ p _) (cT := 30)
    (fun m₁ F a40 a41 ↦ setTD_spec hgC a40 a41 (holds_frame F cgC (by omega) (by omega)))
    (fun m₁ v st₁ _ c43 _ c45 c54 ↦ MemSpec.mono (tstD_spec st₁ (g := g) c43 c45 c54)
      fun k m₂ ⟨h57, F, hk⟩ ↦ ⟨by rw [hS]; exact h57, F, hk⟩)) ?_
  rintro k m' ⟨o, F, hk⟩
  exact ⟨o, F, by omega⟩

public theorem scanS36_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n) {p : Fin L.count}
    (c178 : Holds m 178 p) {j τ : ℕ} (words : RouteWords33 ctx L j τ p (lay33Route n) m)
    (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec (scan36 setTS tstS) m fun k m' ↦
      ScanOut36 L p (hBatch ctx L ctx.Δ j τ p none) m' ∧ FrameOn (scan36Writes n) m m' ∧
        k ≤ 144 * (L.piece p).card + 213 := by
  have hbig := word_big n
  have hS : ∀ v, (if v ∈ univ.filter (fun v ↦ batchOf L ctx.Δ v = none) then 1 else 0) =
      (if L.groupSize (L.grpOf v) * ctx.Δ ^ 2 ≤ n then 1 else 0) := fun v ↦ by
    have := batchOf_none_iff L ctx.Δ v
    by_cases h : L.groupSize (L.grpOf v) * ctx.Δ ^ 2 ≤ n <;> simp [h, this]
  have st45 : ∀ m₁ : Mem (wordWidth 96 n), FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m₁ →
      Static74 m₁ ctx L := fun m₁ F ↦ go31_static_of_frame st (F.mono fun a h ↦ by omega)
  refine MemSpec.mono (scan36_spec st dx c178 words (hBatch_sub_piece ctx L _ j τ p _)
    (hBatch_sel ctx L _ j τ p _) (cT := 50)
    (fun m₁ F a40 a41 ↦ setTS_spec (st45 m₁ F) a40 a41)
    (fun m₁ v st₁ c193 c43 c44 c45 c54 ↦ MemSpec.mono (tstS_spec st₁ hΔ c43 c44 c45 c54 c193)
      fun k m₂ ⟨h57, F, hk⟩ ↦ ⟨by rw [hS]; exact h57, F, hk⟩)) ?_
  rintro k m' ⟨o, F, hk⟩
  exact ⟨o, F, by omega⟩

set_option maxHeartbeats 16000000 in

public theorem bt36DenseRest_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = []) (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty)
    (so : ScanOut36 L p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) m) :
    MemSpec (.seq smp36 (.seq ordCells36 (.seq
        (ord36Call bfs (symPar33 (.auxiliary t)) slot33StageSrc 189 190)
        (.seq (scan36 (setTD gC) tstD) bt36Calls)))) m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧ Holds m' gC g ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
        ordCost33 T n ctx.Δ + 144 * (L.piece p).card + 57 * ctx.Δ + 603 := by
  set I := hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) with hIdef
  have st := pre.cur.keep.static
  have hbig := word_big n
  have LF := lay36_facts n
  have Fa := lay33_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hc : 0 < I.card := Finset.card_pos.2 hne
  have hDD : ctx.Δ ≤ ctx.Δ ^ 2 := by
    rcases Nat.eq_zero_or_pos ctx.Δ with h | h
    · simp [h]
    · nlinarith
  have hDn : ctx.Δ ≤ n := hDD.trans hΔ
  have cells1 := type74_cells st pre.canon1
  have cells2 := type74_cells st pre.canon2
  obtain ⟨bw₀, ml₀, c52₀⟩ := so

  refine MemSpec.bind (smp36_spec hc st pre.cur.keep.dir pre.cur.draws hΔ ml₀ c52₀) ?_
  rintro k₁ m₁ ⟨samp, F₁, hk₁⟩
  have W₁ : ∀ a, ((60 ≤ a ∧ a < 70) ∨ sample36Writes n a) → local36Writes n a := fun a h ↦ by
    unfold sample36Writes at h; unfold local36Writes; omega
  have pre₁ := pre.local hbfs F₁ W₁
  have g₁ : Holds m₁ gC g := holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (W₁ _ w); omega

  refine MemSpec.bind (ordCells36_spec pre₁.cur.keep.static pre₁.cur.keep.dir) ?_
  rintro k₂ m₂ ⟨c189, c190, F₂, hk₂⟩
  have pre₂ := pre₁.local hbfs F₂ fun a h ↦ by unfold local36Writes; omega
  have g₂ : Holds m₂ gC g := holds_frame F₂ g₁ (by omega) (by omega)
  have samp₂ : ∀ i : Fin (ctx.Δ ^ 2), (i : ℕ) < ctx.Δ →
      Holds m₂ (lay36Sample n + i) (dEntry36 L I hc u i).val := fun i hi ↦
    holds_frame F₂ (samp i hi) (by omega) (by omega)

  have hE : denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g = I :=
    denseSet_eq_of_mem_denseEnum36 ctx L ctx.Δ st.valid j ((t : ℕ) + 1) hpP
      ((mem_denseEnum36 ctx L ctx.Δ j _ p g).2 hne)
  have hI' : (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g).Nonempty := hE ▸ hne
  have hlen : (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI' u ctx.Δ ++
      padD j g u).length = ctx.Δ := by
    rw [hpad, List.append_nil, denseSample36_length, Nat.min_eq_left hDD]
  have sample : SampleAt36 n (lay36Sample n) _ (denseW36 ctx L Ps padD u j t g hI') m₂ := by
    unfold denseW36
    rw [hpad]
    exact sample_dense36 hE hI' hc hDD (by omega) (by omega) samp₂
  refine MemSpec.bind (dense36Call_safe hbfs pre₂.cur pre₂.jc hd t g hI' (by rw [hlen]; omega)
    sample (cB := 189) (cK := 190) (by omega) (by omega) c189 (by rw [hlen]; exact c190)) ?_
  rintro k₃ m₃ ⟨bor, cur₃, -, rl₃, rw₃, sw₃, cl₃, F₃, hk₃⟩
  rw [hlen] at hk₃
  have pre₃ : BatchPre36 Ready ctx L raw padS u j t p crow rowB m₃ :=
    ⟨cur₃, cl₃ _ _ (by omega) (by omega) pre₂.jc,
      cl₃ _ _ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega) pre₂.c178,
      cl₃ _ _ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega) pre₂.c182,
      sw₃ _ _ (by decide) (by decide) pre₂.stS, rw₃ _ _ pre₂.words, rl₃ 1 _ cells1 pre₂.l1,
      pre.canon1, pre.lr1, rl₃ 2 _ cells2 pre₂.l2, pre.canon2, pre.lr2⟩
  have g₃ : Holds m₃ gC g := cl₃ _ _ (by omega) (by omega) g₂

  refine MemSpec.bind (scanD36_spec pre₃.cur.keep.static pre₃.cur.keep.dir pre₃.c178 pre₃.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ g₃ hg) ?_
  rintro k₄ m₄ ⟨⟨bw₄, -, -⟩, F₄, hk₄⟩
  have pre₄ := pre₃.local hbfs F₄ (scan36Writes_local n)
  have off₄ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have bor₄ : BatchOrderReady36 ctx L Ps padS padD u j t (some g) m₄ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₄ fun a l u w ↦ by
      have := local36_num n a (off₄ a w); omega
  have g₄ : Holds m₄ gC g := holds_frame F₄ g₃ (by omega) fun w ↦ by
    have := local36_num n _ (off₄ _ w); omega

  refine MemSpec.mono (calls36_post hcg hbfs pre₄ hp ht (hBatch_sub_H ctx L _ j _ p _) bor₄ bw₄)
    ?_
  rintro k₅ m₅ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₅, bor₅, F₅, hk₅⟩
  rw [← hIdef] at hk₅
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₅, bor₅,
    cell_keep_t31 F₅ (bt36CW_type n) (by omega) (by omega) (by omega) g₄, ?_, by omega⟩
  exact ((((F₁.mono fun a h ↦ Or.inl (W₁ a h)).trans
    (F₂.mono fun a h ↦ Or.inl (by unfold local36Writes; omega))).trans
    (F₃.mono fun a h ↦ Or.inr (Or.inl h))).trans
    (F₄.mono fun a h ↦ Or.inl (off₄ a h))).trans (F₅.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))

set_option maxHeartbeats 16000000 in

public theorem batch36Dense_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = []) (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty) :
    MemSpec (bt36Dense bfs (symPar33 (.auxiliary t)) gC) m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧ Holds m' gC g ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
        ordCost33 T n ctx.Δ + 288 * (L.piece p).card + 57 * ctx.Δ + 800 := by
  have hbig := word_big n
  have hc : 0 < (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).card := Finset.card_pos.2 hne
  have hcn : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).card ≤ n :=
    (Finset.card_le_univ _).trans (by simp)
  have LF := lay36_facts n
  unfold bt36Dense
  refine MemSpec.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have pre₁ := pre.local hbfs F₁ (scan36Writes_local n)
  have g₁ : Holds m₁ gC g := holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega
  have c52 := so.2.2
  unfold Holds at c52
  refine MemSpec.mono (iteCell_nonzero_spec c52 (ofNat_word_ne_zero hc (by omega))
    (bt36DenseRest_spec hcg hbfs pre₁ hp hpP ht hgC g₁ hg hΔ hd hpad hne so)) ?_
  rintro k m' ⟨k₀, rfl, oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, g', F, hk⟩
  exact ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, g',
    (F₁.mono fun a h ↦ Or.inl (scan36Writes_local n a h)).trans F, by omega⟩

set_option maxHeartbeats 4000000 in

public theorem batch36Dense_empty
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m)
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) (he : hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) = ∅)
    (sp : SymPar33) :
    MemSpec (bt36Dense bfs sp gC) m fun k m' ↦
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧ Holds m' gC g ∧
      FrameOn (local36Writes n) m m' ∧ k ≤ 144 * (L.piece p).card + 200 := by
  have hbig := word_big n
  have LF := lay36_facts n
  unfold bt36Dense
  refine MemSpec.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have c52 := so.2.2
  rw [he, Finset.card_empty] at c52
  unfold Holds at c52
  refine MemSpec.mono (iteCell_zero_spec c52 (skipStmt_spec m₁)) ?_
  rintro k m' ⟨k₀, rfl, rfl, rfl⟩
  exact ⟨pre.local hbfs F₁ (scan36Writes_local n), holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega,
    F₁.mono (scan36Writes_local n), by omega⟩

public theorem stage36_frame (n a : ℕ)
    (h : (140 ≤ a ∧ a < 151) ∨
      (lay31OrdSlot n slot33StageSrc ≤ a ∧ a < lay31OrdSlot n slot33StageSrc + n)) :
    type33Writes n a ∧ (a < segBase n 32 ∨ segBase n 33 ≤ a) ∧ a ≠ 176 ∧ a ≠ 178 ∧ a ≠ 182 ∧
      ¬ (lay31OrdSlot n slot33StageDst ≤ a ∧ a < lay31OrdSlot n slot33StageDst + n) ∧
      ¬ (lay33Route n ≤ a ∧ a < lay33Route n + n) ∧ ¬ (slotBase74 n 1 ≤ a ∧ a < slotBase74 n 3) ∧
      ¬ local36Writes n a := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have LF := lay36_facts n
  obtain ⟨e1, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
  obtain ⟨e2, -⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e1' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
    rw [e1]; unfold slot33StageSrc; ring
  have e2' : lay31OrdSlot n slot33StageDst = 29 * seg n + 4 * n := by
    rw [e2]; unfold slot33StageDst; ring
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  refine ⟨?_, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun w ↦ by have := local36_num n a w; omega⟩
  rcases h with h | h
  · exact Or.inl (by unfold type31Writes; omega)
  · exact Or.inr (Or.inr (by unfold stage33Writes; omega))

set_option maxHeartbeats 16000000 in

public theorem batch36Sparse_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty) :
    MemSpec bt36Sparse m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (pi36 ctx L ctx.Δ t Ps padS padD j none u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t none m' ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u) (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
        36 * n + 144 * (L.piece p).card + 280 := by
  have hbig := word_big n
  have Fa := lay33_facts n
  have LF := lay36_facts n
  have σ36 := pre.cur.keep.static.sigma_eq
  have c193 : Holds m 193 n := pre.cur.keep.static.dirs.dir.1
  have hc : 0 < (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).card := Finset.card_pos.2 hne
  have hcn : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).card ≤ n :=
    (Finset.card_le_univ _).trans (by simp)
  unfold bt36Sparse
  refine MemSpec.bind (batchReady36_sparse (Ps := Ps) (padD := padD) t ht σ36 pre.cur.sparse
    pre.cur.keep.dir c193 pre.c182) ?_
  rintro k₁ m₁ ⟨bor, F₁, hk₁⟩
  have hF := fun a h ↦ stage36_frame n a h
  have K₁ := keep33_low pre.cur.keep F₁ (fun a h ↦ (hF a h).1) (fun a h ↦ (hF a h).2.1)
  have cur₁ := cur36_type33_frame hbfs pre.cur (F₁.mono fun a h ↦ (hF a h).1) K₁.static
    K₁.posClean
  have pre₁ := pre.frame F₁ cur₁ (fun a h ↦ ⟨(hF a h).2.2.1, (hF a h).2.2.2.1, (hF a h).2.2.2.2.1⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.1 ⟨l, u⟩) (fun a l u h ↦ (hF a h).2.2.2.2.2.2.1 ⟨l, u⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.2.2.1 ⟨l, u⟩)
  refine MemSpec.bind (scanS36_spec pre₁.cur.keep.static pre₁.cur.keep.dir pre₁.c178 pre₁.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) hΔ) ?_
  rintro k₂ m₂ ⟨so, F₂, hk₂⟩
  have off₂ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have pre₂ := pre₁.local hbfs F₂ off₂
  have bor₂ : BatchOrderReady36 ctx L Ps padS padD u j t none m₂ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₂ fun a l u w ↦ by
      have := local36_num n a (off₂ a w); omega
  have c52 := so.2.2
  unfold Holds at c52
  refine MemSpec.mono (iteCell_nonzero_spec c52 (ofNat_word_ne_zero hc (by omega))
    (calls36_post hcg hbfs pre₂ hp ht (hBatch_sub_H ctx L _ j _ p _) bor₂ so.1)) ?_
  rintro k m' ⟨k₀, rfl, oA, oB, uu, oU, uc, ok, huc, l8, pre', bor', F, hk⟩
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor', ?_, by omega⟩
  exact ((F₁.mono fun a h ↦ Or.inr (Or.inr (Or.inl h))).trans
    (F₂.mono fun a h ↦ Or.inl (off₂ a h))).trans (F.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))

set_option maxHeartbeats 8000000 in

public theorem batch36Sparse_empty
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (ht : 0 < (t : ℕ))
    (hΔ : ctx.Δ ^ 2 ≤ n) (he : hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none = ∅) :
    MemSpec bt36Sparse m fun k m' ↦
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t none m' ∧ FrameOn (batch36Writes n) m m' ∧
      k ≤ 36 * n + 144 * (L.piece p).card + 280 := by
  have hbig := word_big n
  have σ36 := pre.cur.keep.static.sigma_eq
  have c193 : Holds m 193 n := pre.cur.keep.static.dirs.dir.1
  unfold bt36Sparse
  refine MemSpec.bind (batchReady36_sparse (Ps := Ps) (padD := padD) t ht σ36 pre.cur.sparse
    pre.cur.keep.dir c193 pre.c182) ?_
  rintro k₁ m₁ ⟨bor, F₁, hk₁⟩
  have hF := fun a h ↦ stage36_frame n a h
  have K₁ := keep33_low pre.cur.keep F₁ (fun a h ↦ (hF a h).1) (fun a h ↦ (hF a h).2.1)
  have cur₁ := cur36_type33_frame hbfs pre.cur (F₁.mono fun a h ↦ (hF a h).1) K₁.static
    K₁.posClean
  have pre₁ := pre.frame F₁ cur₁ (fun a h ↦ ⟨(hF a h).2.2.1, (hF a h).2.2.2.1, (hF a h).2.2.2.2.1⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.1 ⟨l, u⟩) (fun a l u h ↦ (hF a h).2.2.2.2.2.2.1 ⟨l, u⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.2.2.1 ⟨l, u⟩)
  refine MemSpec.bind (scanS36_spec pre₁.cur.keep.static pre₁.cur.keep.dir pre₁.c178 pre₁.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) hΔ) ?_
  rintro k₂ m₂ ⟨so, F₂, hk₂⟩
  have off₂ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have Fa := lay33_facts n
  have LF := lay36_facts n
  have bor₂ : BatchOrderReady36 ctx L Ps padS padD u j t none m₂ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₂ fun a l u w ↦ by
      have := local36_num n a (off₂ a w); omega
  have c52 := so.2.2
  rw [he, Finset.card_empty] at c52
  unfold Holds at c52
  refine MemSpec.mono (iteCell_zero_spec c52 (skipStmt_spec m₂)) ?_
  rintro k m' ⟨k₀, rfl, rfl, rfl⟩
  exact ⟨pre₁.local hbfs F₂ off₂, bor₂, (F₁.mono fun a h ↦ Or.inr (Or.inr (Or.inl h))).trans
    (F₂.mono fun a h ↦ Or.inl (off₂ a h)), by omega⟩

public theorem conv33Charge_add (cg K : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    conv33Charge cg ctx L raw j p f I so ta + K * (n + 1) ≤
      conv33Charge (cg + K) ctx L raw j p f I so ta := by
  unfold conv33Charge
  set X := legPieceCost33 ctx L raw j p f I so ta
  have h1 : n + 1 ≤ (lg31 n + 1) * (X + n + 1) :=
    calc n + 1 ≤ X + n + 1 := by omega
      _ ≤ (lg31 n + 1) * (X + n + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : K * (n + 1) ≤ K * (lg31 n + 1) * (X + n + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  have e : (cg + K) * (lg31 n + 1) * (X + n + 1) =
      cg * (lg31 n + 1) * (X + n + 1) + K * (lg31 n + 1) * (X + n + 1) := by ring
  omega

public theorem batch36Dense_cost_absorb {k A A' B B' C C' S O P D : ℕ}
    (hk : k ≤ A + B + C + 3 * cv33SetCost + S + O + 288 * P + 57 * D + 800)
    (hA : A + 1400 * (n + 1) ≤ A') (hB : B ≤ B') (hC : C ≤ C') (hP : P ≤ n) (hD : D ≤ n) :
    k ≤ A' + B' + C' + S + O := by
  unfold cv33SetCost at hk
  omega

public theorem batch36Sparse_cost_absorb {k A A' B B' C C' S P : ℕ}
    (hk : k ≤ A + B + C + 3 * cv33SetCost + S + 36 * n + 144 * P + 280)
    (hA : A + 1100 * (n + 1) ≤ A') (hB : B ≤ B') (hC : C ≤ C') (hP : P ≤ n) :
    k ≤ A' + B' + C' + S := by
  unfold cv33SetCost at hk
  omega

end Batch

end BeyondImp036Batch

#print axioms BeyondImp036Batch.lay36_facts
#print axioms BeyondImp036Batch.cs33_get_cnt
#print axioms BeyondImp036Batch.sc36Body_spec
#print axioms BeyondImp036Batch.ss31Cnt_block_top
#print axioms BeyondImp036Batch.sc36Loop_spec
#print axioms BeyondImp036Batch.mem_hBatch_route
#print axioms BeyondImp036Batch.batchOf_none_iff
#print axioms BeyondImp036Batch.sc36Setup_spec
#print axioms BeyondImp036Batch.scan36_spec
#print axioms BeyondImp036Batch.setTD_spec
#print axioms BeyondImp036Batch.setTS_spec
#print axioms BeyondImp036Batch.tstD_spec
#print axioms BeyondImp036Batch.tstS_spec
#print axioms BeyondImp036Batch.BatchWords36.frame
#print axioms BeyondImp036Batch.lay36W_off_conv
#print axioms BeyondImp036Batch.selB36
#print axioms BeyondImp036Batch.cell_keep_t33
#print axioms BeyondImp036Batch.bt36CW_type
#print axioms BeyondImp036Batch.cell_keep_t31
#print axioms BeyondImp036Batch.bt36Calls_spec
#print axioms BeyondImp036Batch.local36_num
#print axioms BeyondImp036Batch.scan36Writes_local
#print axioms BeyondImp036Batch.cur36_local_frame
#print axioms BeyondImp036Batch.BatchPre36.frame
#print axioms BeyondImp036Batch.BatchPre36.local
#print axioms BeyondImp036Batch.smp36Body_spec
#print axioms BeyondImp036Batch.smp36_spec
#print axioms BeyondImp036Batch.batch36Writes_off
#print axioms BeyondImp036Batch.calls36_post
#print axioms BeyondImp036Batch.ordCells36_spec
#print axioms BeyondImp036Batch.sample_dense36
#print axioms BeyondImp036Batch.hBatch_sel
#print axioms BeyondImp036Batch.hBatch_sub_piece
#print axioms BeyondImp036Batch.hBatch_sub_H
#print axioms BeyondImp036Batch.scanD36_spec
#print axioms BeyondImp036Batch.scanS36_spec
#print axioms BeyondImp036Batch.bt36DenseRest_spec
#print axioms BeyondImp036Batch.batch36Dense_spec
#print axioms BeyondImp036Batch.batch36Dense_empty
#print axioms BeyondImp036Batch.stage36_frame
#print axioms BeyondImp036Batch.batch36Sparse_spec
#print axioms BeyondImp036Batch.batch36Sparse_empty
#print axioms BeyondImp036Batch.conv33Charge_add
#print axioms BeyondImp036Batch.batch36Dense_cost_absorb
#print axioms BeyondImp036Batch.batch36Sparse_cost_absorb
