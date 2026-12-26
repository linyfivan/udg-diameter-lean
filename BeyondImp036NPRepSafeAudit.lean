module

public import BeyondImp036NPBfsPilotAudit
public import BeyondImp033ViewsAudit
public import BeyondImp035SpecAudit
public import BeyondImp036DriverAudit

set_option autoImplicit false

namespace BeyondImp036NPRepSafe

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp036Param
  BeyondImp033Layout BeyondImp033Rep BeyondImp033Spec BeyondImp033Views BeyondImp036NPBfsPilot

variable {n : ℕ}

theorem bindFree {w : ℕ} {U : Catalogue w} {a d : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (hs : MemSpec a m Q) (hd : ∀ k m', Q k m' → SafeAtG U d m') (hf : a.RealFree = true) :
    SafeAtG U (.seq a d) m :=
  SafeAtG.bind hs (SafeAtG.of_realFree_memSpec hf hs) hd

local macro "sstep " e:term : tactic =>
  `(tactic| (refine bindFree $e ?_ (by rfl); intro _ _ h; obtain ⟨h1, h2⟩ := h; subst h1 h2))

private theorem centerSkip_spec'
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C tb P : ℕ} {row : Fin n → Fin n → Bool} {draw : Fin n → Bool} {i : ℕ}
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192) (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hi : i < n) (hd : draw ⟨i, hi⟩ = false)
    (inv : ScanState Ready ctx L C tb P row draw m i m₁) :
    MemSpec (.seq (iteCell (C + 16) skipStmt (rowReport bfs C))
      (.seq (addConstCell (C + 7) (C + 7) 1)
      (.seq (addConstCell (C + 8) (C + 8) 2) (subConstCell (C + 6) (C + 6) 1))))
      (cellUpdate m₁ (C + 16) (.word (bitWord _ false)))
      fun k' m' ↦ ScanState Ready ctx L C tb P row draw m (i + 1) m' ∧ k' ≤ 23 := by
  obtain ⟨hle, h6, h7, h8, h9, h1, words, ready₁, st₁, f⟩ := inv
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have hsucc := scanIdx_succ draw hi
  rw [hd] at hsucc
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hsucc
  refine MemSpec.bind (iteCell_zero_spec (by rw [cellUpdate_same]; rfl) (skipStmt_spec _)) ?_
  rintro _ _ ⟨k₀, rfl, rfl, rfl⟩
  mstep addConstCell_spec (by vr_read h7)
  mstep addConstCell_spec (by vr_read h8)
  mlast subConstCell_spec (by vr_read h6)
  refine ⟨?_, by omega⟩
  unfold ScanState
  rw [hsucc]
  refine ⟨by omega, by vr_val, by vr_val, by vr_val, by vr_read h9, by vr_read h1,
    sampledMembershipWords_frame words fun j h1 h2 ↦ ?_,
    hbfs.ready_update (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready₁
      (by omega)) (by omega)) (by omega)) (by omega),
    (((st₁.update_control (by omega)).update_control (by omega)).update_control
      (by omega)).update_control (by omega), by vr_frame⟩
  rw [List.length_map] at h2
  have l1 := Nat.mul_le_mul_left n (scanIdx_length_le draw i)
  have l2 := Nat.mul_le_mul_left n hi.le
  simp (disch := omega) only [cellUpdate_other]

private theorem centerRow_spec'
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C tb P k lo hi : ℕ} {nbr : Bool} {draw : Fin n → Bool} {i : ℕ}
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192) (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (hi' : i < n) (hd : draw ⟨i, hi'⟩ = true)
    (inv : ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m i m₁) :
    MemSpec (.seq (iteCell (C + 16) skipStmt (rowReport bfs C))
      (.seq (addConstCell (C + 7) (C + 7) 1)
      (.seq (addConstCell (C + 8) (C + 8) 2) (subConstCell (C + 6) (C + 6) 1))))
      (cellUpdate m₁ (C + 16) (.word (bitWord _ true)))
      fun k' m' ↦ ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m (i + 1) m' ∧
        k' ≤ rowSteps T 153 n + 21 := by
  obtain ⟨hle, h6, h7, h8, h9, h1, words, ready₁, st₁, f⟩ := inv
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have one : 1 < 2 ^ wordWidth 96 n := by omega
  have hsucc := scanIdx_succ draw hi'
  rw [hd] at hsucc
  simp only [↓reduceIte] at hsucc
  have hlenle := scanIdx_length_le draw i
  generalize hl : (scanIdx draw i).length = len at *
  have hlen1 : (scanIdx draw (i + 1)).length = len + 1 := by
    rw [hsucc, List.length_append, hl]
    rfl
  have hmul : n * (len + 1) = n * len + n := Nat.mul_succ n len
  have hmul2 : n * (len + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have rd : ∀ a, C ≤ a → a < C + 6 → a ≠ C + 1 →
      m₁ (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) :=
    fun a h1 h2 h3 ↦ f.read (by omega) (by omega)
  refine MemSpec.bind (iteCell_nonzero_spec (cellUpdate_same _ _ _) (one_ne_zero_bitvec one)
    (rowReport_spec hbfs ⟨i, hi'⟩ (st₁.update_control (by omega))
      (hbfs.ready_update ready₁ (by omega)) lowC highC (P := P + n * len) (by omega)
      (by omega) hk loFit hiFit (by vr_read h1)
      (by vr_read ((rd (C + 2) (by omega) (by omega) (by omega)).trans kCell))
      (by vr_read ((rd (C + 3) (by omega) (by omega) (by omega)).trans nbrCell))
      (by vr_read ((rd (C + 4) (by omega) (by omega) (by omega)).trans loCell))
      (by vr_read ((rd (C + 5) (by omega) (by omega) (by omega)).trans hiCell))
      (by vr_read h8) (by vr_read h9))) ?_
  rintro _ m₃ ⟨k₀, rfl, rows, wp3, rc3, ready₃, st₃, f₃, c₃⟩
  have r7 : m₃ (BitVec.ofNat _ (C + 7)) = some (.word (BitVec.ofNat _ (tb + i))) := by
    rw [f₃.read (by omega) (by omega)]; vr_read h7
  have r8 : m₃ (BitVec.ofNat _ (C + 8)) =
      some (.word (BitVec.ofNat _ (regionBase n .input + 1 + 2 * i))) := by
    rw [f₃.read (by omega) (by omega)]; vr_read h8
  have r6 : m₃ (BitVec.ofNat _ (C + 6)) = some (.word (BitVec.ofNat _ (n - i))) := by
    rw [f₃.read (by omega) (by omega)]; vr_read h6
  mstep addConstCell_spec r7
  mstep addConstCell_spec (by vr_read r8)
  mlast subConstCell_spec (by vr_read r6)
  have f13 : FrameOn (fun j ↦ j < 128 ∨ j = C + 1 ∨ (C + 6 ≤ j ∧ j < C + 19) ∨
      (256 ≤ j ∧ j < seg n) ∨
      (regionBase n .bfsWork ≤ j ∧ j < regionBase n .bfsWork + seg n) ∨
      (P ≤ j ∧ j < P + n * (len + 1))) m₁ m₃ :=
    ((FrameOn.refl _ _).update (by omega) (by omega)).trans (f₃.mono fun j h ↦ by omega)
  refine ⟨?_, by omega⟩
  unfold ScanState
  rw [hlen1]
  refine ⟨by omega, by vr_val, by vr_val, by vr_val, by vr_read rc3, ?_, ?_,
    hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready₃
      (by omega)) (by omega)) (by omega),
    ((st₃.update_control (by omega)).update_control (by omega)).update_control (by omega), ?_⟩
  · vr_read (wp3.trans (holds_word_congr (by omega)))
  · rw [hsucc, List.map_append, List.map_singleton]
    refine sampledMembershipWords_snoc (sampledMembershipWords_frame words
      fun j h1 h2 ↦ ?_) ?_
    · rw [List.length_map, hl] at h2
      simp (disch := omega) only [cellUpdate_other]
      rw [f₃.read (by omega) (by omega), cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    · intro j hj
      have hj' : j < n := by simpa using hj
      rw [List.length_map, hl]
      simp (disch := omega) only [cellUpdate_other]
      exact rows j hj
  · refine (f.mono fun j h ↦ by omega).trans ?_
    vr_frame

private theorem centerBody_spec'
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C tb P k lo hi : ℕ} {nbr : Bool} {draw : Fin n → Bool} {i : ℕ}
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (bitsLo : regionBase n .table ≤ tb) (bitsHi : tb + n ≤ regionBase n .staticData)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (bits : ∀ c : Fin n,
      m (BitVec.ofNat _ (tb + c)) = some (.word (bitWord (wordWidth 96 n) (draw c))))
    (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (hi' : i < n) (inv : ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m i m₁) :
    MemSpec (centerBody bfs C) m₁ fun k' m' ↦
      ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m (i + 1) m' ∧
        k' + 4 ≤ 34 + if draw ⟨i, hi'⟩ then rowSteps T 153 n else 0 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have h7 := inv.2.2.1
  have f := inv.2.2.2.2.2.2.2.2.2
  have bit : m₁ (BitVec.ofNat _ (tb + i + 0)) =
      some (.word (bitWord (wordWidth 96 n) (draw ⟨i, hi'⟩))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega)]
    exact bits ⟨i, hi'⟩
  unfold centerBody
  mstep derefWordCell_spec (p := tb + i) h7 bit
  cases hd : draw ⟨i, hi'⟩
  · refine MemSpec.mono (centerSkip_spec' hbfs lowC highC rowsLo rowsFit hi' hd inv) ?_
    rintro k' m' ⟨s, c⟩
    exact ⟨s, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  · refine MemSpec.mono (centerRow_spec' hbfs lowC highC rowsLo rowsFit hk loFit hiFit kCell
      nbrCell loCell hiCell hi' hd inv) ?_
    rintro k' m' ⟨s, c⟩
    exact ⟨s, by simp only [↓reduceIte]; omega⟩

public theorem centerBody_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m m₁ : Mem (wordWidth 96 n)} {tb P k lo hi : ℕ} {nbr : Bool} {draw : Fin n → Bool} {i : ℕ}
    (bitsLo : regionBase n .table ≤ tb) (bitsHi : tb + n ≤ regionBase n .staticData)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (bits : ∀ c : Fin n,
      m (BitVec.ofNat _ (tb + c)) = some (.word (bitWord (wordWidth 96 n) (draw c))))
    (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi)
    (hi' : i < n) (inv : ScanState (fun _ ctx m ↦ BfsReady74 ctx.point m) (main36Ctx point L) L
      128 tb P (reportedRow (main36Ctx point L) nbr lo hi k) draw m i m₁) :
    SafeAtG (BaselineEntry36 point) (centerBody bfs74 128) m₁ := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨hle, h6, h7, h8, h9, h1, -, ready₁, st₁, f⟩ := inv
  have bit : m₁ (BitVec.ofNat _ (tb + i + 0)) =
      some (.word (bitWord (wordWidth 96 n) (draw ⟨i, hi'⟩))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega)]
    exact bits ⟨i, hi'⟩
  have hlenle := scanIdx_length_le draw i
  generalize hl : (scanIdx draw i).length = len at *
  have hmul : n * (len + 1) = n * len + n := Nat.mul_succ n len
  have hmul2 : n * (len + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have rd : ∀ a, 128 ≤ a → a < 128 + 6 → a ≠ 128 + 1 →
      m₁ (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) :=
    fun a h1 h2 h3 ↦ f.read (by omega) (by omega)
  unfold centerBody
  sstep derefWordCell_spec (p := tb + i) h7 bit
  refine SafeAtG.seq (P := fun _ ↦ True) ?_ (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl rfl
  refine SafeAtG.iteCell (by omega) (cellUpdate_same _ _ _)
    (fun _ ↦ SafeAtG.of_realFree_check rfl rfl) fun _ ↦ ?_
  refine SafeAtG.unit fun σ hσ ↦ .row ?_
  rw [hσ]
  exact ⟨L, ⟨i, hi'⟩, P + n * len, len, k, lo, hi, nbr,
    rowEntryAt36_of_hyps ⟨i, hi'⟩ (st₁.update_control (by omega))
      (bfs74_seeds.ready_update ready₁ (by omega)) (by omega) (by omega) hk loFit hiFit
      (by vr_read h1)
      (by vr_read ((rd (128 + 2) (by omega) (by omega) (by omega)).trans kCell))
      (by vr_read ((rd (128 + 3) (by omega) (by omega) (by omega)).trans nbrCell))
      (by vr_read ((rd (128 + 4) (by omega) (by omega) (by omega)).trans loCell))
      (by vr_read ((rd (128 + 5) (by omega) (by omega) (by omega)).trans hiCell))
      (by vr_read h8) (by vr_read h9)⟩

public theorem view74RowsProgram_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {tb P k lo hi : ℕ} {nbr : Bool} {draw : Fin n → Bool}
    (st : Static74 m (main36Ctx point L) L)
    (ready : BfsReady74 (main36Ctx point L).point m)
    (bitsLo : regionBase n .table ≤ tb) (bitsHi : tb + n ≤ regionBase n .staticData)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (bits : ∀ c : Fin n,
      m (BitVec.ofNat _ (tb + c)) = some (.word (bitWord (wordWidth 96 n) (draw c))))
    (tbCell : Holds m 128 tb) (wpCell : Holds m (128 + 1) P) (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi) :
    SafeAtG (BaselineEntry36 point) (view74RowsProgram bfs74 128) m := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dI := dB .input
  have hdI : dir74Base .input = 225 := rfl
  have hN : dir74N = 193 := rfl
  have hbfs := bfs74_seeds
  unfold view74RowsProgram
  sstep copyWordCell_spec (by vr_read dN)
  sstep copyWordCell_spec (by vr_read tbCell)
  sstep addConstCell_spec (by vr_read dI)
  sstep subCells_spec (by vr_read) (by vr_read)
  have hiOf : ∀ i m₁ v, ScanState (fun _ ctx m ↦ BfsReady74 ctx.point m) (main36Ctx point L) L
      128 tb P (reportedRow (main36Ctx point L) nbr lo hi k) draw m i m₁ →
      m₁ (BitVec.ofNat _ (128 + 6)) = some (.word v) → v ≠ 0 → i < n := by
    intro i m₁ v inv hv nz
    have h6 := inv.2.1
    by_contra hc
    apply nz
    have e := Value.word.inj (Option.some.inj (hv.symm.trans h6))
    rw [e, show n - i = 0 by omega]
    rfl
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i, ScanState (fun _ ctx m ↦ BfsReady74 ctx.point m)
    (main36Ctx point L) L 128 tb P (reportedRow (main36Ctx point L) nbr lo hi k) draw m i m')
    (by omega) ?guard ?post ?safe ?start
  case guard =>
    rintro m' ⟨i, -, cnt, -⟩
    exact ⟨_, cnt⟩
  case post =>
    rintro m₁ v ⟨i, inv⟩ hv nz
    have hi := hiOf i m₁ v inv hv nz
    exact (PostOn.of_memSpec (centerBody_spec' hbfs (by omega) (by omega) bitsLo bitsHi rowsLo
      rowsFit hk loFit hiFit bits kCell nbrCell loCell hiCell hi inv)).mono
      fun _ ⟨_, s, _⟩ ↦ ⟨i + 1, s⟩
  case safe =>
    rintro m₁ v ⟨i, inv⟩ hv nz
    exact centerBody_safe bitsLo bitsHi rowsLo rowsFit hk loFit hiFit bits kCell nbrCell loCell
      hiCell (hiOf i m₁ v inv hv nz) inv
  case start =>
    have e0 : scanIdx draw 0 = [] := by simp [scanIdx]
    refine ⟨0, ?_⟩
    unfold ScanState
    rw [e0]
    refine ⟨Nat.zero_le _, by vr_val, by vr_val, by vr_val, ?_, ?_, trivial,
      hbfs.ready_update (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready
        (by omega)) (by omega)) (by omega)) (by omega),
      ((((st.update_control (by omega)).update_control (by omega)).update_control
        (by omega)).update_control (by omega)), by vr_frame⟩
    · simp (disch := omega) only [Holds, cellUpdate_same, List.length_nil, Nat.sub_self]
    · simp (disch := omega) only [Holds, cellUpdate_other, List.length_nil, Nat.mul_zero,
        Nat.add_zero]
      exact wpCell

private theorem rtRowBody_step {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C P A q k lo hi i : ℕ} {nbr : Bool} (ids : Fin q → Fin n)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + q * n < 2 ^ wordWidth 96 n)
    (idsLo : regionBase n .bfsWork + seg n ≤ A) (idsFit : A + q < 2 ^ wordWidth 96 n)
    (disj : A + q ≤ P ∨ P + q * n ≤ A)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (idCells : ∀ ℓ : Fin q, Holds m (A + ℓ) (ids ℓ))
    (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (inv : RepTableState ctx L C P A q
      (fun ℓ s ↦ repColumnBit ctx.graph ctx.kind nbr lo hi k (ids ℓ) s) m (i + 1) m₁) :
    MemSpec (rtRowBody bfs C) m₁ fun c m' ↦ RepTableState ctx L C P A q
      (fun ℓ s ↦ repColumnBit ctx.graph ctx.kind nbr lo hi k (ids ℓ) s) m i m' ∧
      c ≤ rtColumnSteps T n + 19 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨hle, h6, h7, h1, rows, ready₁, st₁, f⟩ := inv

  have hj : q - (i + 1) < q := by omega
  let ℓ₀ : Fin q := ⟨q - (i + 1), hj⟩
  have hjn : (q - (i + 1)) * n + n ≤ q * n := by
    have := Nat.mul_le_mul_right n (show q - (i + 1) + 1 ≤ q by omega)
    rwa [Nat.succ_mul] at this
  have hqi : (q - i) * n = (q - (i + 1)) * n + n := by
    rw [show q - i = q - (i + 1) + 1 by omega, Nat.succ_mul]
  have rid : Holds m₁ (A + (q - (i + 1))) (ids ℓ₀) := by
    unfold Holds
    rw [f.read (i := A + (q - (i + 1))) (by omega) (by unfold repTableW; omega)]
    exact idCells ℓ₀
  have rm : ∀ j, C + 2 ≤ j → j ≤ C + 5 → m₁ (BitVec.ofNat _ j) = m (BitVec.ofNat _ j) :=
    fun j h1 h2 ↦ f.read (by omega) (by unfold repTableW; omega)
  have k1 : Holds m₁ (C + 2) k := by
    unfold Holds; rw [rm (C + 2) (by omega) (by omega)]; exact kCell
  have nbr1 : m₁ (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)) := by
    rw [rm (C + 3) (by omega) (by omega)]; exact nbrCell
  have lo1 : Holds m₁ (C + 4) lo := by
    unfold Holds; rw [rm (C + 4) (by omega) (by omega)]; exact loCell
  have hi1 : Holds m₁ (C + 5) hi := by
    unfold Holds; rw [rm (C + 5) (by omega) (by omega)]; exact hiCell
  unfold rtRowBody
  mstep derefWordCell_spec (p := A + (q - (i + 1))) h7 (by vr_read rid)
  have fC : FrameOn (fun x ↦ x = C) m₁
      (cellUpdate m₁ C (.word (BitVec.ofNat _ (ids ℓ₀)))) :=
    (FrameOn.refl _ _).update (by omega) rfl
  obtain ⟨st₂, ready₂⟩ := rt_keep st₁ ready₁ fC fun x h ↦ by omega
  refine MemSpec.bind (rtColumn_spec hbfs (ids ℓ₀) (P := P + (q - (i + 1)) * n) st₂ ready₂
    lowC highC (by omega) (by omega) hk loFit hiFit (by vr_read) (by vr_read h1)
    (by vr_read k1) (by vr_read nbr1) (by vr_read lo1) (by vr_read hi1)) ?_
  rintro c₃ m₃ ⟨bits, wp3, ready₃, st₃, f₃, cost₃⟩
  have r7 : Holds m₃ (C + 7) (A + (q - (i + 1))) := by
    unfold Holds
    rw [f₃.read (i := C + 7) (by omega) (by unfold rtColumnW; omega)]
    vr_read h7
  have r6 : Holds m₃ (C + 6) (i + 1) := by
    unfold Holds
    rw [f₃.read (i := C + 6) (by omega) (by unfold rtColumnW; omega)]
    vr_read h6
  mstep addConstCell_spec r7
  mlast subConstCell_spec (by vr_read r6)
  have fE : FrameOn (fun x ↦ x = C + 6 ∨ x = C + 7) m₃
      (cellUpdate (cellUpdate m₃ (C + 7)
        (.word (BitVec.ofNat _ (A + (q - (i + 1)) + 1)))) (C + 6)
        (.word (BitVec.ofNat _ (i + 1 - 1)))) := by
    vr_frame
  obtain ⟨st₄, ready₄⟩ := rt_keep st₃ ready₃ fE fun x h ↦ by omega
  refine ⟨⟨by omega, by vr_val, by vr_val, ?_, fun ℓ hℓ s ↦ ?_, ready₄, st₄, ?_⟩, by omega⟩
  · simp (disch := omega) only [Holds, cellUpdate_other]
    rw [hqi, ← Nat.add_assoc]
    exact wp3
  · have hs := s.isLt
    have hq1 : (ℓ : ℕ) * n + n ≤ q * n := by
      have := Nat.mul_le_mul_right n (show (ℓ : ℕ) + 1 ≤ q by omega)
      rwa [Nat.succ_mul] at this
    unfold Holds
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    by_cases hl : (ℓ : ℕ) = q - (i + 1)
    · obtain rfl : ℓ = ℓ₀ := Fin.ext hl
      exact bits s
    · have hlt : (ℓ : ℕ) < q - (i + 1) := by omega
      have hl1 : (ℓ : ℕ) * n + n ≤ (q - (i + 1)) * n := by
        have := Nat.mul_le_mul_right n (show (ℓ : ℕ) + 1 ≤ q - (i + 1) by omega)
        rwa [Nat.succ_mul] at this
      rw [f₃.read (i := P + ℓ * n + s) (by omega) (by unfold rtColumnW; omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      exact rows ℓ hlt s
  · refine (f.trans ((fC.mono fun x h ↦ by unfold repTableW; omega).trans
      ((f₃.mono fun x h ↦ ?_).trans (fE.mono fun x h ↦ by unfold repTableW; omega))))
    unfold rtColumnW at h
    unfold repTableW
    omega

public theorem repTable74_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {C P A q k lo hi : ℕ} {nbr : Bool} (ids : Fin q → Fin n)
    (st : Static74 m (main36Ctx point L) L)
    (ready : BfsReady74 (main36Ctx point L).point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + q * n < 2 ^ wordWidth 96 n)
    (idsLo : regionBase n .bfsWork + seg n ≤ A) (idsFit : A + q < 2 ^ wordWidth 96 n)
    (disj : A + q ≤ P ∨ P + q * n ≤ A)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (idCells : ∀ ℓ : Fin q, Holds m (A + ℓ) (ids ℓ))
    (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (qCell : Holds m (C + 6) q) (ipCell : Holds m (C + 7) A) :
    SafeAtG (BaselineEntry36 point) (repTable74 bfs74 C) m := by
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have pred : ∀ i m₁ v, RepTableState (main36Ctx point L) L C P A q
      (fun ℓ s ↦ repColumnBit (main36Ctx point L).graph (main36Ctx point L).kind nbr lo hi
        k (ids ℓ) s) m i m₁ →
      m₁ (BitVec.ofNat _ (C + 6)) = some (.word v) → v ≠ 0 → ∃ i', i = i' + 1 := by
    intro i m₁ v inv hv nz
    refine ⟨i - 1, ?_⟩
    by_contra hc
    apply nz
    have e := Value.word.inj (Option.some.inj (hv.symm.trans inv.2.1))
    rw [e, show i = 0 by omega]
    rfl
  unfold repTable74
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i, RepTableState (main36Ctx point L) L C P A q
    (fun ℓ s ↦ repColumnBit (main36Ctx point L).graph (main36Ctx point L).kind nbr lo hi
      k (ids ℓ) s) m i m') (by omega) ?guard ?post ?safe ?start
  case guard =>
    rintro m' ⟨i, -, cnt, -⟩
    exact ⟨_, cnt⟩
  case post =>
    rintro m₁ v ⟨i, inv⟩ hv nz
    obtain ⟨i', rfl⟩ := pred i m₁ v inv hv nz
    exact (PostOn.of_memSpec (rtRowBody_step bfs74_core ids lowC highC outLo outFit idsLo idsFit
      disj hk loFit hiFit idCells kCell nbrCell loCell hiCell inv)).mono
      fun _ ⟨_, s, _⟩ ↦ ⟨i', s⟩
  case safe =>
    rintro m₁ v ⟨i, inv⟩ hv nz
    obtain ⟨i', rfl⟩ := pred i m₁ v inv hv nz
    exact rtRowBody_safe ids lowC highC outLo outFit idsLo idsFit disj hk loFit hiFit idCells
      kCell nbrCell loCell hiCell inv
  case start =>
    exact ⟨q, le_rfl, qCell, by simpa using ipCell, by simpa using wpCell,
      fun ℓ hℓ ↦ by omega, ready, st, FrameOn.refl _ _⟩

public theorem view74Rows_paper_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {P : ℕ} (j : Fin (main36Ctx point L).rounds)
    (s : Fin (2 * (main36Ctx point L).σ + 1))
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (st : Static74 m (main36Ctx point L) L)
    (ready : BfsReady74 (main36Ctx point L).point m)
    (tableFit : regionBase n .table +
      (main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n) ≤
      regionBase n .staticData)
    (table : ∀ q : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)),
      m (BitVec.ofNat _ (regionBase n .table + q)) =
        some (.word (bitWord (wordWidth 96 n) (raw q))))
    (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : (main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j < 2 ^ wordWidth 96 n)
    (tbCell : Holds m 128 (regionBase n .table +
      familyBitOffset (main36Ctx point L).σ n j s))
    (wpCell : Holds m (128 + 1) P)
    (kCell : Holds m (128 + 2) ((main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j))
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _
      (familyParams (main36Ctx point L).σ (slotFamily (main36Ctx point L).σ s)).1)))
    (loCell : Holds m (128 + 4)
      (familyParams (main36Ctx point L).σ (slotFamily (main36Ctx point L).σ s)).2.1)
    (hiCell : Holds m (128 + 5)
      (familyParams (main36Ctx point L).σ (slotFamily (main36Ctx point L).σ s)).2.2) :
    SafeAtG (BaselineEntry36 point) (view74RowsProgram bfs74 128) m := by
  generalize hctx : main36Ctx point L = ctx at *
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have seg256 := segments_fit n
  have sig := st.sigma_eq
  obtain ⟨loLe, hiLe⟩ := familyParams_le ctx.σ s
  let draw : Fin ((2 * ctx.σ + 1) * n) → Bool := fun i ↦ raw (roundTableIndex j i)
  have bitsHi : regionBase n .table + familyBitOffset ctx.σ n j s + n ≤
      regionBase n .staticData := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : familyBitOffset ctx.σ 0 j s = 0 := by simp [familyBitOffset]
      omega
    · have := (roundTableIndex j (finProdFinEquiv (s, (⟨n - 1, by omega⟩ : Fin n)))).isLt
      rw [roundTableIndex_family] at this
      simp only [] at this
      omega
  subst hctx
  exact view74RowsProgram_safe (draw := fun c ↦ draw (finProdFinEquiv (s, c)))
    st ready (by omega) bitsHi rowsLo rowsFit hk (by omega) (by omega)
    (fun c ↦ by
      rw [Nat.add_assoc, ← roundTableIndex_family j s c]
      exact table _)
    tbCell wpCell kCell nbrCell loCell hiCell

set_option maxHeartbeats 8000000 in
private theorem rp31Program_safe_aux {point : UDG.Spec.Input n}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (hctx : ctx = main36Ctx point L)
    (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (s : Fin (2 * ctx.σ + 1)) {f : RoundRowFamily} (hs : slotFamily ctx.σ s = f) {I B : ℕ}
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (iLo : regionBase n .views + seg n ≤ I) (iFit : I + 2 * n + 1 < 2 ^ wordWidth 96 n)
    (bLo : regionBase n .views + seg n ≤ B) (bFit : B + n * n < 2 ^ wordWidth 96 n)
    (disj : I + 2 * n + 1 ≤ B ∨ B + n * n ≤ I)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (caller : Rp31Caller m (regionBase n .table + familyBitOffset ctx.σ n j s)
      (bitWord _ (familyParams ctx.σ f).1) (familyParams ctx.σ f).2.1 (familyParams ctx.σ f).2.2
      (ctx.E - 4 * ctx.Δ + j) I B) :
    SafeAtG (BaselineEntry36 point) (rp31Program bfs74) m := by
  subst hs
  have hbfs := bfs74_core
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have low := low_le_seg n
  have segFit := segments_fit n
  have quad := quadratic_le_seg n
  have hR : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have hSo : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have big : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have nn : n * n + 4 * n + 8 ≤ seg n := by nlinarith
  have sig := st.sigma_eq
  obtain ⟨loLe, hiLe⟩ := familyParams_le ctx.σ s
  set Rb := regionBase n .rows with hRb
  set Vb := regionBase n .views with hVb
  set Mb := regionBase n .sort with hMb
  set idx := familyIdx (fun i ↦ raw (roundTableIndex j i)) s with hidx
  have hZ : idx.length ≤ n := familyIdx_length_le _ _
  have nZ : n * idx.length ≤ n * n := Nat.mul_le_mul_left _ hZ
  set lab := rp31Lab ctx raw j s with hlab
  set labN := rp31LabN lab with hlabN
  set q := (rp31Reps labN n).length with hqdef
  have hq : q ≤ n := rp31Reps_length_le _ _
  have qn : q * n ≤ n * n := Nat.mul_le_mul_right _ hq
  have hQ : repQ31 ctx raw j (slotFamily ctx.σ s) = q := rp31_repQ_eq ctx hn raw j rfl
  unfold rp31Program

  obtain ⟨c148, c149, c150, c151, c152, c153, c154⟩ := caller
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  refine bindFree (rp31RowsSetup_spec big c148 (dB .rows) c152 c149 c150 c151) ?_ (by rfl)
  rintro k₁ m₁ ⟨d128, d129, d130, d131, d132, d133, f₁, rfl⟩
  obtain ⟨st₁, ready₁⟩ := rt_keep st ready f₁ fun i h ↦ by omega
  have cl₁ := Rp31Caller.frame ⟨c148, c149, c150, c151, c152, c153, c154⟩ f₁ big
    fun i h1 h2 ↦ by omega

  have tab₁ : ∀ q : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)),
      m₁ (BitVec.ofNat _ (regionBase n .table + q)) =
        some (.word (bitWord (wordWidth 96 n) (raw q))) := fun q ↦ by
    have := q.isLt
    have := bits.1
    rw [f₁.read (by omega) (by omega)]
    exact bits.2 q
  refine SafeAtG.bind (view74Rows_paper (Ready := fun _ ctx m ↦ BfsReady74 ctx.point m)
    hbfs.toBfsSeeds74 (C := 128) (P := Rb + 2) j s raw st₁ ready₁ (by omega) (by omega) bits.1
    tab₁ (by omega) (by omega) hk d128 d129 d130 d131 d132 d133)
    (by
      subst hctx
      exact view74Rows_paper_safe (P := Rb + 2) j s raw st₁ ready₁ bits.1 tab₁ (by omega)
        (by omega) hk d128 d129 d130 d131 d132 d133) ?_
  rintro k₂ m₂ ⟨words, -, -, h137, ready₂, st₂, f₂, c₂⟩
  rw [← hidx] at words h137 f₂ c₂
  have cl₂ := cl₁.frame f₂ big fun i h1 h2 ↦ by omega

  obtain ⟨dN₂, -, -, -, dB₂⟩ := st₂.dirs.dir
  refine bindFree (rp31DescSetup_spec big (by omega) (by omega) (dB₂ .rows) (dB₂ .views)
    h137) ?_ (by rfl)
  rintro k₃ m₃ ⟨e0, e1, e160, e163, e165, f₃, rfl⟩
  obtain ⟨st₃, ready₃⟩ := rt_keep st₂ ready₂ f₃ fun i h ↦ by omega
  have cl₃ := cl₂.frame f₃ big fun i h1 h2 ↦ by omega
  have words₃ : SampledMembershipWords m₃ (Rb + 2) (idx.map (ctx.rowMatrix j)) :=
    sampledMembershipWords_frame words fun i h1 h2 ↦ by
      simp only [List.length_map] at h2
      exact f₃.read (by omega) (by omega)

  obtain ⟨dN₃, -, -, -, dB₃⟩ := st₃.dirs.dir
  refine bindFree (view74LabelsPhase_spec (F := 1) (D := Rb) (V := Vb)
    (blocks := [idx.map (ctx.rowMatrix j)]) (base := fun _ ↦ Rb + 2) rfl dN₃ (dB₃ .labels)
    e160 e163 e165 le_rfl (by omega) (fun i h ↦ by omega)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simp only [List.getElem_cons_zero, List.length_map]
      omega)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simp only [List.getElem_cons_zero, List.length_map]
      omega)
    (by omega) (by omega)
    (fun i h ↦ by
      obtain rfl : i = 0 := by omega
      simpa using e0)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simpa using e1)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simpa using words₃)) ?_ (by rfl)
  rintro k₄ m₄ ⟨labs, -, -, f₄, c₄⟩
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_map] at labs c₄
  obtain ⟨st₄, ready₄⟩ := rt_keep st₃ ready₃ f₄ fun i h ↦ by omega
  have cl₄ := cl₃.frame f₄ big fun i h1 h2 ↦ by omega

  obtain ⟨dN₄, -, -, -, dB₄⟩ := st₄.dirs.dir
  refine bindFree (rp31FillSetup_spec big dN₄ (dB₄ .sort)) ?_ (by rfl)
  rintro k₅ m₅ ⟨e155, e156, e157, f₅, rfl⟩
  refine bindFree (fillProgram_spec (C := 155) (P := Mb) (n := n) (z := 0) (by omega)
    (by omega) e155 e156 e157) ?_ (by rfl)
  rintro k₆ m₆ ⟨zero, keep₆, same₆, c₆⟩
  have f₆ : FrameOn (fun i ↦ (155 ≤ i ∧ i < 158) ∨ (Mb ≤ i ∧ i < Mb + n)) m₅ m₆ := by
    intro i fi wi
    rcases Nat.lt_or_ge i 155 with h | h
    · exact same₆ i fi (by omega) h
    · exact keep₆ i fi (by omega) (by omega)
  have f₅₆ : FrameOn (fun i ↦ (155 ≤ i ∧ i < 158) ∨ (Mb ≤ i ∧ i < Mb + n)) m₄ m₆ :=
    (f₅.mono fun i h ↦ by omega).trans f₆
  obtain ⟨st₆, ready₆⟩ := rt_keep st₄ ready₄ f₅₆ fun i h ↦ by omega
  have cl₆ := cl₄.frame f₅₆ big fun i h1 h2 ↦ by omega

  obtain ⟨dN₆, -, -, -, dB₆⟩ := st₆.dirs.dir
  refine bindFree (rp31ScanSetup_spec big dN₆ (dB₆ .views) (dB₆ .sort) cl₆.2.2.2.2.2.1) ?_ (by rfl)
  rintro k₇ m₇ ⟨s155, s156, s157, s158, s159, s160, s161, f₇, rfl⟩
  have f₄₇ : FrameOn (fun i ↦ (155 ≤ i ∧ i < 162) ∨ (Mb ≤ i ∧ i < Mb + n)) m₄ m₇ :=
    (f₅₆.mono fun i h ↦ by omega).trans (f₇.mono fun i h ↦ by omega)
  have labLt : ∀ y, y < n → labN y < n := fun y hy ↦ by
    simp only [hlabN, rp31LabN, hy, ↓reduceDIte]
    exact refineMembershipRows_lt (fun _ ↦ hn) _ _
  have labCells : ∀ y, y < n → Holds m₇ (Vb + y) (labN y) := fun y hy ↦ by
    rw [Holds, f₄₇.read (by omega) (by omega)]
    have := labs y (by simp [hy])
    simp only [List.getElem_map, List.getElem_finRange] at this
    simp only [hlabN, rp31LabN, hy, ↓reduceDIte]
    exact this
  have mZero : ∀ l, l < n → Holds m₇ (Mb + l) 0 := fun l hl ↦ by
    rw [Holds, f₇.read (by omega) (by omega)]
    exact zero l hl
  refine bindFree (rp31Scan_spec (C := 155) (V := Vb) (Mb := Mb) (I := I) (Lb := I + n)
    (lab := labN) (by omega) (by omega) (by omega) le_rfl (by omega) labLt labCells mZero
    s155 s156 s157 s158 s159 s160 s161) ?_ (by rfl)
  rintro k₈ m₈ ⟨q8, lb8, list8, r8, f₈, c₈⟩
  rw [← hqdef] at q8 list8
  have f₇₈ : FrameOn (rp31ScanW 155 Mb I (I + n) n) m₆ m₈ :=
    (f₇.mono fun i h ↦ by unfold rp31ScanW; omega).trans f₈
  obtain ⟨st₈, ready₈⟩ := rt_keep st₆ ready₆ f₇₈ fun i h ↦ by unfold rp31ScanW at h; omega
  have cl₈ := cl₆.frame f₇₈ big fun i h1 h2 ↦ by unfold rp31ScanW; omega

  obtain ⟨dN₈, -, -, -, -⟩ := st₈.dirs.dir
  obtain ⟨-, x149, x150, x151, x152, x153, x154⟩ := cl₈
  refine bindFree (rp31TableSetup_spec big (by omega) (by omega) dN₈ x153 x154 x152 x149
    x150 x151 q8 lb8) ?_ (by rfl)
  rintro k₉ m₉ ⟨qI, t129, t130, t131, t132, t133, t134, t135, f₉, rfl⟩
  obtain ⟨st₉, ready₉⟩ := rt_keep st₈ ready₈ f₉ fun i h ↦ by omega

  have hL : (repList31 ctx raw j (slotFamily ctx.σ s)).map Fin.val = rp31Reps labN n :=
    rp31_repList_eq ctx hn raw j rfl
  have hlen : (repList31 ctx raw j (slotFamily ctx.σ s)).length = q := by
    rw [hqdef, ← hL, List.length_map]
  have hget : ∀ a (ha : a < q), (((repList31 ctx raw j (slotFamily ctx.σ s))[a]'(by rw [hlen]; exact ha) :
      Fin n) : ℕ) = (rp31Reps labN n).getD a 0 := by
    intro a ha
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [← hL, List.getElem_map]
  let ids : Fin q → Fin n := fun ℓ ↦ (repList31 ctx raw j (slotFamily ctx.σ s))[(ℓ : ℕ)]'(by
    rw [hlen]; exact ℓ.isLt)
  have idCells : ∀ ℓ : Fin q, Holds m₉ (I + n + ℓ) (ids ℓ) := by
    intro ℓ
    rw [Holds, f₉.read (by omega) (by omega)]
    rw [hget ℓ ℓ.isLt]
    exact list8 ℓ ℓ.isLt
  subst hctx
  exact repTable74_safe (C := 128) (P := B) (A := I + n) (q := q)
    (k := (main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j) ids st₉ ready₉ (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hk (by omega) (by omega)
    idCells t129 t130 t131 t132 t133 t134 t135

set_option maxHeartbeats 8000000 in

public theorem rp31Program_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)}
    (hn : 0 < n)
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (j : Fin (main36Ctx point L).rounds)
    (s : Fin (2 * (main36Ctx point L).σ + 1)) {f : RoundRowFamily}
    (hs : slotFamily (main36Ctx point L).σ s = f) {I B : ℕ}
    (st : Static74 m (main36Ctx point L) L) (ready : BfsReady74 (main36Ctx point L).point m)
    (bits : View74TableBits (main36Ctx point L) raw m)
    (iLo : regionBase n .views + seg n ≤ I) (iFit : I + 2 * n + 1 < 2 ^ wordWidth 96 n)
    (bLo : regionBase n .views + seg n ≤ B) (bFit : B + n * n < 2 ^ wordWidth 96 n)
    (disj : I + 2 * n + 1 ≤ B ∨ B + n * n ≤ I)
    (hk : (main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j < 2 ^ wordWidth 96 n)
    (caller : Rp31Caller m (regionBase n .table + familyBitOffset (main36Ctx point L).σ n j s)
      (bitWord _ (familyParams (main36Ctx point L).σ f).1)
      (familyParams (main36Ctx point L).σ f).2.1 (familyParams (main36Ctx point L).σ f).2.2
      ((main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j) I B) :
    SafeAtG (BaselineEntry36 point) (rp31Program bfs74) m :=
  rp31Program_safe_aux rfl hn raw j s hs st ready bits iLo iFit bLo bFit disj hk caller

set_option maxHeartbeats 8000000 in
private theorem rp31LoopBody_safe_aux {point : UDG.Spec.Input n}
    {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    (hctx : ctx = main36Ctx point L) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    {slots : List (Fin (2 * ctx.σ + 1))} {FT i : ℕ}
    (hfi : ∀ p (h : p < slots.length), famIdx31 ctx.σ (slotFamily ctx.σ slots[p]) < 73)
    (hnd : (slots.map fun s ↦ famIdx31 ctx.σ (slotFamily ctx.σ s)).Nodup)
    (ftLo : regionBase n .views + seg n ≤ FT) (ftFit : FT + 6 * slots.length < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * slots.length → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (inv : Rp31LoopInv ctx L raw j slots FT m (i + 1) m₁) :
    SafeAtG (BaselineEntry36 point) (rp31LoopBody bfs74) m₁ := by
  obtain ⟨hi, h167, h168, h152, st, ready, bits, tab, reps, fr⟩ := inv
  set F := slots.length with hF
  set p := F - (i + 1) with hp
  have pF : p < F := by omega
  have e1 : F - 1 - i = p := by omega
  have e2 : F - i = p + 1 := by omega
  have low := low_le_seg n
  have segFit := segments_fit n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hs30 : segBase n 30 = 30 * seg n := rfl
  have hs31 : segBase n 31 = 31 * seg n := rfl
  have hs32 : segBase n 32 = 32 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have big : 256 ≤ 2 ^ wordWidth 96 n := by omega
  set fi := famIdx31 ctx.σ (slotFamily ctx.σ slots[p]) with hfidef
  have hfp : fi < 73 := hfi p pF
  obtain ⟨i1, i2, i3, b1, b2, fit, vb⟩ := rp31_layout n hfp
  obtain ⟨top, -⟩ := rp31_bases n 73
  obtain ⟨hI, hB⟩ := rp31_bases n fi
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := tab p pF
  have ftp : FT + 6 * p + 5 < FT + 6 * F := by omega
  unfold rp31LoopBody
  sstep derefWordCell_spec (p := FT + 6 * p) (off := 0) h168 (by rw [Nat.add_zero]; exact t0)
  sstep derefWordCell_spec (p := FT + 6 * p) (off := 1) (by vr_read h168) (by vr_read t1)
  sstep derefWordCell_spec (p := FT + 6 * p) (off := 2) (by vr_read h168) (by vr_read t2)
  sstep derefWordCell_spec (p := FT + 6 * p) (off := 3) (by vr_read h168) (by vr_read t3)
  sstep derefWordCell_spec (p := FT + 6 * p) (off := 4) (by vr_read h168) (by vr_read t4)
  sstep derefWordCell_spec (p := FT + 6 * p) (off := 5) (by vr_read h168) (by vr_read t5)
  set m₇ := cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m₁ 148
    (.word (BitVec.ofNat _ (regionBase n .table + familyBitOffset ctx.σ n j slots[p]))))
    149 (.word (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).1)))
    150 (.word (BitVec.ofNat _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.1)))
    151 (.word (BitVec.ofNat _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.2)))
    153 (.word (BitVec.ofNat _ (repIdBase31 n fi))))
    154 (.word (BitVec.ofNat _ (repTabBase31 n fi))) with hm₇
  have f₇ : FrameOn (fun a ↦ (148 ≤ a ∧ a < 152) ∨ a = 153 ∨ a = 154) m₁ m₇ := by vr_frame
  obtain ⟨st₇, ready₇⟩ := rt_keep st ready f₇ fun a h ↦ by omega
  have bits₇ : View74TableBits ctx raw m₇ := ⟨bits.1, fun q ↦ by
    have := q.isLt
    have := bits.1
    rw [f₇.read (by omega) (by omega)]
    exact bits.2 q⟩
  have caller : Rp31Caller m₇ (regionBase n .table + familyBitOffset ctx.σ n j slots[p])
      (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ slots[p])).1)
      (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.1
      (familyParams ctx.σ (slotFamily ctx.σ slots[p])).2.2 (ctx.E - 4 * ctx.Δ + j)
      (repIdBase31 n fi) (repTabBase31 n fi) := by
    refine ⟨by rw [hm₇]; vr_read, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read,
      by rw [hm₇]; vr_read, ?_, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read⟩
    rw [Holds, f₇.read (by omega) (by omega)]
    exact h152
  refine SafeAtG.seq (P := fun _ ↦ True) ?_ (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl rfl
  subst hctx
  exact rp31Program_safe hn raw j slots[p] rfl st₇ ready₇ bits₇ (by omega) (by omega) (by omega)
    (by omega) (Or.inr (by omega)) hk caller

public theorem rp31LoopBody_safe {point : UDG.Spec.Input n}
    {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    (hn : 0 < n)
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (j : Fin (main36Ctx point L).rounds)
    {slots : List (Fin (2 * (main36Ctx point L).σ + 1))} {FT i : ℕ}
    (hfi : ∀ p (h : p < slots.length),
      famIdx31 (main36Ctx point L).σ (slotFamily (main36Ctx point L).σ slots[p]) < 73)
    (hnd : (slots.map fun s ↦
      famIdx31 (main36Ctx point L).σ (slotFamily (main36Ctx point L).σ s)).Nodup)
    (ftLo : regionBase n .views + seg n ≤ FT) (ftFit : FT + 6 * slots.length < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * slots.length → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : (main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j < 2 ^ wordWidth 96 n)
    (inv : Rp31LoopInv (main36Ctx point L) L raw j slots FT m (i + 1) m₁) :
    SafeAtG (BaselineEntry36 point) (rp31LoopBody bfs74) m₁ :=
  rp31LoopBody_safe_aux rfl hn raw j hfi hnd ftLo ftFit ftFree hk inv

private theorem rp31Loop_safe_aux {point : UDG.Spec.Input n}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (hctx : ctx = main36Ctx point L) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (slots : List (Fin (2 * ctx.σ + 1))) (FT : ℕ)
    (hfi : ∀ p (h : p < slots.length), famIdx31 ctx.σ (slotFamily ctx.σ slots[p]) < 73)
    (hnd : (slots.map fun s ↦ famIdx31 ctx.σ (slotFamily ctx.σ s)).Nodup)
    (ftLo : regionBase n .views + seg n ≤ FT) (ftFit : FT + 6 * slots.length < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * slots.length → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (tab : Rp31FamTable ctx j slots FT m) (c167 : Holds m 167 slots.length)
    (c168 : Holds m 168 FT) (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    SafeAtG (BaselineEntry36 point) (rp31Loop bfs74) m := by
  have big := segments_fit n
  have low := low_le_seg n
  have pred : ∀ i m₁ v, Rp31LoopInv ctx L raw j slots FT m i m₁ →
      m₁ (BitVec.ofNat _ 167) = some (.word v) → v ≠ 0 → ∃ i', i = i' + 1 := by
    intro i m₁ v inv hv nz
    refine ⟨i - 1, ?_⟩
    by_contra hc
    apply nz
    have e := Value.word.inj (Option.some.inj (hv.symm.trans inv.2.1))
    rw [e, show i = 0 by omega]
    rfl
  unfold rp31Loop
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i, Rp31LoopInv ctx L raw j slots FT m i m')
    (by omega) ?guard ?post ?safe ?start
  case guard =>
    rintro m' ⟨i, -, cnt, -⟩
    exact ⟨_, cnt⟩
  case post =>
    rintro m₁ v ⟨i, inv⟩ hv nz
    obtain ⟨i', rfl⟩ := pred i m₁ v inv hv nz
    exact (PostOn.of_memSpec (rp31LoopBody_spec bfs74_core hn raw j hfi hnd ftLo ftFit ftFree hk
      inv)).mono fun _ ⟨_, s, _⟩ ↦ ⟨i', s⟩
  case safe =>
    rintro m₁ v ⟨i, inv⟩ hv nz
    obtain ⟨i', rfl⟩ := pred i m₁ v inv hv nz
    exact rp31LoopBody_safe_aux hctx hn raw j hfi hnd ftLo ftFit ftFree hk inv
  case start =>
    exact ⟨slots.length, le_rfl, c167, by simpa using c168, c152, st, ready, bits, tab,
      fun p hp h ↦ by omega, FrameOn.refl _ _⟩

public theorem rp31Loop_safe {point : UDG.Spec.Input n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n)
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (j : Fin (main36Ctx point L).rounds)
    (slots : List (Fin (2 * (main36Ctx point L).σ + 1))) (FT : ℕ)
    (hfi : ∀ p (h : p < slots.length),
      famIdx31 (main36Ctx point L).σ (slotFamily (main36Ctx point L).σ slots[p]) < 73)
    (hnd : (slots.map fun s ↦
      famIdx31 (main36Ctx point L).σ (slotFamily (main36Ctx point L).σ s)).Nodup)
    (ftLo : regionBase n .views + seg n ≤ FT) (ftFit : FT + 6 * slots.length < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * slots.length → a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : (main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m (main36Ctx point L) L) (ready : BfsReady74 (main36Ctx point L).point m)
    (bits : View74TableBits (main36Ctx point L) raw m)
    (tab : Rp31FamTable (main36Ctx point L) j slots FT m) (c167 : Holds m 167 slots.length)
    (c168 : Holds m 168 FT)
    (c152 : Holds m 152 ((main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j)) :
    SafeAtG (BaselineEntry36 point) (rp31Loop bfs74) m :=
  rp31Loop_safe_aux rfl hn raw j slots FT hfi hnd ftLo ftFit ftFree hk st ready bits tab c167 c168
    c152

set_option maxHeartbeats 4000000 in
private theorem rp33Block37_safe_aux {point : UDG.Spec.Input n}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hctx : ctx = main36Ctx point L) (_hcg : 351 ≤ cg) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) {E : ℕ} (eLo : 155 ≤ E) (eFit : E + 5 < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (ent : Rp33Entry ctx j E m) (c168 : Holds m 168 E)
    (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    SafeAtG (BaselineEntry36 point) (rp33Block37 bfs74) m := by
  have low := low_le_seg n
  have segFit := segments_fit n
  have F := lay33_facts n
  have e37 := rep37_in_region n
  have big : 256 ≤ 2 ^ wordWidth 96 n := by omega
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := ent
  unfold rp33Block37
  sstep derefWordCell_spec (p := E) (off := 0) c168 (by rw [Nat.add_zero]; exact t0)
  sstep derefWordCell_spec (p := E) (off := 1) (by vr_read c168) (by vr_read t1)
  sstep derefWordCell_spec (p := E) (off := 2) (by vr_read c168) (by vr_read t2)
  sstep derefWordCell_spec (p := E) (off := 3) (by vr_read c168) (by vr_read t3)
  sstep derefWordCell_spec (p := E) (off := 4) (by vr_read c168) (by vr_read t4)
  sstep derefWordCell_spec (p := E) (off := 5) (by vr_read c168) (by vr_read t5)
  set m₇ := cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m 148
    (.word (BitVec.ofNat _ (regionBase n .table + familyBitOffset ctx.σ n j (rp33Slot ctx.σ)))))
    149 (.word (bitWord _ (familyParams ctx.σ (.cumulative ctx.σ)).1)))
    150 (.word (BitVec.ofNat _ (familyParams ctx.σ (.cumulative ctx.σ)).2.1)))
    151 (.word (BitVec.ofNat _ (familyParams ctx.σ (.cumulative ctx.σ)).2.2)))
    153 (.word (BitVec.ofNat _ (lay33RepId37 n))))
    154 (.word (BitVec.ofNat _ (lay33RepTab37 n))) with hm₇
  have f₇ : FrameOn (fun a ↦ (148 ≤ a ∧ a < 152) ∨ a = 153 ∨ a = 154) m m₇ := by vr_frame
  obtain ⟨st₇, ready₇⟩ := rt_keep st ready f₇ fun a h ↦ by omega
  have f₇' : FrameOn (fun a ↦ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) m m₇ :=
    f₇.mono fun a h ↦ Or.inr (by omega)
  have bits₇ := tableBits_of_rep37 bits f₇'
  have caller : Rp31Caller m₇ (regionBase n .table + familyBitOffset ctx.σ n j (rp33Slot ctx.σ))
      (bitWord _ (familyParams ctx.σ (.cumulative ctx.σ)).1)
      (familyParams ctx.σ (.cumulative ctx.σ)).2.1 (familyParams ctx.σ (.cumulative ctx.σ)).2.2
      (ctx.E - 4 * ctx.Δ + j) (lay33RepId37 n) (lay33RepTab37 n) := by
    refine ⟨by rw [hm₇]; vr_read, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read,
      by rw [hm₇]; vr_read, ?_, by rw [hm₇]; vr_read, by rw [hm₇]; vr_read⟩
    rw [Holds, f₇.read (by omega) (by omega)]
    exact c152
  subst hctx
  exact rp31Program_safe hn raw j (rp33Slot (main36Ctx point L).σ)
    (rp33Slot_family (main36Ctx point L).sigmaPos) st₇ ready₇ bits₇ (by omega) (by omega)
    (by omega) (by omega) (Or.inr (by omega)) hk caller

public theorem rp33Block37_safe {point : UDG.Spec.Input n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (_hcg : 351 ≤ cg) (hn : 0 < n)
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (j : Fin (main36Ctx point L).rounds) {E : ℕ} (eLo : 155 ≤ E)
    (eFit : E + 5 < 2 ^ wordWidth 96 n)
    (st : Static74 m (main36Ctx point L) L) (ready : BfsReady74 (main36Ctx point L).point m)
    (bits : View74TableBits (main36Ctx point L) raw m)
    (hk : (main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j < 2 ^ wordWidth 96 n)
    (ent : Rp33Entry (main36Ctx point L) j E m) (c168 : Holds m 168 E)
    (c152 : Holds m 152 ((main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j)) :
    SafeAtG (BaselineEntry36 point) (rp33Block37 bfs74) m :=
  rp33Block37_safe_aux rfl _hcg hn raw j eLo eFit st ready bits hk ent c168 c152

private theorem rp33Reps_safe_aux {point : UDG.Spec.Input n}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hctx : ctx = main36Ctx point L)
    (hcg : 367 ≤ cg) (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (FT : ℕ)
    (ftLo : regionBase n .views + seg n ≤ FT)
    (ftFit : FT + 6 * (2 * ctx.σ + 1) < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * (2 * ctx.σ + 1) →
      a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m) (bits : View74TableBits ctx raw m)
    (tab : Rp31FamTable ctx j (rp31Slots ctx.σ) FT m)
    (ent : Rp33Entry ctx j (FT + 6 * (2 * ctx.σ)) m) (c167 : Holds m 167 (2 * ctx.σ))
    (c168 : Holds m 168 FT) (c152 : Holds m 152 (ctx.E - 4 * ctx.Δ + j)) :
    SafeAtG (BaselineEntry36 point) (rp33Reps bfs74) m := by
  have sig := st.sigma_eq
  have segBig := segments_fit n
  have low := low_le_seg n
  have F := lay33_facts n
  have hV : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have hlen := rp31Slots_length ctx.σ
  unfold rp33Reps
  refine SafeAtG.bind (rp33Loop_spec bfs74_core hcg hn raw j FT ftLo (by omega)
    (fun a h1 h2 ↦ ftFree a h1 (by omega)) hk st ready bits tab c167 c168 c152)
    (rp31Loop_safe_aux hctx hn raw j (rp31Slots ctx.σ) FT (rp31Slots_famIdx_lt (by omega))
      (rp31Slots_nodup ctx.σ) ftLo (by rw [hlen]; omega)
      (fun a h1 h2 ↦ ftFree a h1 (by rw [hlen] at h2; omega)) hk st ready bits tab
      (by rw [hlen]; exact c167) c168 c152) ?_
  rintro k₁ m₁ ⟨rr₁, st₁, ready₁, bits₁, h168, h152, fr₁, cost₁⟩

  have nw : ∀ r, r ≤ 5 → ¬ rp31LoopW n (FT + 6 * (2 * ctx.σ) + r) := by
    intro r hr
    have := ftFree (FT + 6 * (2 * ctx.σ) + r) (by omega) (by omega)
    unfold rp31LoopW cstackBase
    omega
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := ent
  have ent₁ : Rp33Entry ctx j (FT + 6 * (2 * ctx.σ)) m₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Holds, ← Nat.add_zero (FT + 6 * (2 * ctx.σ)), fr₁.read (by omega) (nw 0 (by omega))]
      simpa using t0
    · rw [fr₁.read (by omega) (nw 1 (by omega))]; exact t1
    · rw [Holds, fr₁.read (by omega) (nw 2 (by omega))]; exact t2
    · rw [Holds, fr₁.read (by omega) (nw 3 (by omega))]; exact t3
    · rw [Holds, fr₁.read (by omega) (nw 4 (by omega))]; exact t4
    · rw [Holds, fr₁.read (by omega) (nw 5 (by omega))]; exact t5
  exact rp33Block37_safe_aux hctx (cg := cg) (by omega) hn raw j (by omega) (by omega) st₁ ready₁
    bits₁ hk ent₁ h168 h152

public theorem rp33Reps_safe {point : UDG.Spec.Input n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 367 ≤ cg) (hn : 0 < n)
    (raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool)
    (j : Fin (main36Ctx point L).rounds) (FT : ℕ)
    (ftLo : regionBase n .views + seg n ≤ FT)
    (ftFit : FT + 6 * (2 * (main36Ctx point L).σ + 1) < 2 ^ wordWidth 96 n)
    (ftFree : ∀ a, FT ≤ a → a < FT + 6 * (2 * (main36Ctx point L).σ + 1) →
      a < segBase n 30 ∨ repIdBase31 n 73 ≤ a)
    (hk : (main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j < 2 ^ wordWidth 96 n)
    (st : Static74 m (main36Ctx point L) L) (ready : BfsReady74 (main36Ctx point L).point m)
    (bits : View74TableBits (main36Ctx point L) raw m)
    (tab : Rp31FamTable (main36Ctx point L) j (rp31Slots (main36Ctx point L).σ) FT m)
    (ent : Rp33Entry (main36Ctx point L) j (FT + 6 * (2 * (main36Ctx point L).σ)) m)
    (c167 : Holds m 167 (2 * (main36Ctx point L).σ))
    (c168 : Holds m 168 FT)
    (c152 : Holds m 152 ((main36Ctx point L).E - 4 * (main36Ctx point L).Δ + j)) :
    SafeAtG (BaselineEntry36 point) (rp33Reps bfs74) m :=
  rp33Reps_safe_aux rfl hcg hn raw j FT ftLo ftFit ftFree hk st ready bits tab ent c167 c168 c152

set_option maxHeartbeats 8000000 in
private theorem vw33RepPhase_safe_aux {point : UDG.Spec.Input n}
    {ctx : Section74Context n} {L : StaticData74 n} (hctx : ctx = main36Ctx point L)
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} {cg : ℕ} (hcg : 367 ≤ cg)
    (hn : 0 < n) (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j ans m)
    (jc : Holds m 176 j) :
    SafeAtG (BaselineEntry36 point) (vw33RepPhase bfs74) m := by
  have hσ := rs.static.sigma_eq
  obtain ⟨hk, hjw⟩ := vw31_hk rs.static rs.bits hn j
  obtain ⟨ftLo', f31, f32, fw, ftLo⟩ := vw33FT_facts n
  have big := word_big n
  have sf : ∀ a, vw33RepW n a → _ := fun a h ↦ (vw33RepW_facts h).1
  unfold vw33RepPhase

  refine bindFree (vwRepSetup_spec rs.static rs.dir hjw jc) ?_ (by rfl)
  rintro k₁ m₁ ⟨tab₁, c167, c168, c152, f₁, cost₁⟩
  have f₁' : FrameOn (vw33RepW n) m m₁ := f₁.mono fun a h ↦ vw33RepW_of n a (by omega)
  obtain ⟨st₁, ready₁⟩ := rt_keep rs.static rs.ready f₁ fun a h ↦ vw33Low31_rt (by omega)
  have rs₁ := vw33_state_frame rs st₁ ready₁ f₁' fun a h ↦ by have := sf a h; omega
  have jc₁ : Holds m₁ 176 j := rd_hold f₁ jc (by omega) (by omega)

  refine bindFree (vw33Entry37_spec rs₁.static rs₁.dir hjw jc₁ ftLo' (by omega) c168) ?_
    (by rfl)
  rintro k₂ m₂ ⟨ent₂, c168₂, f₂, cost₂⟩
  have f₂' : FrameOn (vw33RepW n) m₁ m₂ := f₂.mono fun a h ↦ vw33RepW_of n a (Or.inr (Or.inr
    (Or.inl h)))
  obtain ⟨st₂, ready₂⟩ := rt_keep st₁ ready₁ f₂ fun a h ↦ vw33Low31_rt (by unfold vw33EntryW at h; omega)
  have rs₂ := vw33_state_frame rs₁ st₂ ready₂ f₂' fun a h ↦ by have := sf a h; omega
  have tab₂ : Rp31FamTable ctx j (rp31Slots ctx.σ) (repIdBase31 n 73) m₂ :=
    rp31FamTable_frame tab₁ f₂ (by rw [rp31Slots_length]; omega)
      (fun a h1 h2 h ↦ by rw [rp31Slots_length] at h2; unfold vw33EntryW at h; omega)
  have c167₂ : Holds m₂ 167 (2 * ctx.σ) := rd_hold f₂ c167 (by omega)
    (by unfold vw33EntryW; omega)
  have c152₂ : Holds m₂ 152 (ctx.E - 4 * ctx.Δ + j) := rd_hold f₂ c152 (by omega)
    (by unfold vw33EntryW; omega)
  exact rp33Reps_safe_aux hctx hcg hn raw j (repIdBase31 n 73) ftLo (by omega)
    (fun a h1 _ ↦ Or.inr h1) hk st₂ ready₂ rs₂.bits tab₂ ent₂ c167₂ c168₂ c152₂

public theorem vw33RepPhase_safe {point : UDG.Spec.Input n}
    {L : StaticData74 n}
    {raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool}
    {u : Draws33 (main36Ctx point L)}
    {j : Fin (main36Ctx point L).rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 367 ≤ cg)
    (hn : 0 < n)
    (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (main36Ctx point L) L raw u j ans
      m)
    (jc : Holds m 176 j) :
    SafeAtG (BaselineEntry36 point) (vw33RepPhase bfs74) m :=
  vw33RepPhase_safe_aux rfl hcg hn rs jc

public theorem vw33RepPhase_safe36 {point : UDG.Spec.Input n}
    {L : StaticData74 n}
    {raw : Fin ((main36Ctx point L).rounds * ((2 * (main36Ctx point L).σ + 1) * n)) → Bool}
    {u : Draws33 (main36Ctx point L)}
    {j : Fin (main36Ctx point L).rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} {cg : ℕ}
    (hcg : 367 ≤ cg)
    (hn : 0 < n)
    (rs : BeyondImp036Driver.RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m)
      (main36Ctx point L) L raw u j ans m)
    (jc : Holds m 176 j) :
    SafeAtG (BaselineEntry36 point) (vw33RepPhase bfs74) m :=
  vw33RepPhase_safe hcg hn (BeyondImp035Spec.RoundState35.toOld rs) jc

end BeyondImp036NPRepSafe

#print axioms BeyondImp036NPRepSafe.centerBody_safe
#print axioms BeyondImp036NPRepSafe.view74RowsProgram_safe
#print axioms BeyondImp036NPRepSafe.repTable74_safe
#print axioms BeyondImp036NPRepSafe.view74Rows_paper_safe
#print axioms BeyondImp036NPRepSafe.rp31Program_safe
#print axioms BeyondImp036NPRepSafe.rp31LoopBody_safe
#print axioms BeyondImp036NPRepSafe.rp31Loop_safe
#print axioms BeyondImp036NPRepSafe.rp33Block37_safe
#print axioms BeyondImp036NPRepSafe.rp33Reps_safe
#print axioms BeyondImp036NPRepSafe.vw33RepPhase_safe
#print axioms BeyondImp036NPRepSafe.vw33RepPhase_safe36
