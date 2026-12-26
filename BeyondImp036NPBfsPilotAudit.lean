module

public import Imp12RepTableRamAudit
public import BeyondImp033NPSafeAudit
public import BeyondImp036NPIsolationAudit

set_option autoImplicit false

namespace BeyondImp036NPBfsPilot

open BaselineAudit ImproveAudit UDG.Ram BeyondImp036Param

variable {n : ℕ}

public theorem npCtx36_check (point : UDG.Spec.Input n) (L : StaticData74 n) :
    main36Ctx point L = main36Ctx point L ∧ (main36Ctx point L).Δ = p36Delta n ∧
      p36Delta n = p36Delta n :=
  ⟨rfl, rfl, rfl⟩

theorem bindFree {w : ℕ} {U : Catalogue w} {a d : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (hs : MemSpec a m Q) (hd : ∀ k m', Q k m' → SafeAtG U d m') (hf : a.RealFree = true) :
    SafeAtG U (.seq a d) m :=
  SafeAtG.bind hs (SafeAtG.of_realFree_memSpec hf hs) hd

local macro "sstep " e:term : tactic =>
  `(tactic| (refine bindFree $e ?_ (by rfl); intro _ _ h; obtain ⟨h1, h2⟩ := h; subst h1 h2))

public theorem rtSource_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {C k : ℕ} (a : Fin n)
    (st : Static74 m (main36Ctx point L) L)
    (ready : BfsReady74 (main36Ctx point L).point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192) (hk : k < 2 ^ wordWidth 96 n)
    (aCell : Holds m C a) (kCell : Holds m (C + 2) k) :
    SafeAtG (BaselineEntry36 point) (rtSource bfs74 C) m := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dW := dB .bfsWork
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hN : dir74N = 193 := rfl
  have ha := a.isLt
  unfold rtSource
  sstep copyWordCell_spec (by vr_read dN)
  sstep addConstCell_spec (by vr_read dW)
  sstep bumpCell_spec (by vr_read) (by vr_read aCell)
  refine bindFree (rtMark1Loop_spec (Sd := regionBase n .bfsWork + 16) (a := a)
    (by omega) (by omega) ha (by vr_read) (by vr_read) (by vr_val)) ?_ (by rfl)
  rintro k₄ m₄ ⟨marks, f₄, -⟩
  have fA : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork + 16 ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m m₄ := by
    refine FrameOn.trans ?_ (f₄.mono fun i h ↦ by omega)
    vr_frame
  have k4 : Holds m₄ (C + 2) k := by
    unfold Holds
    rw [fA.read (i := C + 2) (by omega) (by omega)]
    exact kCell
  have w4 : Holds m₄ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    unfold Holds
    rw [fA.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    exact dW
  sstep storeWordDeref_spec (p := regionBase n .bfsWork) k4 w4

  have fB : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k))) :=
    (fA.mono fun i h ↦ by omega).update (by omega) (by omega)
  obtain ⟨st₅, ready₅⟩ := rt_keep st ready fB fun i h ↦ by unfold bfsDist74 at mb ⊢; omega
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
      (bfsDepth74 n) k := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
        (bfsSeed74 n + v) (if (v : ℕ) = a then 1 else 0) := by
    intro v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact marks v
  refine SafeAtG.unit fun σ hσ ↦ .bfs ?_
  rw [hσ]
  exact ⟨_, _, bfsEntryAt36_of_hyps (main36Ctx point L) (main36Ctx_policy_check _ _).2
    (main36Ctx_policy_check _ _).1
    hk (fun v ↦ by split <;> omega) st₅.dirs.dir st₅.input ready₅ depth seedCells⟩

public theorem rtBitPart_gCheck (C : ℕ) :
    (rtBitPart C).gCheck (fun _ ↦ false, fun _ ↦ false) = true := rfl

public theorem rtTypedPart_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {C P lo hi : ℕ} {dd : Fin n → ℕ}
    (st : Static74 m (main36Ctx point L) L)
    (ready : BfsReady74 (main36Ctx point L).point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (_outLo : regionBase n .bfsWork + seg n ≤ P) (_outFit : P + n < 2 ^ wordWidth 96 n)
    (loFit : lo < 2 ^ wordWidth 96 n) (hiFit : hi < 2 ^ wordWidth 96 n)
    (dLe : ∀ v, dd v ≤ n) (dCells : ∀ v : Fin n, Holds m (bfsDist74 n + v) (dd v))
    (_wpCell : Holds m (C + 1) P) (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi) :
    SafeAtG (BaselineEntry36 point) (rtTypedPart bfs74 C) m := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have cap := static74Cells_le_seg n
  have q := quadratic_le_seg n
  have nseg : n + 17 < seg n := by nlinarith
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dW := dB .bfsWork
  have dS := dB .staticData
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hN : dir74N = 193 := rfl
  have kind0 : ∀ v : Fin n,
      Holds m (regionBase n .staticData + 16 + v) ((main36Ctx point L).kind v) := fun v ↦ by
    have := st.kind v
    rwa [stVec_zero] at this
  have kindLt : ∀ v : Fin n, (main36Ctx point L).kind v < 36 := fun v ↦ by
    have := (st.read_kind v).2
    rwa [← st.kind_eq] at this
  unfold rtTypedPart
  sstep copyWordCell_spec (by vr_read dN)
  sstep addConstCell_spec (by vr_read dW)
  sstep bumpCell_spec (by vr_read) (by vr_read dN)
  sstep addConstCell_spec (by vr_read dS)
  sstep addConstCell_spec (by vr_read dW)
  refine bindFree (rtMark2Loop_spec (K0 := regionBase n .staticData + 16)
    (Sd := regionBase n .bfsWork + 16) (Dd := regionBase n .bfsWork + 17 + 1 * n)
    (d := dd) (kind := (main36Ctx point L).kind)
    (by omega) (by omega) (by omega) (by omega) (by omega) loFit hiFit
    (fun v ↦ by have := dLe v; omega) (fun v ↦ by have := kindLt v; omega)
    (by vr_read dN)
    (fun v ↦ by
      have h := dCells v
      unfold bfsDist74 at h
      simp (disch := omega) only [Holds, cellUpdate_other]
      rw [show regionBase n .bfsWork + 17 + 1 * n + v = regionBase n .bfsWork + 16 + (n + 1) + v
        by omega]
      exact h)
    (fun v ↦ by vr_read kind0 v)
    (by vr_read loCell) (by vr_read hiCell) (by vr_read) (by vr_read) (by vr_read)
    (by vr_read)) ?_ (by rfl)
  rintro k₆ m₆ ⟨marks, f₆, -⟩
  have fA : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork + 16 ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m m₆ := by
    refine FrameOn.trans ?_ (f₆.mono fun i h ↦ by omega)
    vr_frame
  have w6 : Holds m₆ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    unfold Holds
    rw [fA.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    exact dW
  sstep storeConstCell_spec (k := 1) (dst := C + 17)
  sstep storeWordDeref_spec (p := regionBase n .bfsWork) (by vr_read) (by vr_read w6)

  let b : Fin n → Bool := fun v ↦ rtMark2Bit n lo hi (dd v) ((main36Ctx point L).kind v)
  have fB : FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate (cellUpdate m₆ (C + 17) (.word (BitVec.ofNat _ 1)))
        (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ 1))) :=
    ((fA.mono fun i h ↦ by omega).update (by omega) (by omega)).update (by omega) (by omega)
  obtain ⟨st₇, ready₇⟩ := rt_keep st ready fB fun i h ↦ by unfold bfsDist74 at mb ⊢; omega
  have depth : Holds (cellUpdate (cellUpdate m₆ (C + 17) (.word (BitVec.ofNat _ 1)))
      (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ 1))) (bfsDepth74 n) 1 := by
    unfold Holds bfsDepth74
    simp only [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate (cellUpdate m₆ (C + 17) (.word (BitVec.ofNat _ 1)))
        (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ 1)))
        (bfsSeed74 n + v) (if b v then 1 else 0) := by
    intro v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact marks v
  refine SafeAtG.seq (P := fun _ ↦ True) (SafeAtG.unit fun σ hσ ↦ .bfs ?_)
    (fun _ _ _ _ _ _ _ _ ↦ trivial) fun _ _ ↦ SafeAtG.of_realFree_check rfl (rtBitPart_gCheck C)
  rw [hσ]
  exact ⟨_, _, bfsEntryAt36_of_hyps (main36Ctx point L) (main36Ctx_policy_check _ _).2
    (main36Ctx_policy_check _ _).1
    (by omega) (fun v ↦ by split <;> omega) st₇.dirs.dir st₇.input ready₇ depth seedCells⟩

public theorem rtColumn_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {C P k lo hi : ℕ} {nbr : Bool} (a : Fin n)
    (st : Static74 m (main36Ctx point L) L)
    (ready : BfsReady74 (main36Ctx point L).point m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (outLo : regionBase n .bfsWork + seg n ≤ P) (outFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (aCell : Holds m C a) (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi) :
    SafeAtG (BaselineEntry36 point) (rtColumn bfs74 C) m := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  unfold rtColumn
  refine SafeAtG.bind (rtSource_spec bfs74_core a st ready lowC highC hk aCell kCell)
    (rtSource_safe a st ready lowC highC hk aCell kCell) ?_
  rintro c₁ m₁ ⟨dist, ready₁, st₁, f₁, -⟩
  have rd : ∀ j, C + 1 ≤ j → j ≤ C + 5 → m₁ (BitVec.ofNat _ j) = m (BitVec.ofNat _ j) :=
    fun j h1 h2 ↦ f₁.read (by omega) (by omega)
  refine SafeAtG.iteCell (by omega) (by rw [rd (C + 3) (by omega) (by omega)]; exact nbrCell)
    (fun _ ↦ SafeAtG.of_realFree_check rfl (rtBitPart_gCheck C)) fun _ ↦ ?_
  have wp1 : Holds m₁ (C + 1) P := by
    unfold Holds; rw [rd (C + 1) (by omega) (by omega)]; exact wpCell
  have lo1 : Holds m₁ (C + 4) lo := by
    unfold Holds; rw [rd (C + 4) (by omega) (by omega)]; exact loCell
  have hi1 : Holds m₁ (C + 5) hi := by
    unfold Holds; rw [rd (C + 5) (by omega) (by omega)]; exact hiCell
  exact rtTypedPart_safe st₁ ready₁ lowC highC outLo outFit loFit hiFit
    (fun v ↦ seedDist_le _ _ _ v) dist wp1 lo1 hi1

public theorem rtRowBody_safe {point : UDG.Spec.Input n} {L : StaticData74 n}
    {m m₁ : Mem (wordWidth 96 n)} {C P A q k lo hi i : ℕ} {nbr : Bool} (ids : Fin q → Fin n)
    {bit : Fin q → Fin n → Bool}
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
    (inv : RepTableState (main36Ctx point L) L C P A q bit m (i + 1) m₁) :
    SafeAtG (BaselineEntry36 point) (rtRowBody bfs74 C) m₁ := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨hle, -, h7, h1, -, ready₁, st₁, f⟩ := inv
  have hj : q - (i + 1) < q := by omega
  let ℓ₀ : Fin q := ⟨q - (i + 1), hj⟩
  have hjn : (q - (i + 1)) * n + n ≤ q * n := by
    have := Nat.mul_le_mul_right n (show q - (i + 1) + 1 ≤ q by omega)
    rwa [Nat.succ_mul] at this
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
  sstep derefWordCell_spec (p := A + (q - (i + 1))) h7 (by vr_read rid)
  have fC : FrameOn (fun x ↦ x = C) m₁
      (cellUpdate m₁ C (.word (BitVec.ofNat _ (ids ℓ₀)))) :=
    (FrameOn.refl _ _).update (by omega) rfl
  obtain ⟨st₂, ready₂⟩ := rt_keep st₁ ready₁ fC fun x h ↦ by omega
  have aC : Holds (cellUpdate m₁ C (.word (BitVec.ofNat _ (ids ℓ₀)))) C (ids ℓ₀) := by vr_read
  refine SafeAtG.bind (rtColumn_spec bfs74_core (ids ℓ₀) (P := P + (q - (i + 1)) * n) st₂
    ready₂ lowC highC (by omega) (by omega) hk loFit hiFit aC (by vr_read h1) (by vr_read k1)
    (by vr_read nbr1) (by vr_read lo1) (by vr_read hi1))
    (rtColumn_safe (ids ℓ₀) (P := P + (q - (i + 1)) * n) st₂ ready₂ lowC highC (by omega)
      (by omega) hk loFit hiFit aC (by vr_read h1) (by vr_read k1) (by vr_read nbr1)
      (by vr_read lo1) (by vr_read hi1)) fun _ _ _ ↦ SafeAtG.of_realFree_check rfl rfl

end BeyondImp036NPBfsPilot

#print axioms BeyondImp036NPBfsPilot.npCtx36_check
#print axioms BeyondImp036NPBfsPilot.rtSource_safe
#print axioms BeyondImp036NPBfsPilot.rtBitPart_gCheck
#print axioms BeyondImp036NPBfsPilot.rtTypedPart_safe
#print axioms BeyondImp036NPBfsPilot.rtColumn_safe
#print axioms BeyondImp036NPBfsPilot.rtRowBody_safe
