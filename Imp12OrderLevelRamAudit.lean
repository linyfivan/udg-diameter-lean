module

public import MemSpecLayoutAudit
public import CellOpsRamAudit
public import Cache74ParamsAudit
public import Order74SortAudit
public import Imp12OrderMathAudit
public import View74RowsAudit
public import View74LabelsAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

@[expose] public def olvGatherBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 4))
  (.seq (bumpCell (C + 5) (C + 3) (C + 4) 1)
  (.seq (derefWordCell (C + 5) 0 (C + 6))
  (.seq (storeWordDeref (C + 6) (C + 2) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 2) (C + 2) 1) (subConstCell C C 1))))))

@[expose] public def olvGatherProgram (C : ℕ) : Stmt := whileCell C (olvGatherBody C)

@[expose] public def OlvGatherInv {w : ℕ} (C A H L K : ℕ) (ids lab : ℕ → ℕ) (m : Mem w) (i : ℕ)
    (m' : Mem w) : Prop :=
  i ≤ K ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (A + (K - i)))) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (H + (K - i)))) ∧
  m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w L)) ∧
  (∀ j, j < K - i → m' (BitVec.ofNat w (H + j)) = some (.word (BitVec.ofNat w (lab (ids j))))) ∧
  Keeps (C + 7) H (H + K) m m' ∧ Same 0 C m m'

public theorem olvGather_spec {w C A H L K n : ℕ} {ids lab : ℕ → ℕ} {m : Mem w}
    (ctrlA : C + 7 ≤ A) (ctrlL : C + 7 ≤ L) (idsBelow : A + K ≤ H) (labBelow : L + n ≤ H)
    (fits : H + K < 2 ^ w) (idsLt : ∀ j, j < K → ids j < n)
    (cntCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w K)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w A)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w H)))
    (labCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w L)))
    (idsCells : ∀ j, j < K → m (BitVec.ofNat w (A + j)) = some (.word (BitVec.ofNat w (ids j))))
    (labCells : ∀ x, x < n → m (BitVec.ofNat w (L + x)) = some (.word (BitVec.ofNat w (lab x)))) :
    MemSpec (olvGatherProgram C) m fun k m' ↦
      (∀ j, j < K → m' (BitVec.ofNat w (H + j)) = some (.word (BitVec.ofNat w (lab (ids j))))) ∧
      Keeps (C + 7) H (H + K) m m' ∧ Same 0 C m m' ∧ k ≤ 51 * K + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 47)
    (OlvGatherInv C A H L K ids lab m) (by omega) ?_ ?_ (N := K) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, hl, done, f, same⟩
    have tK : K - (i + 1) < K := by omega
    have idt := idsLt _ tK
    have rd : m₁ (BitVec.ofNat w (A + (K - (i + 1)) + 0)) =
        some (.word (BitVec.ofNat w (ids (K - (i + 1))))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
      exact idsCells _ tK
    have rl : m₁ (BitVec.ofNat w (L + ids (K - (i + 1)))) =
        some (.word (BitVec.ofNat w (lab (ids (K - (i + 1)))))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]
      exact labCells _ idt
    unfold olvGatherBody
    mstep derefWordCell_spec hs rd
    mstep bumpCell_spec (mult := 1) (a := L) (b := ids (K - (i + 1))) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := L + 1 * ids (K - (i + 1))) (by cell_read)
      (by cell_read [rl])
    mstep storeWordDeref_spec (p := H + (K - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, by cell_read, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show A + (K - (i + 1)) + 1 = A + (K - i) by omega]
    · cell_read [show H + (K - (i + 1)) + 1 = H + (K - i) by omega]
    · intro j hj
      by_cases hjt : j = K - (i + 1)
      · subst hjt
        cell_read
      · have := done j (by omega)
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
  · exact ⟨le_rfl, cntCell, by simpa using srcCell, by simpa using dstCell, labCell,
      fun j hj ↦ by omega, Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun j hj ↦ done j (by omega), f, same, by omega⟩

@[expose] public def olvNew (kb : ℕ → ℕ) (r : ℕ) : Bool := decide (r = 0 ∨ kb (r - 1) + 1 ≤ kb r)

@[expose] public def olvCnt (kb : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => olvCnt kb t + if olvNew kb t then 1 else 0

@[expose] public def olvSt (kb : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if olvNew kb t then t else olvSt kb t

@[expose] public def olvPrev (kb : ℕ → ℕ) (t : ℕ) : ℕ := if t = 0 then 0 else kb (t - 1) + 1

public theorem olvCnt_le (kb : ℕ → ℕ) : ∀ t, olvCnt kb t ≤ t
  | 0 => le_rfl
  | t + 1 => by have := olvCnt_le kb t; simp only [olvCnt]; split <;> omega

public theorem olvCnt_mono (kb : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : olvCnt kb a ≤ olvCnt kb b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have := ih (by omega); simp only [olvCnt]; omega

public theorem olvCnt_succ_pos (kb : ℕ → ℕ) (t : ℕ) : 0 < olvCnt kb (t + 1) := by
  have h1 : olvCnt kb 1 = 1 := by simp [olvCnt, olvNew]
  have := olvCnt_mono kb (show 1 ≤ t + 1 by omega)
  omega

public theorem olvCnt_lt_of_new (kb : ℕ → ℕ) {u t : ℕ} (hu : u + 1 ≤ t)
    (hn : olvNew kb (u + 1) = true) : olvCnt kb (u + 1) < olvCnt kb (t + 1) := by
  have h1 : olvCnt kb (u + 2) = olvCnt kb (u + 1) + 1 := by simp [olvCnt, hn]
  have := olvCnt_mono kb (show u + 2 ≤ t + 1 by omega)
  omega

public theorem olvSt_le (kb : ℕ → ℕ) : ∀ t, olvSt kb t ≤ t
  | 0 => le_rfl
  | t + 1 => by have := olvSt_le kb t; simp only [olvSt]; split <;> omega

public theorem olvPrev_le_iff (kb : ℕ → ℕ) (t : ℕ) :
    olvPrev kb t ≤ kb t ↔ olvNew kb t = true := by
  unfold olvPrev olvNew
  rcases Nat.eq_zero_or_pos t with rfl | h
  · simp
  · simp [show t ≠ 0 by omega]

@[expose] public def olvScanBody (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 13) (C + 3) (C + 1) 1)
  (.seq (derefWordCell (C + 13) 0 (C + 10))
  (.seq (wordOpCells .le (C + 11) (C + 9) (C + 10))
  (.seq (bumpCell (C + 7) (C + 7) (C + 11) 1)
  (.seq (subCells (C + 12) (C + 1) (C + 8))
  (.seq (mulCells (C + 12) (C + 12) (C + 11))
  (.seq (bumpCell (C + 8) (C + 8) (C + 12) 1)
  (.seq (mulCells (C + 15) (C + 11) (C + 7))
  (.seq (bumpCell (C + 13) (C + 2) (C + 1) 1)
  (.seq (derefWordCell (C + 13) 0 (C + 14))
  (.seq (bumpCell (C + 13) (C + 4) (C + 14) 1)
  (.seq (storeWordDeref (C + 15) (C + 13) 0)
  (.seq (bumpCell (C + 13) (C + 5) (C + 7) 1)
  (.seq (storeWordDeref (C + 8) (C + 13) 0)
  (.seq (addConstCell (C + 12) (C + 1) 1)
  (.seq (subCells (C + 12) (C + 12) (C + 8))
  (.seq (bumpCell (C + 13) (C + 6) (C + 7) 1)
  (.seq (storeWordDeref (C + 12) (C + 13) 0)
  (.seq (addConstCell (C + 9) (C + 10) 1)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1))))))))))))))))))))

@[expose] public def olvScanProgram (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 1))
  (.seq (storeConstCell 0 (C + 7))
  (.seq (storeConstCell 0 (C + 8))
  (.seq (storeConstCell 0 (C + 9)) (whileCell C (olvScanBody C)))))

@[expose] public def OlvScanInv {w : ℕ} (C O KB F CS CL K : ℕ) (ord kb : ℕ → ℕ) (m : Mem w)
    (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ K ∧
  Holds m' C i ∧ Holds m' (C + 1) (K - i) ∧ Holds m' (C + 2) O ∧ Holds m' (C + 3) KB ∧
  Holds m' (C + 4) F ∧ Holds m' (C + 5) CS ∧ Holds m' (C + 6) CL ∧
  Holds m' (C + 7) (olvCnt kb (K - i)) ∧ Holds m' (C + 8) (olvSt kb (K - i)) ∧
  Holds m' (C + 9) (olvPrev kb (K - i)) ∧
  (∀ u, u < K - i → Holds m' (F + ord u) (if olvNew kb u then olvCnt kb (u + 1) else 0)) ∧
  (∀ u, u < K - i → (u + 1 = K - i ∨ olvNew kb (u + 1) = true) →
    Holds m' (CS + olvCnt kb (u + 1)) (olvSt kb (u + 1)) ∧
    Holds m' (CL + olvCnt kb (u + 1)) (u + 1 - olvSt kb (u + 1))) ∧
  Keeps (C + 16) F (CL + K + 1) m m' ∧ Same 0 C m m'

set_option maxHeartbeats 4000000 in

public theorem olvScanBody_spec {w C O KB F CS CL K i : ℕ} {ord kb : ℕ → ℕ} {m m₁ : Mem w}
    (ctrlO : C + 16 ≤ O) (ctrlKB : C + 16 ≤ KB) (ordBelow : O + K ≤ F) (kbBelow : KB + K ≤ F)
    (flagBelow : F + K ≤ CS) (csBelow : CS + K + 1 ≤ CL) (fits : CL + K + 1 < 2 ^ w)
    (ordLt : ∀ t, t < K → ord t < K)
    (ordInj : ∀ s t, s < K → t < K → ord s = ord t → s = t)
    (keysFit : ∀ t, t < K → kb t + 1 < 2 ^ w)
    (ordCells : ∀ t, t < K → Holds m (O + t) (ord t))
    (kbCells : ∀ t, t < K → Holds m (KB + t) (kb t))
    (inv : OlvScanInv C O KB F CS CL K ord kb m (i + 1) m₁) :
    MemSpec (olvScanBody C) m₁ fun k m' ↦ OlvScanInv C O KB F CS CL K ord kb m i m' ∧ k ≤ 150 := by
    obtain ⟨hi, hc, ht, hO, hKB, hF, hCS, hCL, hcnt, hst, hpp, flags, cls, f, same⟩ := inv
    have htK : K - (i + 1) < K := by omega
    have e1 : K - i = K - (i + 1) + 1 := by omega
    unfold OlvScanInv
    rw [e1]
    generalize K - (i + 1) = t at *
    have ordt := ordLt t htK
    have kbFit := keysFit t htK
    have prevFit : olvPrev kb t < 2 ^ w := by
      unfold olvPrev
      split
      · omega
      · exact keysFit _ (by omega)
    have stLe := olvSt_le kb t
    have stLe' := olvSt_le kb (t + 1)
    have cntLe := olvCnt_le kb (t + 1)
    have cntPos := olvCnt_succ_pos kb t
    have rkb : m₁ (BitVec.ofNat w (KB + t)) = some (.word (BitVec.ofNat w (kb t))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]
      exact kbCells t htK
    have rord : m₁ (BitVec.ofNat w (O + t)) = some (.word (BitVec.ofNat w (ord t))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]
      exact ordCells t htK
    have hnb : (if olvPrev kb t ≤ kb t then 1 else 0) = (if olvNew kb t then 1 else 0) := by
      simp only [olvPrev_le_iff]
    have hcnt' : olvCnt kb t + (if olvNew kb t then 1 else 0) = olvCnt kb (t + 1) := by
      simp [olvCnt]
    have hst' : olvSt kb t + (t - olvSt kb t) * (if olvNew kb t then 1 else 0) =
        olvSt kb (t + 1) := by
      simp only [olvSt]
      split <;> simp; omega
    have hval : (if olvNew kb t then 1 else 0) * olvCnt kb (t + 1) =
        if olvNew kb t then olvCnt kb (t + 1) else 0 := by
      split <;> simp
    have hpp' : kb t + 1 = olvPrev kb (t + 1) := by simp [olvPrev]
    unfold olvScanBody
    mstep bumpCell_spec (mult := 1) (a := KB) (b := t) hKB ht
    mstep derefWordCell_spec (p := KB + 1 * t) (by cell_read) (by cell_read [rkb])
    mstep wordOpCells_spec (r := BitVec.ofNat w (if olvNew kb t then 1 else 0)) (by cell_read)
      (by cell_read) (by rw [eval_le_ofNat prevFit (by omega), hnb])
    mstep bumpCell_spec (mult := 1) (a := olvCnt kb t) (b := if olvNew kb t then 1 else 0)
      (by cell_read) (by cell_read)
    mstep subCells_spec (a := t) (b := olvSt kb t) (by cell_read) (by cell_read)
    mstep mulCells_spec (a := t - olvSt kb t) (b := if olvNew kb t then 1 else 0)
      (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (a := olvSt kb t)
      (b := (t - olvSt kb t) * (if olvNew kb t then 1 else 0)) (by cell_read) (by cell_read)
    mstep mulCells_spec (a := if olvNew kb t then 1 else 0) (b := olvCnt kb (t + 1))
      (by cell_read) (by cell_read [hcnt'])
    mstep bumpCell_spec (mult := 1) (a := O) (b := t) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := O + 1 * t) (by cell_read) (by cell_read [rord])
    mstep bumpCell_spec (mult := 1) (a := F) (b := ord t) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := F + 1 * ord t) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (a := CS) (b := olvCnt kb (t + 1)) (by cell_read)
      (by cell_read [hcnt'])
    mstep storeWordDeref_spec (p := CS + 1 * olvCnt kb (t + 1)) (by cell_read) (by cell_read)
    mstep addConstCell_spec (a := t) (k := 1) (by cell_read)
    mstep subCells_spec (a := t + 1) (b := olvSt kb (t + 1)) (by cell_read) (by cell_read [hst'])
    mstep bumpCell_spec (mult := 1) (a := CL) (b := olvCnt kb (t + 1)) (by cell_read)
      (by cell_read [hcnt'])
    mstep storeWordDeref_spec (p := CL + 1 * olvCnt kb (t + 1)) (by cell_read) (by cell_read)
    mstep addConstCell_spec (a := kb t) (k := 1) (by cell_read)
    mstep addConstCell_spec (a := t) (k := 1) (by cell_read)
    mlast subConstCell_spec (a := i + 1) (k := 1) (by cell_read)
    refine ⟨⟨by omega, by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds, hcnt'], by cell_read [Holds, hst'],
      by cell_read [Holds, hpp'], ?_, ?_, ?_, ?_⟩, by omega⟩
    · intro u hu
      by_cases hut : u = t
      · subst hut
        cell_read [Holds, hval]
      · have hne : ord u ≠ ord t := fun e ↦ hut (ordInj u t (by omega) htK e)
        have := ordLt u (by omega)
        have := flags u (by omega)
        cell_read [Holds]
    · intro u hu hcond
      by_cases hut : u = t
      · subst hut
        exact ⟨by cell_read [Holds, hst'], by cell_read [Holds]⟩
      · have hnew : olvNew kb (u + 1) = true := by
          rcases hcond with h | h
          · omega
          · exact h
        have hlt := olvCnt_lt_of_new kb (show u + 1 ≤ t by omega) hnew
        have hle := olvCnt_le kb (u + 1)
        obtain ⟨c1, c2⟩ := cls u (by omega) (Or.inr hnew)
        exact ⟨by cell_read [Holds], by cell_read [Holds]⟩
    · repeat (refine Keeps.update ?_ (by omega) (by omega))
      exact f
    · repeat (refine Same.update ?_ (by omega) (by omega))
      exact same

public theorem olvScan_spec {w C O KB F CS CL K : ℕ} {ord kb : ℕ → ℕ} {m : Mem w}
    (ctrlO : C + 16 ≤ O) (ctrlKB : C + 16 ≤ KB) (ordBelow : O + K ≤ F) (kbBelow : KB + K ≤ F)
    (flagBelow : F + K ≤ CS) (csBelow : CS + K + 1 ≤ CL) (fits : CL + K + 1 < 2 ^ w)
    (ordLt : ∀ t, t < K → ord t < K)
    (ordInj : ∀ s t, s < K → t < K → ord s = ord t → s = t)
    (keysFit : ∀ t, t < K → kb t + 1 < 2 ^ w)
    (cntCell : Holds m C K) (oCell : Holds m (C + 2) O) (kbCell : Holds m (C + 3) KB)
    (fCell : Holds m (C + 4) F) (csCell : Holds m (C + 5) CS) (clCell : Holds m (C + 6) CL)
    (ordCells : ∀ t, t < K → Holds m (O + t) (ord t))
    (kbCells : ∀ t, t < K → Holds m (KB + t) (kb t)) :
    MemSpec (olvScanProgram C) m fun k m' ↦
      (∀ u, u < K → Holds m' (F + ord u) (if olvNew kb u then olvCnt kb (u + 1) else 0)) ∧
      (∀ u, u < K → (u + 1 = K ∨ olvNew kb (u + 1) = true) →
        Holds m' (CS + olvCnt kb (u + 1)) (olvSt kb (u + 1)) ∧
        Holds m' (CL + olvCnt kb (u + 1)) (u + 1 - olvSt kb (u + 1))) ∧
      Holds m' (C + 7) (olvCnt kb K) ∧
      Keeps (C + 16) F (CL + K + 1) m m' ∧ Same 0 C m m' ∧ k ≤ 154 * K + 15 := by
  unfold olvScanProgram
  mstep storeConstCell_spec (k := 0) (dst := C + 1)
  mstep storeConstCell_spec (k := 0) (dst := C + 7)
  mstep storeConstCell_spec (k := 0) (dst := C + 8)
  mstep storeConstCell_spec (k := 0) (dst := C + 9)
  refine MemSpec.mono (MemSpec.countdown_const (c := 150)
    (OlvScanInv C O KB F CS CL K ord kb m) (by omega) ?_ ?_ (N := K) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact olvScanBody_spec ctrlO ctrlKB ordBelow kbBelow flagBelow csBelow fits ordLt ordInj
      keysFit ordCells kbCells inv
  · unfold OlvScanInv
    rw [Nat.sub_self]
    refine ⟨le_rfl, by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds, olvPrev],
      fun u hu ↦ by omega, fun u hu ↦ by omega, ?_, ?_⟩
    · repeat (refine Keeps.update ?_ (by omega) (by omega))
      exact Keeps.refl _ _ _ m
    · repeat (refine Same.update ?_ (by omega) (by omega))
      exact Same.refl _ _ _
  · rintro k m' ⟨⟨-, -, -, -, -, -, -, -, hcnt, -, -, flags, cls, f, same⟩, hk⟩
    rw [Nat.sub_zero] at hcnt flags cls
    exact ⟨flags, cls, hcnt, f, same, by omega⟩

@[expose] public def olvKept (fl : ℕ → ℕ) (t : ℕ) : List ℕ :=
  (List.range t).filter fun p ↦ decide (fl p ≠ 0)

public theorem olvKept_succ (fl : ℕ → ℕ) (t : ℕ) :
    olvKept fl (t + 1) = olvKept fl t ++ (if fl t ≠ 0 then [t] else []) := by
  unfold olvKept
  rw [List.range_succ, List.filter_append]
  by_cases h : fl t = 0 <;> simp [h]

public theorem olvKept_length_le (fl : ℕ → ℕ) (t : ℕ) : (olvKept fl t).length ≤ t :=
  (List.length_filter_le _ _).trans (by simp)

public theorem olvKept_getD_append {l l' : List ℕ} {q : ℕ} (h : q < l.length) :
    (l ++ l').getD q 0 = l.getD q 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

public theorem olvKept_getD_last (l : List ℕ) (t : ℕ) : (l ++ [t]).getD l.length 0 = t := by
  simp [List.getD_eq_getElem?_getD]

@[expose] public def olvCompactKeep (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 11) (C + 3) (C + 1) 1)
  (.seq (derefWordCell (C + 11) 0 (C + 12))
  (.seq (bumpCell (C + 11) (C + 6) (C + 9) 1)
  (.seq (storeWordDeref (C + 12) (C + 11) 0)
  (.seq (bumpCell (C + 11) (C + 4) (C + 10) 1)
  (.seq (derefWordCell (C + 11) 0 (C + 12))
  (.seq (bumpCell (C + 11) (C + 7) (C + 9) 1)
  (.seq (storeWordDeref (C + 12) (C + 11) 0)
  (.seq (bumpCell (C + 11) (C + 5) (C + 10) 1)
  (.seq (derefWordCell (C + 11) 0 (C + 12))
  (.seq (bumpCell (C + 11) (C + 8) (C + 9) 1)
  (.seq (storeWordDeref (C + 12) (C + 11) 0) (addConstCell (C + 9) (C + 9) 1))))))))))))

@[expose] public def olvCompactBody (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 11) (C + 2) (C + 1) 1)
  (.seq (derefWordCell (C + 11) 0 (C + 10))
  (.seq (iteCell (C + 10) skipStmt (olvCompactKeep C))
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell C C 1))))

@[expose] public def olvCompactProgram (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 1))
  (.seq (storeConstCell 0 (C + 9)) (whileCell C (olvCompactBody C)))

set_option maxHeartbeats 1000000 in

public theorem olvCompactKeep_spec {w C A CS CL N BS BL p q f idv bsv blv : ℕ} {m : Mem w}
    (ctrlA : C + 13 ≤ A) (ctrlCS : C + 13 ≤ CS) (ctrlCL : C + 13 ≤ CL) (ctrlN : C + 13 ≤ N)
    (aBelow : A + p < N) (csBelow : CS + f < N) (clBelow : CL + f < N) (nBelow : N + q < BS)
    (bsBelow : BS + q < BL) (fits : BL + q + 1 < 2 ^ w)
    (pCell : Holds m (C + 1) p) (fCell : Holds m (C + 10) f) (qCell : Holds m (C + 9) q)
    (aCell : Holds m (C + 3) A) (csCell : Holds m (C + 4) CS) (clCell : Holds m (C + 5) CL)
    (nCell : Holds m (C + 6) N) (bsCell : Holds m (C + 7) BS) (blCell : Holds m (C + 8) BL)
    (idCell : Holds m (A + p) idv) (sCell : Holds m (CS + f) bsv) (lCell : Holds m (CL + f) blv) :
    MemSpec (olvCompactKeep C) m fun k m' ↦
      Holds m' (N + q) idv ∧ Holds m' (BS + q) bsv ∧ Holds m' (BL + q) blv ∧
      Holds m' (C + 9) (q + 1) ∧
      (∀ a, a < 2 ^ w → a ≠ C + 9 → a ≠ C + 11 → a ≠ C + 12 → a ≠ N + q → a ≠ BS + q →
        a ≠ BL + q → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧ k = 96 := by
  unfold olvCompactKeep
  mstep bumpCell_spec (mult := 1) (a := A) (b := p) aCell pCell
  mstep derefWordCell_spec (p := A + 1 * p) (by cell_read) (by cell_read [idCell])
  mstep bumpCell_spec (mult := 1) (a := N) (b := q) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := N + 1 * q) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := CS) (b := f) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := CS + 1 * f) (by cell_read) (by cell_read [sCell])
  mstep bumpCell_spec (mult := 1) (a := BS) (b := q) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := BS + 1 * q) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := CL) (b := f) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := CL + 1 * f) (by cell_read) (by cell_read [lCell])
  mstep bumpCell_spec (mult := 1) (a := BL) (b := q) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := BL + 1 * q) (by cell_read) (by cell_read)
  mlast addConstCell_spec (a := q) (k := 1) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    fun a ha h9 h11 h12 hn hs hl ↦ ?_, rfl⟩
  simp (disch := omega) only [cellUpdate_other, Nat.add_zero, Nat.one_mul]

@[expose] public def OlvCompactInv {w : ℕ} (C F A CS CL N BS BL K : ℕ) (fl ids bs bl : ℕ → ℕ)
    (m : Mem w) (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ K ∧
  Holds m' C i ∧ Holds m' (C + 1) (K - i) ∧ Holds m' (C + 2) F ∧ Holds m' (C + 3) A ∧
  Holds m' (C + 4) CS ∧ Holds m' (C + 5) CL ∧ Holds m' (C + 6) N ∧ Holds m' (C + 7) BS ∧
  Holds m' (C + 8) BL ∧ Holds m' (C + 9) (olvKept fl (K - i)).length ∧
  (∀ q, q < (olvKept fl (K - i)).length →
    Holds m' (N + q) (ids ((olvKept fl (K - i)).getD q 0)) ∧
    Holds m' (BS + q) (bs ((olvKept fl (K - i)).getD q 0)) ∧
    Holds m' (BL + q) (bl ((olvKept fl (K - i)).getD q 0))) ∧
  Keeps (C + 13) N (BL + K) m m' ∧ Same 0 C m m'

set_option maxHeartbeats 2000000 in

public theorem olvCompactBody_spec {w C F A CS CL N BS BL K i : ℕ} {fl ids bs bl : ℕ → ℕ}
    {m m₁ : Mem w}
    (ctrlF : C + 13 ≤ F) (ctrlA : C + 13 ≤ A) (ctrlCS : C + 13 ≤ CS) (ctrlCL : C + 13 ≤ CL)
    (flBelow : F + K ≤ N) (idsBelow : A + K ≤ N) (csBelow : CS + K + 1 ≤ N)
    (clBelow : CL + K + 1 ≤ N) (nBelow : N + K ≤ BS) (bsBelow : BS + K ≤ BL)
    (fits : BL + K < 2 ^ w) (flLe : ∀ p, p < K → fl p ≤ K)
    (flCells : ∀ p, p < K → Holds m (F + p) (fl p))
    (idsCells : ∀ p, p < K → Holds m (A + p) (ids p))
    (tabCells : ∀ p, p < K → fl p ≠ 0 → Holds m (CS + fl p) (bs p) ∧ Holds m (CL + fl p) (bl p))
    (inv : OlvCompactInv C F A CS CL N BS BL K fl ids bs bl m (i + 1) m₁) :
    MemSpec (olvCompactBody C) m₁ fun k m' ↦
      OlvCompactInv C F A CS CL N BS BL K fl ids bs bl m i m' ∧ k ≤ 126 := by
  obtain ⟨hi, hc, ht, hF, hA, hCS, hCL, hN, hBS, hBL, hq, outs, f, same⟩ := inv
  have htK : K - (i + 1) < K := by omega
  have e1 : K - i = K - (i + 1) + 1 := by omega
  unfold OlvCompactInv
  rw [e1, olvKept_succ]
  generalize K - (i + 1) = t at *
  have qLe := olvKept_length_le fl t
  generalize hl : olvKept fl t = l at *
  have flt := flLe t htK
  have rfl' : m₁ (BitVec.ofNat w (F + t)) = some (.word (BitVec.ofNat w (fl t))) := by
    rw [f.read (by omega) (by omega) (Or.inl (by omega))]
    exact flCells t htK
  unfold olvCompactBody
  mstep bumpCell_spec (mult := 1) (a := F) (b := t) hF ht
  mstep derefWordCell_spec (p := F + 1 * t) (by cell_read) (by cell_read [rfl'])
  by_cases h0 : fl t = 0
  · have cell0 : cellUpdate (cellUpdate m₁ (C + 11) (.word (BitVec.ofNat w (F + 1 * t))))
        (C + 10) (.word (BitVec.ofNat w (fl t))) (BitVec.ofNat w (C + 10)) = some (.word 0) := by
      rw [cellUpdate_same, h0]; rfl
    refine MemSpec.bind (iteCell_zero_spec cell0 (skipStmt_spec _)) ?_
    rintro _ _ ⟨k₀, rfl, rfl, rfl⟩
    mstep addConstCell_spec (a := t) (k := 1) (by cell_read)
    mlast subConstCell_spec (a := i + 1) (k := 1) (by cell_read)
    simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
    refine ⟨⟨by omega, by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], fun q hq ↦ ?_, ?_, ?_⟩,
      by omega⟩
    · obtain ⟨o1, o2, o3⟩ := outs q hq
      exact ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds]⟩
    · repeat (refine Keeps.update ?_ (by omega) (by omega))
      exact f
    · repeat (refine Same.update ?_ (by omega) (by omega))
      exact same
  · have flFit : fl t < 2 ^ w := by omega
    have nz : BitVec.ofNat w (fl t) ≠ 0 := ofNat_word_ne_zero (by omega) flFit
    obtain ⟨tS, tL⟩ := tabCells t htK h0
    have rd : ∀ a, a < 2 ^ w → C + 13 ≤ a → a < N →
        cellUpdate (cellUpdate m₁ (C + 11) (.word (BitVec.ofNat w (F + 1 * t))))
          (C + 10) (.word (BitVec.ofNat w (fl t))) (BitVec.ofNat w a) = m (BitVec.ofNat w a) := by
      intro a ha l1 l2
      simp (disch := omega) only [cellUpdate_other]
      exact f.read ha l1 (Or.inl l2)
    refine MemSpec.bind (iteCell_nonzero_spec (by cell_read) nz
      (olvCompactKeep_spec (C := C) (A := A) (CS := CS) (CL := CL) (N := N) (BS := BS) (BL := BL) (p := t) (q := l.length) (f := fl t) (idv := ids t) (bsv := bs t)
        (blv := bl t) ctrlA ctrlCS ctrlCL (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
        (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds])
        ((rd _ (by omega) (by omega) (by omega)).trans (idsCells t htK))
        ((rd _ (by omega) (by omega) (by omega)).trans tS)
        ((rd _ (by omega) (by omega) (by omega)).trans tL))) ?_
    rintro _ m₃ ⟨k₀, rfl, oN, oS, oL, oq, fr, rfl⟩
    have rd3 : ∀ a, a < 2 ^ w → a ≠ C + 9 → a ≠ C + 11 → a ≠ C + 12 → a ≠ N + l.length →
        a ≠ BS + l.length → a ≠ BL + l.length → a ≠ C + 10 →
        m₃ (BitVec.ofNat w a) = m₁ (BitVec.ofNat w a) := by
      intro a ha h9 h11 h12 hn hs hb h10
      rw [fr a ha h9 h11 h12 hn hs hb]
      simp (disch := omega) only [cellUpdate_other]
    mstep addConstCell_spec (a := t) (k := 1)
      (by rw [rd3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact ht)
    mlast subConstCell_spec (a := i + 1) (k := 1)
      (by simp (disch := omega) only [cellUpdate_other]
          rw [rd3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]; exact hc)
    simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
    have rdc : ∀ a, a < 2 ^ w → C + 1 < a → a ≠ C + 9 → a ≠ C + 10 → a ≠ C + 11 →
        a ≠ C + 12 → a ≠ N + l.length → a ≠ BS + l.length → a ≠ BL + l.length →
        cellUpdate (cellUpdate m₃ (C + 1) (.word (BitVec.ofNat w (t + 1)))) C
          (.word (BitVec.ofNat w (i + 1 - 1))) (BitVec.ofNat w a) = m₁ (BitVec.ofNat w a) := by
      intro a ha h1 h9 h10 h11 h12 hn hs hb
      simp (disch := omega) only [cellUpdate_other]
      exact rd3 a ha h9 h11 h12 hn hs hb h10
    refine ⟨⟨by omega, by cell_read [Holds], by cell_read [Holds], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun q hq ↦ ?_, ?_, ?_⟩, by omega⟩
    · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hF
    · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hA
    · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hCS
    · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hCL
    · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hN
    · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hBS
    · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)]; exact hBL
    · simp (disch := omega) only [Holds, cellUpdate_other, List.length_append, List.length_singleton]
      exact oq
    · simp only [List.length_append, List.length_singleton] at hq
      rcases Nat.lt_or_ge q l.length with hql | hql
      · obtain ⟨o1, o2, o3⟩ := outs q hql
        rw [olvKept_getD_append hql]
        refine ⟨?_, ?_, ?_⟩
        · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]; exact o1
        · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]; exact o2
        · rw [Holds, rdc _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)]; exact o3
      · obtain rfl : q = l.length := by omega
        rw [olvKept_getD_last]
        refine ⟨?_, ?_, ?_⟩
        · simp (disch := omega) only [Holds, cellUpdate_other]; exact oN
        · simp (disch := omega) only [Holds, cellUpdate_other]; exact oS
        · simp (disch := omega) only [Holds, cellUpdate_other]; exact oL
    · intro a ha l1 wa
      simp (disch := omega) only [cellUpdate_other]
      by_cases hsix : a = C + 9 ∨ a = C + 10 ∨ a = C + 11 ∨ a = C + 12 ∨ a = N + l.length ∨
          a = BS + l.length ∨ a = BL + l.length
      · omega
      · simp only [not_or] at hsix
        obtain ⟨h9, h10, h11, h12, hn, hs, hb⟩ := hsix
        rw [rd3 a ha h9 h11 h12 hn hs hb h10]
        exact f a ha l1 wa
    · intro a ha l1 l2
      simp (disch := omega) only [cellUpdate_other]
      rw [rd3 a ha (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact same a ha l1 l2

public theorem olvCompact_spec {w C F A CS CL N BS BL K : ℕ} {fl ids bs bl : ℕ → ℕ} {m : Mem w}
    (ctrlF : C + 13 ≤ F) (ctrlA : C + 13 ≤ A) (ctrlCS : C + 13 ≤ CS) (ctrlCL : C + 13 ≤ CL)
    (flBelow : F + K ≤ N) (idsBelow : A + K ≤ N) (csBelow : CS + K + 1 ≤ N)
    (clBelow : CL + K + 1 ≤ N) (nBelow : N + K ≤ BS) (bsBelow : BS + K ≤ BL)
    (fits : BL + K < 2 ^ w) (flLe : ∀ p, p < K → fl p ≤ K)
    (cntCell : Holds m C K) (fCell : Holds m (C + 2) F) (aCell : Holds m (C + 3) A)
    (csCell : Holds m (C + 4) CS) (clCell : Holds m (C + 5) CL) (nCell : Holds m (C + 6) N)
    (bsCell : Holds m (C + 7) BS) (blCell : Holds m (C + 8) BL)
    (flCells : ∀ p, p < K → Holds m (F + p) (fl p))
    (idsCells : ∀ p, p < K → Holds m (A + p) (ids p))
    (tabCells : ∀ p, p < K → fl p ≠ 0 → Holds m (CS + fl p) (bs p) ∧ Holds m (CL + fl p) (bl p)) :
    MemSpec (olvCompactProgram C) m fun k m' ↦
      (∀ q, q < (olvKept fl K).length →
        Holds m' (N + q) (ids ((olvKept fl K).getD q 0)) ∧
        Holds m' (BS + q) (bs ((olvKept fl K).getD q 0)) ∧
        Holds m' (BL + q) (bl ((olvKept fl K).getD q 0))) ∧
      Holds m' (C + 9) (olvKept fl K).length ∧
      Keeps (C + 13) N (BL + K) m m' ∧ Same 0 C m m' ∧ k ≤ 130 * K + 9 := by
  unfold olvCompactProgram
  mstep storeConstCell_spec (k := 0) (dst := C + 1)
  mstep storeConstCell_spec (k := 0) (dst := C + 9)
  refine MemSpec.mono (MemSpec.countdown_const (c := 126)
    (OlvCompactInv C F A CS CL N BS BL K fl ids bs bl m) (by omega) ?_ ?_ (N := K) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact olvCompactBody_spec ctrlF ctrlA ctrlCS ctrlCL flBelow idsBelow csBelow clBelow nBelow
      bsBelow fits flLe flCells idsCells tabCells inv
  · unfold OlvCompactInv
    rw [Nat.sub_self]
    have e0 : olvKept fl 0 = [] := rfl
    rw [e0]
    refine ⟨le_rfl, by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
      fun q hq ↦ by simp at hq, ?_, ?_⟩
    · repeat (refine Keeps.update ?_ (by omega) (by omega))
      exact Keeps.refl _ _ _ m
    · repeat (refine Same.update ?_ (by omega) (by omega))
      exact Same.refl _ _ _
  · rintro k m' ⟨⟨-, -, -, -, -, -, -, -, -, -, hq, outs, f, same⟩, hk⟩
    rw [Nat.sub_zero] at hq outs
    exact ⟨outs, hq, f, same, by omega⟩

section Bridge

variable {n : ℕ}

@[expose] public def olvKb (key : ℕ → ℕ) (ord : List ℕ) (r : ℕ) : ℕ := key (ord.getD r 0)

@[expose] public def olvFlag (key : ℕ → ℕ) (ord : List ℕ) (p : ℕ) : ℕ :=
  if olvNew (olvKb key ord) (ord.idxOf p) then olvCnt (olvKb key ord) (ord.idxOf p + 1) else 0

variable {Y : Finset (Fin n)} {x0 : Fin n} {lab : Fin n → ℕ} {key : ℕ → ℕ} {ord : List ℕ}

public theorem olv_ord_lt (hord : IsStableOrder key Y.card ord) {t : ℕ} (ht : t < Y.card) :
    ord.getD t 0 < Y.card := by
  have hl := hord.length
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.mem_range.mp (hord.1.mem_iff.mp (List.getElem_mem _))

public theorem olv_ord_inj (hord : IsStableOrder key Y.card ord) {s t : ℕ} (hs : s < Y.card)
    (ht : t < Y.card) (h : ord.getD s 0 = ord.getD t 0) : s = t := by
  have hl := hord.length
  have nd : ord.Nodup := hord.1.nodup_iff.mpr List.nodup_range
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
  exact (nd.getElem_inj_iff).mp h

public theorem olv_lab_rank (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {r : ℕ} (hr : r < (omRank x0 Y ord).length) :
    lab (omRank x0 Y ord)[r] = olvKb key ord r := by
  have hl := hord.length
  have hr' : r < ord.length := by simpa [omRank] using hr
  simp only [omRank, List.getElem_map, olvKb, List.getD_eq_getElem _ _ hr']
  have hlt : ord[r] < Y.card := by
    have := olv_ord_lt hord (t := r) (by omega)
    rwa [List.getD_eq_getElem _ _ hr'] at this
  rw [hkey _ hlt]

public theorem olv_kb_mono (hord : IsStableOrder key Y.card ord) {r r' : ℕ} (h : r ≤ r')
    (hr' : r' < Y.card) : olvKb key ord r ≤ olvKb key ord r' := by
  have hl := hord.length
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have := List.pairwise_iff_getElem.mp hord.2 r r' (by omega) (by omega) hlt
    unfold olvKb
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    unfold StableBefore at this
    omega

public theorem olv_new_iff_rep (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {r : ℕ} (hr : r < (omRank x0 Y ord).length) :
    olvNew (olvKb key ord) r = true ↔ (omRank x0 Y ord)[r] ∈ repsK (omChoices x0) lab Y := by
  have hl := hord.length
  have hrK : r < Y.card := by simpa [omRank, hl] using hr
  rw [← om_firstOfRun_iff x0 lab Y hkey hord r hr]
  unfold olvNew
  rw [decide_eq_true_iff]
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · simp
  · have hm := olv_kb_mono hord (show r - 1 ≤ r by omega) hrK
    rw [olv_lab_rank hkey hord hr, olv_lab_rank hkey hord (by omega)]
    constructor
    · rintro (h | h)
      · omega
      · exact Or.inr (by omega)
    · rintro (h | h)
      · omega
      · exact Or.inr (by omega)

public theorem olv_flag_ne_zero_iff
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {p : ℕ} (hp : p < Y.card) :
    olvFlag key ord p ≠ 0 ↔ (Y.sort (· ≤ ·)).getD p x0 ∈ repsK (omChoices x0) lab Y := by
  have hl := hord.length
  have hmem : p ∈ ord := hord.1.mem_iff.mpr (List.mem_range.mpr hp)
  have hu : ord.idxOf p < ord.length := List.idxOf_lt_length_of_mem hmem
  have hrl : ord.idxOf p < (omRank x0 Y ord).length := by simpa [omRank] using hu
  have hrk : (omRank x0 Y ord)[ord.idxOf p] = (Y.sort (· ≤ ·)).getD p x0 := by
    simp only [omRank, List.getElem_map, List.getElem_idxOf hu]
  rw [← hrk, ← olv_new_iff_rep hkey hord hrl]
  unfold olvFlag
  have hpos := olvCnt_succ_pos (olvKb key ord) (ord.idxOf p)
  by_cases h : olvNew (olvKb key ord) (ord.idxOf p) = true
  · simp only [h, ↓reduceIte, ne_eq, iff_true]
    omega
  · simp [h]

public theorem olv_kept_map (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) :
    (olvKept (olvFlag key ord) Y.card).map (fun p ↦ (Y.sort (· ≤ ·)).getD p x0) =
      (repsK (omChoices x0) lab Y).sort (· ≤ ·) := by
  unfold olvKept
  rw [List.filter_congr (q := (fun y ↦ decide (y ∈ repsK (omChoices x0) lab Y)) ∘
      (fun p ↦ (Y.sort (· ≤ ·)).getD p x0)) (fun p hp ↦ by
    have := olv_flag_ne_zero_iff (x0 := x0) hkey hord (List.mem_range.mp hp)
    simp only [Function.comp_apply]
    exact decide_eq_decide.mpr this)]
  rw [← List.filter_map, ← om_compact x0 lab Y]
  congr 1
  conv_lhs => rw [← Finset.length_sort (s := Y) (· ≤ ·)]
  exact om_map_getD_range _ _

public theorem olv_kept_length (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) :
    (olvKept (olvFlag key ord) Y.card).length = (repsK (omChoices x0) lab Y).card := by
  have := congrArg List.length (olv_kept_map (x0 := x0) hkey hord)
  rwa [List.length_map, Finset.length_sort] at this

public theorem olv_kept_getD (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {q : ℕ}
    (hq : q < (olvKept (olvFlag key ord) Y.card).length) :
    (Y.sort (· ≤ ·)).getD ((olvKept (olvFlag key ord) Y.card).getD q 0) x0 =
      ((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0 := by
  rw [← olv_kept_map (x0 := x0) hkey hord]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]

public theorem olv_run_interval (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord) {x : Fin n} (hx : x ∈ Y) :
    omStart lab (omRank x0 Y ord) x + (blockK lab Y x).card ≤ Y.card ∧
      0 < (blockK lab Y x).card ∧
      ∀ t, t < Y.card → (olvKb key ord t = lab x ↔
        omStart lab (omRank x0 Y ord) x ≤ t ∧
          t < omStart lab (omRank x0 Y ord) x + (blockK lab Y x).card) := by
  obtain ⟨A, B, hAB, hne, hs⟩ := om_rank_run x0 lab Y hkey hord hx
  have hl := hord.length
  have hrl : (omRank x0 Y ord).length = Y.card := by simp [omRank, hl]
  set Bs := (blockK lab Y x).sort (· ≤ ·) with hBs
  have hBl : Bs.length = (blockK lab Y x).card := Finset.length_sort _
  have hlen : (omRank x0 Y ord).length = A.length + Bs.length + B.length := by
    rw [hAB]; simp only [List.length_append]
  have hBlab : ∀ y ∈ Bs, lab y = lab x := fun y hy ↦
    (Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)).2
  have hpos : 0 < (blockK lab Y x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  rw [hs, ← hBl]
  refine ⟨by omega, by omega, fun t ht ↦ ?_⟩
  have htr : t < (omRank x0 Y ord).length := by omega
  rw [← olv_lab_rank hkey hord htr]
  have e := List.getElem_of_eq hAB htr
  constructor
  · intro hlab
    by_contra hout
    rcases Nat.lt_or_ge t A.length with h1 | h1
    · have : (omRank x0 Y ord)[t] = A[t] := by
        rw [e, List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      exact hne _ (List.mem_append_left _ (this ▸ List.getElem_mem h1)) hlab
    · have h2 : A.length + Bs.length ≤ t := by omega
      have hb : t - (A.length + Bs.length) < B.length := by omega
      have : (omRank x0 Y ord)[t] = B[t - (A.length + Bs.length)] := by
        rw [e, List.getElem_append_right (by simp; omega)]
        simp
      exact hne _ (List.mem_append_right _ (this ▸ List.getElem_mem hb)) hlab
  · rintro ⟨h1, h2⟩
    have : (omRank x0 Y ord)[t] = Bs[t - A.length] := by
      rw [e, List.getElem_append_left (by simp; omega), List.getElem_append_right h1]
    rw [this]
    exact hBlab _ (List.getElem_mem _)

public theorem olv_run_const (kb : ℕ → ℕ) {a b : ℕ} (hnew : olvNew kb a = true)
    (hin : ∀ t, a < t → t < b → olvNew kb t = false) :
    ∀ t, a ≤ t → t < b → olvCnt kb (t + 1) = olvCnt kb (a + 1) ∧ olvSt kb (t + 1) = a := by
  intro t
  induction t with
  | zero =>
    intro h1 _
    obtain rfl : a = 0 := by omega
    simp [olvSt, hnew]
  | succ t ih =>
    intro h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · simp [olvSt, hnew]
    · obtain ⟨c1, c2⟩ := ih (by omega) (by omega)
      have hf := hin (t + 1) hlt h2
      refine ⟨?_, ?_⟩
      · rw [olvCnt, hf]; simpa using c1
      · rw [olvSt, hf]; simpa using c2

public theorem olv_flag_tables {w CS CL : ℕ} {m : Mem w}
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord)
    (cls : ∀ u, u < Y.card → (u + 1 = Y.card ∨ olvNew (olvKb key ord) (u + 1) = true) →
      Holds m (CS + olvCnt (olvKb key ord) (u + 1)) (olvSt (olvKb key ord) (u + 1)) ∧
      Holds m (CL + olvCnt (olvKb key ord) (u + 1)) (u + 1 - olvSt (olvKb key ord) (u + 1)))
    {p : ℕ} (hp : p < Y.card) (hf : olvFlag key ord p ≠ 0) :
    olvFlag key ord p ≤ Y.card ∧
      Holds m (CS + olvFlag key ord p)
        (omStart lab (omRank x0 Y ord) ((Y.sort (· ≤ ·)).getD p x0)) ∧
      Holds m (CL + olvFlag key ord p) (blockK lab Y ((Y.sort (· ≤ ·)).getD p x0)).card := by
  set kb := olvKb key ord with hkb
  have hl := hord.length
  have hmem : p ∈ ord := hord.1.mem_iff.mpr (List.mem_range.mpr hp)
  have hu : ord.idxOf p < ord.length := List.idxOf_lt_length_of_mem hmem
  set u := ord.idxOf p with hudef
  have hrl : u < (omRank x0 Y ord).length := by simpa [omRank] using hu
  have hrk : (omRank x0 Y ord)[u] = (Y.sort (· ≤ ·)).getD p x0 := by
    simp only [omRank, List.getElem_map, hudef, List.getElem_idxOf hu]
  have hnew : olvNew kb u = true := by
    by_contra h
    apply hf
    unfold olvFlag
    rw [← hudef, ← hkb]
    simp [h]
  have hflag : olvFlag key ord p = olvCnt kb (u + 1) := by
    unfold olvFlag
    rw [← hudef, ← hkb]
    simp [hnew]
  set x := (Y.sort (· ≤ ·)).getD p x0 with hx
  have hxY : x ∈ Y := by
    rw [hx, List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact hp)]
    exact (Finset.mem_sort _).mp (List.getElem_mem _)
  obtain ⟨hab, hpos, hint⟩ := olv_run_interval (x0 := x0) hkey hord hxY
  rw [← hkb] at hint
  set a := omStart lab (omRank x0 Y ord) x with ha
  set b := a + (blockK lab Y x).card with hb
  have huK : u < Y.card := by omega
  have hku : kb u = lab x := by rw [← hrk, hkb, olv_lab_rank hkey hord hrl]
  have huin := (hint u huK).mp hku

  have hua : u = a := by
    by_contra hne
    have h1 : a ≤ u - 1 := by omega
    have hk1 : kb (u - 1) = lab x := (hint (u - 1) (by omega)).mpr ⟨h1, by omega⟩
    have : olvNew kb u = false := by
      unfold olvNew
      simp only [decide_eq_false_iff_not, not_or]
      exact ⟨by omega, by omega⟩
    rw [hnew] at this
    exact absurd this (by decide)

  have hin : ∀ t, a < t → t < b → olvNew kb t = false := by
    intro t h1 h2
    have k1 := (hint t (by omega)).mpr ⟨by omega, h2⟩
    have k2 := (hint (t - 1) (by omega)).mpr ⟨by omega, by omega⟩
    unfold olvNew
    simp only [decide_eq_false_iff_not, not_or]
    exact ⟨by omega, by omega⟩
  have hnewa : olvNew kb a = true := hua ▸ hnew
  obtain ⟨c1, c2⟩ := olv_run_const kb hnewa hin (b - 1) (by omega) (by omega)
  have hlast : b - 1 + 1 = Y.card ∨ olvNew kb (b - 1 + 1) = true := by
    rcases Nat.lt_or_ge b Y.card with hlt | hge
    · right
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1]
      have kout : kb b ≠ lab x := fun e ↦ by have := (hint b hlt).mp e; omega
      have kin : kb (b - 1) = lab x := (hint (b - 1) (by omega)).mpr ⟨by omega, by omega⟩
      have hm := olv_kb_mono hord (show b - 1 ≤ b by omega) hlt
      rw [← hkb] at hm
      unfold olvNew
      rw [decide_eq_true_iff]
      exact Or.inr (by omega)
    · left; omega
  obtain ⟨t1, t2⟩ := cls (b - 1) (by omega) hlast
  have hb1 : b - 1 + 1 = b := by omega
  rw [hb1] at t1 t2 c1 c2
  rw [c1, c2] at t1
  rw [c1, c2] at t2
  have hca : olvCnt kb (a + 1) ≤ Y.card := (olvCnt_le kb (a + 1)).trans (by omega)
  rw [hflag, hua]
  exact ⟨hca, t1, by rw [show b - a = (blockK lab Y x).card by omega] at t2; exact t2⟩

public theorem olv_flag_cells {w F : ℕ} {m : Mem w} (hord : IsStableOrder key Y.card ord)
    (flags : ∀ u, u < Y.card → Holds m (F + ord.getD u 0)
      (if olvNew (olvKb key ord) u then olvCnt (olvKb key ord) (u + 1) else 0))
    {p : ℕ} (hp : p < Y.card) : Holds m (F + p) (olvFlag key ord p) := by
  have hl := hord.length
  have hmem : p ∈ ord := hord.1.mem_iff.mpr (List.mem_range.mpr hp)
  have hu : ord.idxOf p < ord.length := List.idxOf_lt_length_of_mem hmem
  have := flags (ord.idxOf p) (by omega)
  rwa [List.getD_eq_getElem _ _ hu, List.getElem_idxOf hu] at this

public theorem olv_flag_le (hord : IsStableOrder key Y.card ord) {p : ℕ} (hp : p < Y.card) :
    olvFlag key ord p ≤ Y.card := by
  have hl := hord.length
  have hmem : p ∈ ord := hord.1.mem_iff.mpr (List.mem_range.mpr hp)
  have hu : ord.idxOf p < ord.length := List.idxOf_lt_length_of_mem hmem
  unfold olvFlag
  have := olvCnt_le (olvKb key ord) (ord.idxOf p + 1)
  split <;> omega

end Bridge

public theorem olvCompact_classes_spec {n w C F A CS CL N BS BL : ℕ} {Y : Finset (Fin n)}
    {x0 : Fin n} {lab : Fin n → ℕ} {key : ℕ → ℕ} {ord : List ℕ} {m : Mem w}
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord)
    (ctrlF : C + 13 ≤ F) (ctrlA : C + 13 ≤ A) (ctrlCS : C + 13 ≤ CS) (ctrlCL : C + 13 ≤ CL)
    (flBelow : F + Y.card ≤ N) (idsBelow : A + Y.card ≤ N) (csBelow : CS + Y.card + 1 ≤ N)
    (clBelow : CL + Y.card + 1 ≤ N) (nBelow : N + Y.card ≤ BS) (bsBelow : BS + Y.card ≤ BL)
    (fits : BL + Y.card < 2 ^ w)
    (cntCell : Holds m C Y.card) (fCell : Holds m (C + 2) F) (aCell : Holds m (C + 3) A)
    (csCell : Holds m (C + 4) CS) (clCell : Holds m (C + 5) CL) (nCell : Holds m (C + 6) N)
    (bsCell : Holds m (C + 7) BS) (blCell : Holds m (C + 8) BL)
    (flags : ∀ u, u < Y.card → Holds m (F + ord.getD u 0)
      (if olvNew (olvKb key ord) u then olvCnt (olvKb key ord) (u + 1) else 0))
    (cls : ∀ u, u < Y.card → (u + 1 = Y.card ∨ olvNew (olvKb key ord) (u + 1) = true) →
      Holds m (CS + olvCnt (olvKb key ord) (u + 1)) (olvSt (olvKb key ord) (u + 1)) ∧
      Holds m (CL + olvCnt (olvKb key ord) (u + 1)) (u + 1 - olvSt (olvKb key ord) (u + 1)))
    (idsCells : ∀ p, p < Y.card → Holds m (A + p) ((Y.sort (· ≤ ·)).getD p x0 : ℕ)) :
    MemSpec (olvCompactProgram C) m fun k m' ↦
      (∀ q, q < (repsK (omChoices x0) lab Y).card →
        Holds m' (N + q) (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0 : ℕ) ∧
        Holds m' (BS + q) (omStart lab (omRank x0 Y ord)
          (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0)) ∧
        Holds m' (BL + q)
          (blockK lab Y (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0)).card) ∧
      Holds m' (C + 9) (repsK (omChoices x0) lab Y).card ∧
      Keeps (C + 13) N (BL + Y.card) m m' ∧ Same 0 C m m' ∧ k ≤ 130 * Y.card + 9 := by
  refine MemSpec.mono (olvCompact_spec (fl := olvFlag key ord)
    (ids := fun p ↦ ((Y.sort (· ≤ ·)).getD p x0 : ℕ))
    (bs := fun p ↦ omStart lab (omRank x0 Y ord) ((Y.sort (· ≤ ·)).getD p x0))
    (bl := fun p ↦ (blockK lab Y ((Y.sort (· ≤ ·)).getD p x0)).card)
    ctrlF ctrlA ctrlCS ctrlCL flBelow idsBelow csBelow clBelow nBelow bsBelow fits
    (fun p hp ↦ olv_flag_le hord hp) cntCell fCell aCell csCell clCell nCell bsCell blCell
    (fun p hp ↦ olv_flag_cells hord flags hp) idsCells
    (fun p hp hf ↦ (olv_flag_tables hkey hord cls hp hf).2)) ?_
  rintro k m' ⟨outs, hq, f, same, hk⟩
  have hlen := olv_kept_length (x0 := x0) hkey hord
  refine ⟨fun q hq' ↦ ?_, by rw [← hlen]; exact hq, f, same, hk⟩
  have hql : q < (olvKept (olvFlag key ord) Y.card).length := by omega
  obtain ⟨o1, o2, o3⟩ := outs q hql
  have e := olv_kept_getD (x0 := x0) hkey hord hql
  simp only [e] at o1 o2 o3
  exact ⟨o1, o2, o3⟩

public theorem olvScan_stable_spec {n w C O KB F CS CL : ℕ} {Y : Finset (Fin n)} {key : ℕ → ℕ}
    {ord : List ℕ} {m : Mem w} (hord : IsStableOrder key Y.card ord)
    (ctrlO : C + 16 ≤ O) (ctrlKB : C + 16 ≤ KB) (ordBelow : O + Y.card ≤ F)
    (kbBelow : KB + Y.card ≤ F) (flagBelow : F + Y.card ≤ CS) (csBelow : CS + Y.card + 1 ≤ CL)
    (fits : CL + Y.card + 1 < 2 ^ w)
    (keysFit : ∀ t, t < Y.card → olvKb key ord t + 1 < 2 ^ w)
    (cntCell : Holds m C Y.card) (oCell : Holds m (C + 2) O) (kbCell : Holds m (C + 3) KB)
    (fCell : Holds m (C + 4) F) (csCell : Holds m (C + 5) CS) (clCell : Holds m (C + 6) CL)
    (ordCells : ∀ t, t < Y.card → Holds m (O + t) (ord.getD t 0))
    (kbCells : ∀ t, t < Y.card → Holds m (KB + t) (olvKb key ord t)) :
    MemSpec (olvScanProgram C) m fun k m' ↦
      (∀ u, u < Y.card → Holds m' (F + ord.getD u 0)
        (if olvNew (olvKb key ord) u then olvCnt (olvKb key ord) (u + 1) else 0)) ∧
      (∀ u, u < Y.card → (u + 1 = Y.card ∨ olvNew (olvKb key ord) (u + 1) = true) →
        Holds m' (CS + olvCnt (olvKb key ord) (u + 1)) (olvSt (olvKb key ord) (u + 1)) ∧
        Holds m' (CL + olvCnt (olvKb key ord) (u + 1)) (u + 1 - olvSt (olvKb key ord) (u + 1))) ∧
      Holds m' (C + 7) (olvCnt (olvKb key ord) Y.card) ∧
      Keeps (C + 16) F (CL + Y.card + 1) m m' ∧ Same 0 C m m' ∧ k ≤ 154 * Y.card + 15 :=
  olvScan_spec ctrlO ctrlKB ordBelow kbBelow flagBelow csBelow fits
    (fun _ ht ↦ olv_ord_lt hord ht) (fun _ _ hs ht h ↦ olv_ord_inj hord hs ht h) keysFit
    cntCell oCell kbCell fCell csCell clCell ordCells kbCells

public theorem olvGather_finset_spec {n w C A H L : ℕ} {Y : Finset (Fin n)} {x0 : Fin n}
    {lab : Fin n → ℕ} {m : Mem w}
    (ctrlA : C + 7 ≤ A) (ctrlL : C + 7 ≤ L) (idsBelow : A + Y.card ≤ H) (labBelow : L + n ≤ H)
    (fits : H + Y.card < 2 ^ w)
    (cntCell : Holds m C Y.card) (srcCell : Holds m (C + 1) A) (dstCell : Holds m (C + 2) H)
    (labCell : Holds m (C + 3) L)
    (idsCells : ∀ j, j < Y.card → Holds m (A + j) ((Y.sort (· ≤ ·)).getD j x0 : ℕ))
    (labCells : ∀ x : Fin n, Holds m (L + x) (lab x)) :
    MemSpec (olvGatherProgram C) m fun k m' ↦
      (∀ j, j < Y.card → Holds m' (H + j) (lab ((Y.sort (· ≤ ·)).getD j x0))) ∧
      Keeps (C + 7) H (H + Y.card) m m' ∧ Same 0 C m m' ∧ k ≤ 51 * Y.card + 3 := by
  refine MemSpec.mono (olvGather_spec (n := n)
    (ids := fun j ↦ ((Y.sort (· ≤ ·)).getD j x0 : ℕ))
    (lab := fun x ↦ if h : x < n then lab ⟨x, h⟩ else 0) ctrlA ctrlL idsBelow labBelow fits
    (fun j _ ↦ ((Y.sort (· ≤ ·)).getD j x0).isLt) cntCell srcCell dstCell labCell idsCells
    (fun x hx ↦ by simpa [hx] using labCells ⟨x, hx⟩)) ?_
  rintro k m' ⟨outs, f, same, hk⟩
  refine ⟨fun j hj ↦ ?_, f, same, hk⟩
  have := outs j hj
  simpa using this

@[expose] public def olvRowDecode (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 7) 0 (C + 16))
  (.seq (wordOpCells .div (C + 17) (C + 16) dir74N)
  (.seq (wordOpCells .rem (C + 18) (C + 16) dir74N)
  (.seq (bumpCell (C + 15) C (C + 17) 3)
  (.seq (derefWordCell (C + 15) 0 (C + 3))
  (.seq (derefWordCell (C + 15) 1 (C + 4))
  (.seq (derefWordCell (C + 15) 2 (C + 5))
  (.seq (addConstCell (C + 14) (dir74Base .input) 1)
    (bumpCell (C + 8) (C + 14) (C + 18) 2))))))))

@[expose] public def olvRowBody (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (olvRowDecode C)
  (.seq (rowReport bfs C)
  (.seq (addConstCell (C + 7) (C + 7) 1) (subConstCell (C + 6) (C + 6) 1)))

@[expose] public def olvRowsLoop (bfs : Stmt) (C : ℕ) : Stmt := whileCell (C + 6) (olvRowBody bfs C)

@[expose] public def olvLevelProgram (bfs : Stmt) (C E : ℕ) : Stmt :=
  .seq (olvRowsLoop bfs C)
  (.seq (copyWordCell E 16)
  (.seq (copyWordCell (E + 1) 17)
  (.seq (copyWordCell (E + 2) 18)
  (.seq (copyWordCell (E + 3) 19)
  (.seq (copyWordCell (E + 4) 20)
  (.seq (copyWordCell (E + 5) 21) (view74LabelsProgram (E + 6))))))))

public theorem olv_eval_rem_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (pos : 0 < b) :
    evalWordBinary .rem (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a % b))) := by
  have ne := ofNat_word_ne_zero pos hb
  simp only [evalWordBinary, ne, ite_false, Option.some.injEq, Value.word.injEq]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat w a) % (BitVec.ofNat w b)).toNat = _
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le a b) ha)]

@[expose] public noncomputable def olvRow {n : ℕ} (ctx : Section74Context n)
    (par : ℕ → Bool × ℕ × ℕ) (k v : ℕ) : Fin n → Bool :=
  if h : 0 < n then
    reportedRow ctx (par (v / n)).1 (par (v / n)).2.1 (par (v / n)).2.2 k ⟨v % n, Nat.mod_lt _ h⟩
  else fun _ ↦ false

public theorem olv_static_keeps {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {c : ℕ} (h : Static74 m ctx L) (hc : c ≤ 192)
    (k : Keeps c (regionBase n .bfsWork + seg n) (regionBase n .bfsWork + seg n) m m') :
    Static74 m' ctx L := by
  have fits := static74_fits n
  exact h.of_keeps_above (by omega) k (by unfold low74Dir; omega) (by omega)

public theorem olv_ready_keeps
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {n : ℕ} {ctx : Section74Context n}
    {m m' : Mem (wordWidth 96 n)} {c lo hi : ℕ} (r : Ready n ctx m) (hc : c ≤ 192)
    (hlo : regionBase n .bfsWork + seg n ≤ lo) (k : Keeps c lo hi m m') : Ready n ctx m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have mb := bfs74_mailbox n
  exact hbfs.ready_frame ctx m m' r
    (k.same (by unfold low74Dir; omega) (Or.inl (by unfold cstackBase; omega)))
    (k.same (by omega) (Or.inl (by omega))) (k.same (by omega) (Or.inl (by omega)))
    (k.same (by omega) (Or.inl (by omega)))

@[expose] public def OlvRowState
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (C SP dp P k s : ℕ)
    (row : ℕ → Fin n → Bool) (d : ℕ → ℕ) (m : Mem (wordWidth 96 n)) (i : ℕ)
    (m' : Mem (wordWidth 96 n)) : Prop :=
  i ≤ s ∧ Holds m' (C + 6) i ∧ Holds m' (C + 7) (dp + (s - i)) ∧ Holds m' C SP ∧
  Holds m' (C + 2) k ∧ Holds m' (C + 9) (s - i) ∧ Holds m' (C + 1) (P + n * (s - i)) ∧
  SampledMembershipWords m' P ((List.range (s - i)).map fun t ↦ row (d t)) ∧
  Ready n ctx m' ∧ Static74 m' ctx L ∧
  FrameOn (fun j ↦ j < 128 ∨ (C ≤ j ∧ j < C + 19) ∨ (256 ≤ j ∧ j < seg n) ∨
    (regionBase n .bfsWork ≤ j ∧ j < regionBase n .bfsWork + seg n) ∨
    (P ≤ j ∧ j < P + n * (s - i))) m m'

set_option maxHeartbeats 1000000 in

public theorem olvRowDecode_spec {w C SP a v n I si ci lo hi : ℕ} {nbr : Bool} {m : Mem w}
    (highC : C + 19 ≤ 192) (spLo : 256 ≤ SP) (aLo : 256 ≤ a) (tFit : SP + 3 * si + 2 < 2 ^ w)
    (aFit : a < 2 ^ w) (vFit : v < 2 ^ w) (nFit : n < 2 ^ w) (hn : 0 < n)
    (hsi : v / n = si) (hci : v % n = ci)
    (spCell : Holds m C SP) (ptrCell : Holds m (C + 7) a) (vCell : Holds m a v)
    (nCell : Holds m dir74N n) (iCell : Holds m (dir74Base .input) I)
    (nbrCell : m (BitVec.ofNat w (SP + 3 * si)) = some (.word (bitWord w nbr)))
    (loCell : Holds m (SP + 3 * si + 1) lo) (hiCell : Holds m (SP + 3 * si + 2) hi) :
    MemSpec (olvRowDecode C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 3)) = some (.word (bitWord w nbr)) ∧ Holds m' (C + 4) lo ∧
      Holds m' (C + 5) hi ∧ Holds m' (C + 8) (I + 1 + 2 * ci) ∧
      FrameOn (fun j ↦ (C + 3 ≤ j ∧ j ≤ C + 5) ∨ j = C + 8 ∨ (C + 14 ≤ j ∧ j < C + 19)) m m' ∧
        k = 67 := by
  have hN : dir74N = 193 := rfl
  have hdI : dir74Base .input = 225 := rfl
  unfold olvRowDecode
  mstep derefWordCell_spec (p := a) (off := 0) ptrCell (by rw [Nat.add_zero]; exact vCell)
  mstep wordOpCells_spec (r := BitVec.ofNat w si) (by vr_read) (by vr_read nCell)
    (by rw [← hsi]; exact eval_div_ofNat vFit nFit hn)
  mstep wordOpCells_spec (r := BitVec.ofNat w ci) (by vr_read) (by vr_read nCell)
    (by rw [← hci]; exact olv_eval_rem_ofNat vFit nFit hn)
  mstep bumpCell_spec (mult := 3) (a := SP) (b := si) (by vr_read spCell) (by vr_read)
  mstep derefWordCell_spec (p := SP + 3 * si) (off := 0) (by vr_read) (by vr_read nbrCell)
  mstep derefWordCell_spec (p := SP + 3 * si) (off := 1) (by vr_read) (by vr_read loCell)
  mstep derefWordCell_spec (p := SP + 3 * si) (off := 2) (by vr_read) (by vr_read hiCell)
  mstep addConstCell_spec (a := I) (k := 1) (by vr_read iCell)
  mlast bumpCell_spec (mult := 2) (a := I + 1) (b := ci) (by vr_read) (by vr_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

set_option maxHeartbeats 4000000 in

public theorem olvRowBody_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C SP dp P k s ns i : ℕ} {par : ℕ → Bool × ℕ × ℕ} {d : ℕ → ℕ}
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (spLo : regionBase n .bfsWork + seg n ≤ SP) (spHi : SP + 3 * ns ≤ dp) (dpHi : dp + s ≤ P)
    (rowsFit : P + n * s < 2 ^ wordWidth 96 n) (dFit : ns * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n)
    (parFit : ∀ si, si < ns →
      (par si).2.1 < 2 ^ wordWidth 96 n ∧ (par si).2.2 < 2 ^ wordWidth 96 n)
    (dLt : ∀ t, t < s → d t < ns * n)
    (dCells : ∀ t, t < s → Holds m (dp + t) (d t))
    (parCells : ∀ si, si < ns →
      m (BitVec.ofNat _ (SP + 3 * si)) = some (.word (bitWord _ (par si).1)) ∧
      Holds m (SP + 3 * si + 1) (par si).2.1 ∧ Holds m (SP + 3 * si + 2) (par si).2.2)
    (inv : OlvRowState Ready ctx L C SP dp P k s (olvRow ctx par k) d m (i + 1) m₁) :
    MemSpec (olvRowBody bfs C) m₁ fun k' m' ↦
      OlvRowState Ready ctx L C SP dp P k s (olvRow ctx par k) d m i m' ∧
        k' ≤ rowSteps T 153 n + 79 := by
  obtain ⟨hle, h6, h7, h0, h2, h9, h1, words, ready₁, st₁, f⟩ := inv
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have htS : s - (i + 1) < s := by omega
  have e1 : s - i = s - (i + 1) + 1 := by omega
  unfold OlvRowState
  rw [e1]
  generalize s - (i + 1) = t at *
  have hdt := dLt t htS
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hdt
    · exact h
  obtain ⟨si, hsiv⟩ : ∃ si, d t / n = si := ⟨_, rfl⟩
  obtain ⟨ci, hciv⟩ : ∃ ci, d t % n = ci := ⟨_, rfl⟩
  have hsi : si < ns := hsiv ▸ (Nat.div_lt_iff_lt_mul hn).mpr hdt
  have hci : ci < n := hciv ▸ Nat.mod_lt _ hn
  have hrow : olvRow ctx par k (d t) =
      reportedRow ctx (par si).1 (par si).2.1 (par si).2.2 k ⟨ci, hci⟩ := by
    unfold olvRow
    simp only [hn, ↓reduceDIte]
    subst hsiv hciv
    rfl
  obtain ⟨pNbr, pLo, pHi⟩ := parCells si hsi
  obtain ⟨loFit, hiFit⟩ := parFit si hsi
  obtain ⟨dN, -, -, -, dB⟩ := st₁.dirs.dir
  have dI := dB .input
  have hmulS : n * (t + 1) ≤ n * s := Nat.mul_le_mul_left n (by omega)
  have hmul : n * (t + 1) = n * t + n := Nat.mul_succ n t
  have dtFit : d t < 2 ^ wordWidth 96 n := by omega
  have rdm : ∀ a, a < 2 ^ wordWidth 96 n → regionBase n .bfsWork + seg n ≤ a → a < P →
      m₁ (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) := fun a ha l u ↦ f.read ha (by omega)
  unfold olvRowBody
  refine MemSpec.bind (olvRowDecode_spec (C := C) (SP := SP) (a := dp + t) (v := d t) (n := n)
    (I := regionBase n .input) (si := si) (ci := ci) (lo := (par si).2.1) (hi := (par si).2.2)
    (nbr := (par si).1) highC (by omega) (by omega) (by omega) (by omega) dtFit (by omega) hn
    hsiv hciv h0 h7
    (by rw [Holds, rdm _ (by omega) (by omega) (by omega)]; exact dCells t htS) dN dI
    (by rw [rdm _ (by omega) (by omega) (by omega)]; exact pNbr)
    (by rw [Holds, rdm _ (by omega) (by omega) (by omega)]; exact pLo)
    (by rw [Holds, rdm _ (by omega) (by omega) (by omega)]; exact pHi)) ?_
  rintro k₉ m₉ ⟨c3, c4, c5, c8, f9, rfl⟩
  have k9 : Keeps 192 (regionBase n .bfsWork + seg n) (regionBase n .bfsWork + seg n) m₁ m₉ :=
    fun j fj cj wj ↦ f9.read fj (by omega)
  have st₉ := olv_static_keeps st₁ le_rfl k9
  have ready₉ := olv_ready_keeps hbfs ready₁ le_rfl le_rfl k9
  have r9 : ∀ a, a < 2 ^ wordWidth 96 n →
      (a < C + 3 ∨ (C + 6 ≤ a ∧ a < C + 8) ∨ (C + 9 ≤ a ∧ a < C + 14) ∨ C + 19 ≤ a) →
      m₉ (BitVec.ofNat _ a) = m₁ (BitVec.ofNat _ a) := fun a ha h ↦ f9.read ha (by omega)
  refine MemSpec.bind (rowReport_spec hbfs ⟨ci, hci⟩ st₉ ready₉ lowC highC (P := P + n * t)
    (r := t) (k := k) (by omega) (by omega) hk loFit hiFit
    (by rw [Holds, r9 _ (by omega) (by omega)]; exact h1)
    (by rw [Holds, r9 _ (by omega) (by omega)]; exact h2)
    c3 c4 c5 c8 (by rw [Holds, r9 _ (by omega) (by omega)]; exact h9)) ?_
  rintro _ m₃ ⟨rows, wp3, rc3, ready₃, st₃, f₃, c₃⟩
  have r3 : ∀ a, a < 2 ^ wordWidth 96 n → (a = C ∨ a = C + 2 ∨ a = C + 6 ∨ a = C + 7) →
      m₃ (BitVec.ofNat _ a) = m₁ (BitVec.ofNat _ a) := by
    intro a ha h
    rw [f₃.read ha (by omega), r9 a ha (by omega)]
  mstep addConstCell_spec (a := dp + t) (k := 1)
    (by rw [r3 _ (by omega) (by omega)]; exact h7)
  mlast subConstCell_spec (a := i + 1) (k := 1)
    (by simp (disch := omega) only [cellUpdate_other]; rw [r3 _ (by omega) (by omega)]; exact h6)
  refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · simp (disch := omega) only [Holds, cellUpdate_other]
    rw [r3 _ (by omega) (by omega)]; exact h0
  · simp (disch := omega) only [Holds, cellUpdate_other]
    rw [r3 _ (by omega) (by omega)]; exact h2
  · simp (disch := omega) only [Holds, cellUpdate_other]; exact rc3
  · simp (disch := omega) only [Holds, cellUpdate_other]
    exact wp3.trans (holds_word_congr (by omega))
  · simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [hrow]
    refine sampledMembershipWords_snoc (sampledMembershipWords_frame words fun j l1 l2 ↦ ?_) ?_
    · rw [List.length_map, List.length_range] at l2
      simp (disch := omega) only [cellUpdate_other]
      rw [f₃.read (by omega) (by omega), r9 _ (by omega) (by omega)]
    · rw [List.length_map, List.length_range]
      intro j hj
      have hj' : j < n := by simpa using hj
      simp (disch := omega) only [cellUpdate_other]
      exact rows j hj
  · exact hbfs.ready_update (hbfs.ready_update ready₃ (by omega)) (by omega)
  · exact (st₃.update_control (by omega)).update_control (by omega)
  · refine (f.mono fun j h ↦ by omega).trans ?_
    refine (f9.mono fun j h ↦ by omega).trans ?_
    refine (f₃.mono fun j h ↦ by omega).trans ?_
    vr_frame

public theorem olvRows_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C SP dp P k s ns : ℕ} {par : ℕ → Bool × ℕ × ℕ} {d : ℕ → ℕ}
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (spLo : regionBase n .bfsWork + seg n ≤ SP) (spHi : SP + 3 * ns ≤ dp) (dpHi : dp + s ≤ P)
    (rowsFit : P + n * s < 2 ^ wordWidth 96 n) (dFit : ns * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n)
    (parFit : ∀ si, si < ns →
      (par si).2.1 < 2 ^ wordWidth 96 n ∧ (par si).2.2 < 2 ^ wordWidth 96 n)
    (dLt : ∀ t, t < s → d t < ns * n)
    (dCells : ∀ t, t < s → Holds m (dp + t) (d t))
    (parCells : ∀ si, si < ns →
      m (BitVec.ofNat _ (SP + 3 * si)) = some (.word (bitWord _ (par si).1)) ∧
      Holds m (SP + 3 * si + 1) (par si).2.1 ∧ Holds m (SP + 3 * si + 2) (par si).2.2)
    (spCell : Holds m C SP) (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (cntCell : Holds m (C + 6) s) (ptrCell : Holds m (C + 7) dp) (rcCell : Holds m (C + 9) 0) :
    MemSpec (olvRowsLoop bfs C) m fun k' m' ↦
      SampledMembershipWords m' P ((List.range s).map fun t ↦ olvRow ctx par k (d t)) ∧
      Holds m' (C + 1) (P + n * s) ∧ Holds m' (C + 9) s ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun j ↦ j < 128 ∨ (C ≤ j ∧ j < C + 19) ∨ (256 ≤ j ∧ j < seg n) ∨
        (regionBase n .bfsWork ≤ j ∧ j < regionBase n .bfsWork + seg n) ∨
        (P ≤ j ∧ j < P + n * s)) m m' ∧
      k' ≤ (rowSteps T 153 n + 83) * s + 3 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  refine MemSpec.mono (MemSpec.countdown_const (c := rowSteps T 153 n + 79)
    (OlvRowState Ready ctx L C SP dp P k s (olvRow ctx par k) d m) (by omega) ?_ ?_
    (N := s) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro i m₁ inv
    exact olvRowBody_spec hbfs lowC highC spLo spHi dpHi rowsFit dFit hk parFit dLt dCells
      parCells inv
  · unfold OlvRowState
    rw [Nat.sub_self]
    refine ⟨le_rfl, cntCell, by simpa using ptrCell, spCell, kCell, rcCell, by simpa using wpCell,
      by rw [List.range_zero, List.map_nil]; trivial, ready, st, FrameOn.refl _ _⟩
  · rintro k' m' ⟨⟨-, -, -, -, -, h9, h1, words, ready', st', f⟩, hk'⟩
    rw [Nat.sub_zero] at h9 h1 words f
    exact ⟨words, h1, h9, ready', st', f, le_trans hk' (le_of_eq (by ring))⟩

set_option maxHeartbeats 2000000 in

public theorem olvLevel_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C E SP dp P D k s ns raw a b table dest : ℕ} {par : ℕ → Bool × ℕ × ℕ} {d : ℕ → ℕ}
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (lowC : 128 ≤ C) (ctrlE : C + 19 ≤ E) (highE : E + 13 ≤ 192)
    (rawLo : regionBase n .bfsWork + seg n ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table) (descLo : table + 2 * n ≤ D)
    (descHi : D + 2 ≤ SP) (spHi : SP + 3 * ns ≤ dp) (dpHi : dp + s ≤ P)
    (rowsFit : P + n * s < 2 ^ wordWidth 96 n) (destLo : table + 2 * n ≤ dest)
    (destFit : dest + n < 2 ^ wordWidth 96 n) (dFit : ns * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n)
    (parFit : ∀ si, si < ns →
      (par si).2.1 < 2 ^ wordWidth 96 n ∧ (par si).2.2 < 2 ^ wordWidth 96 n)
    (dLt : ∀ t, t < s → d t < ns * n)
    (dCells : ∀ t, t < s → Holds m (dp + t) (d t))
    (parCells : ∀ si, si < ns →
      m (BitVec.ofNat _ (SP + 3 * si)) = some (.word (bitWord _ (par si).1)) ∧
      Holds m (SP + 3 * si + 1) (par si).2.1 ∧ Holds m (SP + 3 * si + 2) (par si).2.2)
    (spCell : Holds m C SP) (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (cntCell : Holds m (C + 6) s) (ptrCell : Holds m (C + 7) dp) (rcCell : Holds m (C + 9) 0)
    (h16 : Holds m E (2 * n)) (h17 : Holds m (E + 1) table) (h18 : Holds m (E + 2) n)
    (h19 : Holds m (E + 3) raw) (h20 : Holds m (E + 4) b) (h21 : Holds m (E + 5) a)
    (lCount : Holds m (E + 6) 1) (lDesc : Holds m (E + 7) D) (lDest : Holds m (E + 8) dest)
    (dBase : Holds m D P) (dCount : Holds m (D + 1) s) :
    MemSpec (olvLevelProgram bfs C E) m fun k' m' ↦
      PositionWords dest ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0)
        ((List.range s).map fun t ↦ olvRow ctx par k (d t)))) m' ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun j ↦ j < 192 ∨ (256 ≤ j ∧ j < seg n) ∨
        (regionBase n .bfsWork ≤ j ∧ j < regionBase n .bfsWork + seg n) ∨
        (raw ≤ j ∧ j < table + 2 * n) ∨ (P ≤ j ∧ j < P + n * s) ∨
        (dest ≤ j ∧ j < dest + n)) m m' ∧
      k' ≤ s * (rowSteps T 153 n + 35 * n + 133) + 41 * n + 109 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  unfold olvLevelProgram
  refine MemSpec.bind (olvRows_spec hbfs st ready lowC (by omega) (by omega) spHi dpHi rowsFit
    dFit hk parFit dLt dCells parCells spCell wpCell kCell cntCell ptrCell rcCell) ?_
  rintro k₁ m₁ ⟨words, -, -, ready₁, st₁, f₁, c₁⟩
  have r1 : ∀ x, x < 2 ^ wordWidth 96 n →
      ((C + 19 ≤ x ∧ x < 192) ∨ (regionBase n .bfsWork + seg n ≤ x ∧ x < P)) →
      m₁ (BitVec.ofNat _ x) = m (BitVec.ofNat _ x) := fun x hx h ↦ f₁.read hx (by omega)
  mstep copyWordCell_spec (by rw [r1 _ (by omega) (by omega)]; exact h16)
  mstep copyWordCell_spec
    (by simp (disch := omega) only [cellUpdate_other]; rw [r1 _ (by omega) (by omega)]; exact h17)
  mstep copyWordCell_spec
    (by simp (disch := omega) only [cellUpdate_other]; rw [r1 _ (by omega) (by omega)]; exact h18)
  mstep copyWordCell_spec
    (by simp (disch := omega) only [cellUpdate_other]; rw [r1 _ (by omega) (by omega)]; exact h19)
  mstep copyWordCell_spec
    (by simp (disch := omega) only [cellUpdate_other]; rw [r1 _ (by omega) (by omega)]; exact h20)
  mstep copyWordCell_spec
    (by simp (disch := omega) only [cellUpdate_other]; rw [r1 _ (by omega) (by omega)]; exact h21)
  have hlen : ((List.range s).map fun t ↦ olvRow ctx par k (d t)).length = s := by simp
  have r7 : ∀ x, x < 2 ^ wordWidth 96 n →
      ((C + 19 ≤ x ∧ x < 192) ∨ (regionBase n .bfsWork + seg n ≤ x ∧ x < P)) →
      cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m₁ 16
        (.word (BitVec.ofNat _ (2 * n)))) 17 (.word (BitVec.ofNat _ table))) 18
        (.word (BitVec.ofNat _ n))) 19 (.word (BitVec.ofNat _ raw))) 20
        (.word (BitVec.ofNat _ b))) 21 (.word (BitVec.ofNat _ a)) (BitVec.ofNat _ x) =
      m (BitVec.ofNat _ x) := by
    intro x hx h
    simp (disch := omega) only [cellUpdate_other]
    exact r1 x hx h
  refine MemSpec.mono (view74Labels_spec (C := E + 6) (raw := raw) (table := table) (a := a)
    (b := b) (D := D) (dest := dest) (blocks := [(List.range s).map fun t ↦ olvRow ctx par k (d t)])
    (base := fun _ ↦ P) (by omega) (by omega) rawA rawB afterA afterB descLo destLo
    (by simp; omega) destFit
    (fun i h ↦ by simp only [List.length_cons, List.length_nil] at h; omega)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simp only [List.getElem_cons_zero, hlen]; omega)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simp only [List.getElem_cons_zero, hlen]; omega)
    (by simp (disch := omega) only [cellUpdate_other, cellUpdate_same])
    (by simp (disch := omega) only [cellUpdate_other, cellUpdate_same])
    (by simp (disch := omega) only [cellUpdate_other, cellUpdate_same])
    (by simp (disch := omega) only [cellUpdate_other, cellUpdate_same])
    (by simp (disch := omega) only [cellUpdate_other, cellUpdate_same])
    (by simp only [cellUpdate_same])
    (by rw [r7 _ (by omega) (by omega)]; exact lCount)
    (by rw [r7 _ (by omega) (by omega)]; exact lDesc)
    (by rw [r7 _ (by omega) (by omega)]; exact lDest)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, r7 _ (by omega) (by omega)]; exact dBase)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      simp only [List.getElem_cons_zero, hlen]
      rw [Nat.mul_zero, Nat.add_zero, r7 _ (by omega) (by omega)]; exact dCount)
    (fun i h ↦ by
      simp only [List.length_cons, List.length_nil] at h
      obtain rfl : i = 0 := by omega
      refine sampledMembershipWords_frame words fun x l1 l2 ↦ ?_
      simp only [List.getElem_cons_zero, hlen] at l2
      simp (disch := omega) only [cellUpdate_other])) ?_
  rintro k₂ m₂ ⟨out, -, -, keep, same, c₂⟩
  have e : [(List.range s).map fun t ↦ olvRow ctx par k (d t)].flatten =
      (List.range s).map fun t ↦ olvRow ctx par k (d t) := by simp
  rw [e] at out
  rw [e, hlen] at c₂
  refine ⟨out, olv_ready_keeps hbfs (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update
    (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready₁ (by omega)) (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega) rawLo keep,
    ((((((st₁.update_control (by omega)).update_control (by omega)).update_control
      (by omega)).update_control (by omega)).update_control (by omega)).update_control
      (by omega)).of_keeps_above (by omega) keep (by unfold low74Dir; omega) (by omega), ?_, ?_⟩
  · refine (f₁.mono fun j h ↦ by omega).trans ?_
    intro j hj wj
    rcases Nat.lt_or_ge j raw with h | h
    · rw [keep j hj (by omega) (Or.inl h)]
      simp (disch := omega) only [cellUpdate_other]
    · rcases Nat.lt_or_ge j (dest + n) with h' | h'
      · rw [same j hj (by omega) (by omega)]
        simp (disch := omega) only [cellUpdate_other]
      · rw [keep j hj (by omega) (Or.inr h')]
        simp (disch := omega) only [cellUpdate_other]
  · have e2 : (rowSteps T 153 n + 83) * s + 3 + 24 + ((35 * n + 50) * s + 33 * 1 + 41 * n + 49) =
        s * (rowSteps T 153 n + 35 * n + 133) + 41 * n + 109 := by ring
    simp only [List.length_cons, List.length_nil] at c₂
    omega

@[expose] public def olvViewPar (σ : ℕ) (v : RoundPathView) (si : ℕ) : Bool × ℕ × ℕ :=
  familyParams σ (slotFamily σ ((omViewSlots σ v).getD si 0))

@[expose] public def olvDrawVal {S M : ℕ} (σd : Fin S → Fin M) (t : ℕ) : ℕ :=
  if h : t < S then (σd ⟨t, h⟩ : ℕ) else 0

@[expose] public noncomputable def olvLevelRowList {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) {S : ℕ} (σd : Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (s : ℕ) : List (Fin n → Bool) :=
  (List.range s).map fun t ↦ olvRow ctx (olvViewPar ctx.σ v) (ctx.E - 4 * ctx.Δ + j)
    (olvDrawVal σd t)

public theorem olvRow_eq_omViewRow {n : ℕ} (ctx : Section74Context n) (v : RoundPathView)
    (j : ℕ) (q : Fin (viewRows (roundTag ctx.σ n) v).card) :
    olvRow ctx (olvViewPar ctx.σ v) (ctx.E - 4 * ctx.Δ + j) q =
      omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v q := by
  have hcard := omViewRows_card ctx.σ n v
  have hq := q.isLt
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have h0 : (omViewSlots ctx.σ v).length * n = 0 := Nat.mul_eq_zero.mpr (Or.inr h)
      omega
    · exact h
  obtain ⟨hsl, hval⟩ := omViewIdx_val ctx.σ n v q
  unfold olvRow
  simp only [hn, ↓reduceDIte]
  have hpar : olvViewPar ctx.σ v ((q : ℕ) / n) =
      familyParams ctx.σ (slotFamily ctx.σ ((omViewSlots ctx.σ v)[(q : ℕ) / n]'hsl)) := by
    unfold olvViewPar
    rw [List.getD_eq_getElem _ _ hsl]
  rw [hpar, ← radius_sub_one_toNat, reportedRow_eq_rowMatrix]
  have hidx : finProdFinEquiv ((omViewSlots ctx.σ v)[(q : ℕ) / n]'hsl,
      (⟨(q : ℕ) % n, Nat.mod_lt _ hn⟩ : Fin n)) = omViewIdx ctx.σ n v q := by
    apply Fin.ext
    rw [finProdFinEquiv_apply_val, hval]
    simp only []
    ring
  rw [hidx]
  rfl

public theorem olvLevelRowList_mem_iff {n : ℕ} (ctx : Section74Context n) (v : RoundPathView)
    (j : ℕ) {S : ℕ} (σd : Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) {s : ℕ}
    (hsS : s ≤ S) (r : Fin n → Bool) :
    r ∈ olvLevelRowList ctx v j σd s ↔ ∃ j' : Fin S, j'.val < s ∧
      r = omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v (σd j') := by
  unfold olvLevelRowList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, by omega⟩, ht, ?_⟩
    have e : olvDrawVal σd t = ((σd ⟨t, by omega⟩ : Fin _) : ℕ) := by
      unfold olvDrawVal; simp only [show t < S by omega, ↓reduceDIte]
    rw [e, olvRow_eq_omViewRow]
  · rintro ⟨j', hj', rfl⟩
    refine ⟨j'.val, hj', ?_⟩
    have e : olvDrawVal σd j'.val = ((σd j' : Fin _) : ℕ) := by
      unfold olvDrawVal; simp only [j'.isLt, ↓reduceDIte]
    rw [e, olvRow_eq_omViewRow]

public theorem olv_levelLabels_iff {n : ℕ} (ctx : Section74Context n) (v : RoundPathView)
    (j : ℕ) {S : ℕ} (σd : Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) {s : ℕ}
    (hsS : s ≤ S) (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) (olvLevelRowList ctx v j σd s) x =
        refineMembershipRows (fun _ ↦ 0) (olvLevelRowList ctx v j σd s) y ↔
      sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd (levelJ S s) x =
        sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd (levelJ S s) y :=
  om_levelLabels_iff _ σd s _ (olvLevelRowList_mem_iff ctx v j σd hsS) x y

set_option maxHeartbeats 1000000 in

public theorem olvLevel_paper
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C E SP dp P D s raw a b table dest S : ℕ} (j : ℕ) (v : RoundPathView)
    (σd : Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (hsS : s ≤ S)
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (lowC : 128 ≤ C) (ctrlE : C + 19 ≤ E) (highE : E + 13 ≤ 192)
    (rawLo : regionBase n .bfsWork + seg n ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table) (descLo : table + 2 * n ≤ D)
    (descHi : D + 2 ≤ SP) (spHi : SP + 3 * (omViewSlots ctx.σ v).length ≤ dp)
    (dpHi : dp + s ≤ P) (rowsFit : P + n * s < 2 ^ wordWidth 96 n)
    (destLo : table + 2 * n ≤ dest) (destFit : dest + n < 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (dCells : ∀ t, t < s → Holds m (dp + t) (olvDrawVal σd t))
    (parCells : ∀ si, si < (omViewSlots ctx.σ v).length →
      m (BitVec.ofNat _ (SP + 3 * si)) = some (.word (bitWord _ (olvViewPar ctx.σ v si).1)) ∧
      Holds m (SP + 3 * si + 1) (olvViewPar ctx.σ v si).2.1 ∧
      Holds m (SP + 3 * si + 2) (olvViewPar ctx.σ v si).2.2)
    (spCell : Holds m C SP) (wpCell : Holds m (C + 1) P)
    (kCell : Holds m (C + 2) (ctx.E - 4 * ctx.Δ + j))
    (cntCell : Holds m (C + 6) s) (ptrCell : Holds m (C + 7) dp) (rcCell : Holds m (C + 9) 0)
    (h16 : Holds m E (2 * n)) (h17 : Holds m (E + 1) table) (h18 : Holds m (E + 2) n)
    (h19 : Holds m (E + 3) raw) (h20 : Holds m (E + 4) b) (h21 : Holds m (E + 5) a)
    (lCount : Holds m (E + 6) 1) (lDesc : Holds m (E + 7) D) (lDest : Holds m (E + 8) dest)
    (dBase : Holds m D P) (dCount : Holds m (D + 1) s) :
    MemSpec (olvLevelProgram bfs C E) m fun k' m' ↦
      PositionWords dest ((List.finRange n).map
        (refineMembershipRows (fun _ ↦ 0) (olvLevelRowList ctx v j σd s))) m' ∧
      (∀ x y : Fin n,
        refineMembershipRows (fun _ ↦ 0) (olvLevelRowList ctx v j σd s) x =
            refineMembershipRows (fun _ ↦ 0) (olvLevelRowList ctx v j σd s) y ↔
          sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd (levelJ S s) x =
            sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd (levelJ S s) y) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 192 ∨ (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
        (raw ≤ i ∧ i < table + 2 * n) ∨ (P ≤ i ∧ i < P + n * s) ∨
        (dest ≤ i ∧ i < dest + n)) m m' ∧
      k' ≤ s * (rowSteps T 153 n + 35 * n + 133) + 41 * n + 109 := by
  have low := low_le_seg n
  have segFit := segments_fit n
  have sig := st.sigma_eq
  have hcard := omViewRows_card ctx.σ n v
  have hns : (omViewSlots ctx.σ v).length ≤ 2 * ctx.σ + 1 := by
    unfold omViewSlots
    exact (List.length_filter_le _ _).trans (by simp)
  have hnsn : (omViewSlots ctx.σ v).length * n ≤ 73 * n :=
    Nat.mul_le_mul_right n (by omega)
  refine MemSpec.mono (olvLevel_spec (par := olvViewPar ctx.σ v) (d := olvDrawVal σd) hbfs st
    ready lowC ctrlE highE rawLo rawA rawB afterA afterB descLo descHi spHi dpHi rowsFit destLo
    destFit (by omega) hk
    (fun si _ ↦ by
      have := familyParams_le ctx.σ ((omViewSlots ctx.σ v).getD si 0)
      unfold olvViewPar
      omega)
    (fun t ht ↦ by
      unfold olvDrawVal
      simp only [show t < S by omega, ↓reduceDIte]
      rw [← hcard]
      exact Fin.isLt _)
    dCells parCells spCell wpCell kCell cntCell ptrCell rcCell h16 h17 h18 h19 h20 h21 lCount
    lDesc lDest dBase dCount) ?_
  rintro k' m' ⟨out, ready', st', f, cost⟩
  exact ⟨out, olv_levelLabels_iff ctx v j σd hsS, ready', st', f, cost⟩

#print axioms olvGather_spec
#print axioms olvCnt_le
#print axioms olvCnt_mono
#print axioms olvCnt_succ_pos
#print axioms olvCnt_lt_of_new
#print axioms olvSt_le
#print axioms olvPrev_le_iff
#print axioms olvScanBody_spec
#print axioms olvScan_spec
#print axioms olvKept_succ
#print axioms olvKept_length_le
#print axioms olvKept_getD_append
#print axioms olvKept_getD_last
#print axioms olvCompactKeep_spec
#print axioms olvCompactBody_spec
#print axioms olvCompact_spec
#print axioms olv_ord_lt
#print axioms olv_ord_inj
#print axioms olv_lab_rank
#print axioms olv_kb_mono
#print axioms olv_new_iff_rep
#print axioms olv_flag_ne_zero_iff
#print axioms olv_kept_map
#print axioms olv_kept_length
#print axioms olv_kept_getD
#print axioms olv_run_interval
#print axioms olv_run_const
#print axioms olv_flag_tables
#print axioms olv_flag_cells
#print axioms olv_flag_le
#print axioms olvCompact_classes_spec
#print axioms olvGather_finset_spec
#print axioms olvScan_stable_spec
#print axioms olv_eval_rem_ofNat
#print axioms olv_static_keeps
#print axioms olv_ready_keeps
#print axioms olvRowDecode_spec
#print axioms olvRowBody_spec
#print axioms olvRows_spec
#print axioms olvLevel_spec
#print axioms olvRow_eq_omViewRow
#print axioms olvLevelRowList_mem_iff
#print axioms olv_levelLabels_iff
#print axioms olvLevel_paper

end ImproveAudit
