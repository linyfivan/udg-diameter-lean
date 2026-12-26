module

public import Imp12OrderLevelRamAudit
public import Imp12OrderRamAudit
public import Imp12SamplerRamAudit
public import Imp13LayoutAudit
public import View74BuildAudit
public import LeafInitRamAudit
public import Cache74OwnAudit
public import Imp12BridgeAudit
import all RealRam

namespace ImproveAudit

open BaselineAudit UDG.Ram

@[expose] public def go31ModBody (C Mc : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 4))
  (.seq (wordOpCells .rem (C + 5) (C + 4) Mc)
  (.seq (storeWordDeref (C + 5) (C + 2) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 2) (C + 2) 1) (subConstCell C C 1)))))

@[expose] public def go31ModProgram (C Mc : ℕ) : Stmt := whileCell C (go31ModBody C Mc)

@[expose] public def go31ZeroBody (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 5))
  (.seq (storeWordDeref (C + 5) (C + 2) 0)
  (.seq (addConstCell (C + 2) (C + 2) 1) (subConstCell C C 1)))

@[expose] public def go31ZeroProgram (C : ℕ) : Stmt := whileCell C (go31ZeroBody C)

@[expose] public def go31DrawRowProgram (C Mc Dc : ℕ) : Stmt :=
  iteCell Dc (go31ZeroProgram C) (go31ModProgram C Mc)

public theorem go31Mod_spec {w C Mc src dst s M : ℕ} {u : ℕ → ℕ} {m : Mem w}
    (hMc : C + 6 ≤ Mc) (mcBelow : Mc < dst) (ctrlDst : C + 6 ≤ dst) (dstSrc : dst + s ≤ src)
    (fits : src + s < 2 ^ w) (hM : 0 < M) (mFit : M < 2 ^ w)
    (uFit : ∀ t, t < s → u t < 2 ^ w)
    (cntCell : Holds m C s) (srcCell : Holds m (C + 1) src) (dstCell : Holds m (C + 2) dst)
    (mCell : Holds m Mc M) (uCells : ∀ t, t < s → Holds m (src + t) (u t)) :
    MemSpec (go31ModProgram C Mc) m fun k m' ↦
      (∀ t, t < s → Holds m' (dst + t) (u t % M)) ∧
      Keeps (C + 6) dst (dst + s) m m' ∧ Same 0 C m m' ∧ k ≤ 43 * s + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 39)
    (fun i m' ↦ i ≤ s ∧ Holds m' C i ∧ Holds m' (C + 1) (src + (s - i)) ∧
      Holds m' (C + 2) (dst + (s - i)) ∧
      (∀ t, t < s - i → Holds m' (dst + t) (u t % M)) ∧
      Keeps (C + 6) dst (dst + s) m m' ∧ Same 0 C m m') (by omega) ?_ ?_ (N := s) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, done, f, same⟩
    have ti : s - (i + 1) < s := by omega
    have rd : m₁ (BitVec.ofNat w (src + (s - (i + 1)) + 0)) =
        some (.word (BitVec.ofNat w (u (s - (i + 1))))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inr (by omega))]
      exact uCells _ ti
    have rm : Holds m₁ Mc M := by
      rw [Holds, f.read (by omega) (by omega) (Or.inl (by omega))]; exact mCell
    unfold go31ModBody
    mstep derefWordCell_spec hs rd
    mstep wordOpCells_spec (r := BitVec.ofNat w (u (s - (i + 1)) % M)) (by cell_read)
      (by cell_read [rm]) (olv_eval_rem_ofNat (uFit _ ti) mFit hM)
    mstep storeWordDeref_spec (p := dst + (s - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · vr_val
    · vr_val
    · intro t ht
      by_cases htt : t = s - (i + 1)
      · subst htt; vr_read
      · have := done t (by omega)
        vr_read this
    · repeat (refine Keeps.update ?_ (by omega) (by omega))
      exact f
    · repeat (refine Same.update ?_ (by omega) (by omega))
      exact same
  · refine ⟨le_rfl, cntCell, by simpa using srcCell, by simpa using dstCell,
      fun t ht ↦ by omega, Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun t ht ↦ done t (by omega), f, same, by omega⟩

public theorem go31Zero_spec {w C dst s : ℕ} {m : Mem w}
    (ctrlDst : C + 6 ≤ dst) (fits : dst + s < 2 ^ w)
    (cntCell : Holds m C s) (dstCell : Holds m (C + 2) dst) :
    MemSpec (go31ZeroProgram C) m fun k m' ↦
      (∀ t, t < s → Holds m' (dst + t) 0) ∧
      Keeps (C + 6) dst (dst + s) m m' ∧ Same 0 C m m' ∧ k ≤ 26 * s + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 22)
    (fun i m' ↦ i ≤ s ∧ Holds m' C i ∧ Holds m' (C + 2) (dst + (s - i)) ∧
      (∀ t, t < s - i → Holds m' (dst + t) 0) ∧
      Keeps (C + 6) dst (dst + s) m m' ∧ Same 0 C m m') (by omega) ?_ ?_ (N := s) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hd, done, f, same⟩
    unfold go31ZeroBody
    mstep storeConstCell_spec (k := 0) (dst := C + 5)
    mstep storeWordDeref_spec (p := dst + (s - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, ?_, ?_, ?_, ?_⟩, by omega⟩
    · vr_val
    · intro t ht
      by_cases htt : t = s - (i + 1)
      · subst htt; vr_read
      · have := done t (by omega)
        vr_read this
    · repeat (refine Keeps.update ?_ (by omega) (by omega))
      exact f
    · repeat (refine Same.update ?_ (by omega) (by omega))
      exact same
  · refine ⟨le_rfl, cntCell, by simpa using dstCell, fun t ht ↦ by omega,
      Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, done, f, same⟩, hk⟩
    exact ⟨fun t ht ↦ done t (by omega), f, same, by omega⟩

public theorem go31DrawRow_spec {w C Mc Dc src dst s M rem : ℕ} {u : ℕ → ℕ} {m : Mem w}
    (hMc : C + 6 ≤ Mc) (mcBelow : Mc < dst) (hDc : Dc < 2 ^ w) (ctrlDst : C + 6 ≤ dst)
    (dstSrc : dst + s ≤ src) (fits : src + s < 2 ^ w) (hM : 0 < M) (mFit : M < 2 ^ w)
    (remFit : rem < 2 ^ w)
    (uFit : rem ≠ 0 → ∀ t, t < s → u t < 2 ^ w)
    (cntCell : Holds m C s) (srcCell : Holds m (C + 1) src) (dstCell : Holds m (C + 2) dst)
    (mCell : Holds m Mc M) (remCell : Holds m Dc rem)
    (uCells : rem ≠ 0 → ∀ t, t < s → Holds m (src + t) (u t)) :
    MemSpec (go31DrawRowProgram C Mc Dc) m fun k m' ↦
      (∀ t, t < s → Holds m' (dst + t) (if rem = 0 then 0 else u t % M)) ∧
      Keeps (C + 6) dst (dst + s) m m' ∧ Same 0 C m m' ∧ k ≤ 43 * s + 7 := by
  unfold go31DrawRowProgram
  by_cases h0 : rem = 0
  · subst h0
    refine MemSpec.iteCell_zero (by simpa using remCell) ?_ hDc
    refine MemSpec.mono (go31Zero_spec (by omega) (by omega) cntCell dstCell) ?_
    rintro k m' ⟨out, f, same, hk⟩
    exact ⟨fun t ht ↦ by simpa using out t ht, f, same, by omega⟩
  · refine MemSpec.iteCell_nonzero remCell (ofNat_word_ne_zero (Nat.pos_of_ne_zero h0) remFit)
      ?_ hDc
    refine MemSpec.mono (go31Mod_spec hMc mcBelow ctrlDst dstSrc fits hM mFit (uFit h0) cntCell
      srcCell dstCell mCell (uCells h0)) ?_
    rintro k m' ⟨out, f, same, hk⟩
    exact ⟨fun t ht ↦ by simpa [h0] using out t ht, f, same, by omega⟩

@[expose] public def go31Tape {D S N M : ℕ} (hM : 0 < M) (u : Fin D → Fin S → Fin N) :
    ℕ → Fin S → Fin M :=
  extTape (fun _ ↦ ⟨0, hM⟩) (fun i t ↦ omModFin hM (u i t))

public theorem go31_drawRow_val {D S N M : ℕ} (hM : 0 < M) (u : Fin D → Fin S → Fin N)
    (i t : ℕ) (ht : t < S) :
    olvDrawVal (go31Tape hM u i) t =
      if h : i < D then ((u ⟨i, h⟩ ⟨t, ht⟩ : ℕ) % M) else 0 := by
  unfold olvDrawVal go31Tape extTape
  by_cases hi : i < D <;> simp [hi, ht, omModFin]

@[expose] public def go31SortProgram (C Bc Kc : ℕ) : Stmt :=
  .seq (copyWordCell Kc C)
  (.seq (storeConstCell 0 (C + 1))
  (.seq (bumpCell (C + 2) Bc dir74N 3)
  (.seq (copyWordCell (C + 2) (C + 3))
  (.seq (bumpCell (C + 4) (C + 1) dir74Clog 2)
  (.seq (bumpCell (C + 5) Bc dir74N 4)
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (bumpCell (C + 6) Bc dir74N 5)
  (.seq (addConstCell (C + 6) (C + 6) 5)
  (.seq (bumpCell (C + 7) Bc dir74N 6)
  (.seq (addConstCell (C + 7) (C + 7) 8) (order74SortProgram C)))))))))))

public theorem go31_keysFit {n K κ i : ℕ} (hκ : κ < n) (hi : i < K) (hK : K ≤ n) :
    (κ * 0 + κ) * K + i < 2 ^ (2 * Nat.clog 2 (n + 2)) := by
  have hn : n < 2 ^ Nat.clog 2 (n + 2) := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) (n + 2)
    omega
  have h1 : (κ + 1) * K ≤ n * n := Nat.mul_le_mul (by omega) hK
  have h2 : n * n ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ Nat.clog 2 (n + 2) :=
    Nat.mul_le_mul hn.le hn.le
  rw [show 2 * Nat.clog 2 (n + 2) = Nat.clog 2 (n + 2) + Nat.clog 2 (n + 2) by omega, pow_add,
    Nat.mul_zero, Nat.zero_add]
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

set_option maxHeartbeats 2000000 in

public theorem go31Sort_spec {w C Bc Kc B K n ℓ : ℕ} {g : ℕ → ℕ} {m : Mem w}
    (hC : C + 14 ≤ Bc) (hCK : C + 14 ≤ Kc) (bcLow : Bc < 193) (kcLow : Kc < 193)
    (cLow : C + 14 ≤ 193) (ctrlB : C + 14 ≤ B) (hK : K ≤ n)
    (fits : B + 9 * n + 8 < 2 ^ w) (big : 256 ≤ 2 ^ w) (digits : 2 * ℓ ≤ w) (hℓ : ℓ = Nat.clog 2 (n + 2))
    (gLt : ∀ j, j < K → g j < n)
    (bCell : Holds m Bc B) (kCell : Holds m Kc K) (nCell : Holds m dir74N n)
    (lCell : Holds m dir74Clog ℓ) (keyCells : ∀ j, j < K → Holds m (B + 3 * n + j) (g j)) :
    MemSpec (go31SortProgram C Bc Kc) m fun k m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ g i * 0 + g i) K ord ∧
        (∀ t, t < K → Holds m' (B + 6 * n + 8 + t) (ord.getD t 0)) ∧
        (∀ t, t < K → Holds m' (B + 6 * n + 8 + 2 * K + t)
          (olvKb (fun i ↦ g i * 0 + g i) ord t)) ∧
        Keeps (C + 14) (B + 4 * n) (B + 9 * n + 8) m m' ∧ Same 0 C m m' ∧
        k ≤ (20 * K + 23) * (2 * ℓ) + 186 * K + 130 := by
  have hN : dir74N = 193 := rfl
  have hL : dir74Clog = 194 := rfl
  rw [hN] at nCell
  rw [hL] at lCell
  unfold go31SortProgram
  rw [hN, hL]
  mstep copyWordCell_spec (by vr_read kCell)
  mstep storeConstCell_spec (k := 0) (dst := C + 1)
  mstep bumpCell_spec (mult := 3) (by vr_read bCell) (by vr_read nCell)
  mstep copyWordCell_spec (by vr_read)
  mstep bumpCell_spec (mult := 2) (a := 0) (by vr_read) (by vr_read lCell)
  mstep bumpCell_spec (mult := 4) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 4 * n) (k := 1) (by vr_read)
  mstep bumpCell_spec (mult := 5) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 5 * n) (k := 5) (by vr_read)
  mstep bumpCell_spec (mult := 6) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 6 * n) (k := 8) (by vr_read)
  refine MemSpec.mono (order74Sort_spec (C := C) (k := K) (s := 0) (A := B + 3 * n)
    (B := B + 3 * n) (R := 0 + 2 * ℓ) (a := B + 4 * n + 1) (b := B + 5 * n + 5)
    (out := B + 6 * n + 8) (hi := g) (lo := g)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun i hi ↦ by rw [Nat.zero_add, hℓ]; exact go31_keysFit (gLt i hi) hi hK)
    (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read)
    (by vr_read)
    (fun i hi ↦ by vr_read (keyCells i hi)) (fun i hi ↦ by vr_read (keyCells i hi))) ?_
  rintro k m' ⟨ord, sorted, outs, same, frame, cost⟩
  rw [Nat.zero_add] at cost
  have hl := sorted.length
  refine ⟨ord, sorted, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_, by omega⟩
  · have := (outs t (by omega)).1
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact this
  · have := (outs t (by omega)).2.2
    unfold olvKb
    rw [List.getD_eq_getElem _ _ (by omega), show B + 6 * n + 8 + 2 * K + t =
      B + 6 * n + 8 + 2 * K + t by rfl]
    exact this
  · intro i fi ci wi
    by_cases hlow : i < C + 14
    · exact absurd ci (by omega)
    · rw [frame i fi (by omega) (by omega) (by omega)]
      simp (disch := omega) only [cellUpdate_other]
  · intro i fi li ui
    rw [same.read fi li (by omega)]
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def go31W (n : ℕ) : ℕ := 12 * n + 16

@[expose] public def go31GatherPhase : Stmt :=
  .seq (copyWordCell 161 128)
  (.seq (copyWordCell 160 129)
  (.seq (bumpCell 130 160 dir74N 3)
  (.seq (copyWordCell 168 131) (olvGatherProgram 128))))

@[expose] public def go31ScanPhase : Stmt :=
  .seq (copyWordCell 161 128)
  (.seq (bumpCell 130 160 dir74N 6)
  (.seq (addConstCell 130 130 8)
  (.seq (bumpCell 131 130 161 2)
  (.seq (bumpCell 132 160 dir74N 9)
  (.seq (addConstCell 132 132 8)
  (.seq (bumpCell 133 160 dir74N 10)
  (.seq (addConstCell 133 133 8)
  (.seq (bumpCell 134 160 dir74N 11)
  (.seq (addConstCell 134 134 9) (olvScanProgram 128))))))))))

@[expose] public def go31CompactPhase : Stmt :=
  .seq (copyWordCell 161 128)
  (.seq (bumpCell 130 160 dir74N 9)
  (.seq (addConstCell 130 130 8)
  (.seq (copyWordCell 160 131)
  (.seq (bumpCell 132 160 dir74N 10)
  (.seq (addConstCell 132 132 8)
  (.seq (bumpCell 133 160 dir74N 11)
  (.seq (addConstCell 133 133 9)
  (.seq (bumpCell 134 160 164 1)
  (.seq (bumpCell 135 134 dir74N 1)
  (.seq (bumpCell 136 134 dir74N 2)
  (.seq (olvCompactProgram 128) (copyWordCell 137 169))))))))))))

@[expose] public def go31TailProgram : Stmt :=
  .seq go31GatherPhase (.seq (go31SortProgram 128 160 161) (.seq go31ScanPhase go31CompactPhase))

public theorem go31_holds_keeps {w c lo hi a v : ℕ} {m m' : Mem w} (h : Holds m a v)
    (k : Keeps c lo hi m m') (fa : a < 2 ^ w) (ca : c ≤ a) (wa : a < lo ∨ hi ≤ a) :
    Holds m' a v := (k.read fa ca wa).trans h

public theorem go31_holds_frame {w a v : ℕ} {W : ℕ → Prop} {m m' : Mem w} (h : Holds m a v)
    (f : FrameOn W m m') (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a v := (f.read fa wa).trans h

public theorem go31_frame_of_keeps {w C c lo hi : ℕ} {m m' : Mem w} (k : Keeps c lo hi m m')
    (s : Same 0 C m m') : FrameOn (fun i ↦ (C ≤ i ∧ i < c) ∨ (lo ≤ i ∧ i < hi)) m m' := by
  intro i fi wi
  by_cases h : i < C
  · exact s.read fi (Nat.zero_le _) h
  · exact k.read fi (by omega) (by omega)

set_option maxHeartbeats 2000000 in

public theorem go31Gather_phase {n w B L : ℕ} {Y : Finset (Fin n)} {x0 : Fin n}
    {lab : Fin n → ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (bLo : 256 ≤ B) (lLo : 256 ≤ L) (lBelow : L + n ≤ B + 3 * n) (hK : Y.card ≤ n)
    (fits : B + 4 * n < 2 ^ w)
    (bCell : Holds m 160 B) (kCell : Holds m 161 Y.card) (lCell : Holds m 168 L)
    (nCell : Holds m dir74N n)
    (idsCells : ∀ p, p < Y.card → Holds m (B + p) ((Y.sort (· ≤ ·)).getD p x0 : ℕ))
    (labCells : ∀ x : Fin n, Holds m (L + x) (lab x)) :
    MemSpec go31GatherPhase m fun k m' ↦
      (∀ j, j < Y.card → Holds m' (B + 3 * n + j) (lab ((Y.sort (· ≤ ·)).getD j x0))) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 135) ∨ (B + 3 * n ≤ i ∧ i < B + 4 * n)) m m' ∧
      k ≤ 51 * Y.card + 32 := by
  have hN : dir74N = 193 := rfl
  rw [hN] at nCell
  unfold go31GatherPhase
  rw [hN]
  mstep copyWordCell_spec (by vr_read kCell)
  mstep copyWordCell_spec (by vr_read bCell)
  mstep bumpCell_spec (mult := 3) (by vr_read bCell) (by vr_read nCell)
  mstep copyWordCell_spec (by vr_read lCell)
  refine MemSpec.mono (olvGather_finset_spec (C := 128) (A := B) (H := B + 3 * n) (L := L)
    (Y := Y) (x0 := x0) (lab := lab) (by omega) (by omega) (by omega) lBelow (by omega)
    (by vr_read) (by vr_read) (by vr_read) (by vr_read)
    (fun j hj ↦ by vr_read (idsCells j hj)) (fun x ↦ by vr_read (labCells x))) ?_
  rintro k m' ⟨outs, keep, same, cost⟩
  refine ⟨outs, ?_, by omega⟩
  have f := go31_frame_of_keeps keep same
  intro i fi wi
  rw [f i fi (by omega)]
  simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 2000000 in

public theorem go31Scan_phase {n w B : ℕ} {Y : Finset (Fin n)} {key : ℕ → ℕ} {ord : List ℕ}
    {m : Mem w} (big : 256 ≤ 2 ^ w) (bLo : 256 ≤ B) (hK : Y.card ≤ n)
    (fits : B + 12 * n + 10 < 2 ^ w) (hord : IsStableOrder key Y.card ord)
    (keysLt : ∀ t, t < Y.card → olvKb key ord t < n)
    (bCell : Holds m 160 B) (kCell : Holds m 161 Y.card) (nCell : Holds m dir74N n)
    (ordCells : ∀ t, t < Y.card → Holds m (B + 6 * n + 8 + t) (ord.getD t 0))
    (kbCells : ∀ t, t < Y.card → Holds m (B + 6 * n + 8 + 2 * Y.card + t) (olvKb key ord t)) :
    MemSpec go31ScanPhase m fun k m' ↦
      (∀ u, u < Y.card → Holds m' (B + 9 * n + 8 + ord.getD u 0)
        (if olvNew (olvKb key ord) u then olvCnt (olvKb key ord) (u + 1) else 0)) ∧
      (∀ u, u < Y.card → (u + 1 = Y.card ∨ olvNew (olvKb key ord) (u + 1) = true) →
        Holds m' (B + 10 * n + 8 + olvCnt (olvKb key ord) (u + 1))
          (olvSt (olvKb key ord) (u + 1)) ∧
        Holds m' (B + 11 * n + 9 + olvCnt (olvKb key ord) (u + 1))
          (u + 1 - olvSt (olvKb key ord) (u + 1))) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 144) ∨ (B + 9 * n + 8 ≤ i ∧ i < B + 12 * n + 10)) m m' ∧
      k ≤ 154 * Y.card + 116 := by
  have hN : dir74N = 193 := rfl
  rw [hN] at nCell
  unfold go31ScanPhase
  rw [hN]
  mstep copyWordCell_spec (by vr_read kCell)
  mstep bumpCell_spec (mult := 6) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 6 * n) (k := 8) (by vr_read)
  mstep bumpCell_spec (mult := 2) (a := B + 6 * n + 8) (by vr_read) (by vr_read kCell)
  mstep bumpCell_spec (mult := 9) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 9 * n) (k := 8) (by vr_read)
  mstep bumpCell_spec (mult := 10) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 10 * n) (k := 8) (by vr_read)
  mstep bumpCell_spec (mult := 11) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 11 * n) (k := 9) (by vr_read)
  have hl := hord.length
  refine MemSpec.mono (olvScan_stable_spec (C := 128) (O := B + 6 * n + 8)
    (KB := B + 6 * n + 8 + 2 * Y.card) (F := B + 9 * n + 8) (CS := B + 10 * n + 8)
    (CL := B + 11 * n + 9) hord (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun t ht ↦ by have := keysLt t ht; omega)
    (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read)
    (fun t ht ↦ by vr_read (ordCells t ht)) (fun t ht ↦ by vr_read (kbCells t ht))) ?_
  rintro k m' ⟨flags, cls, -, keep, same, cost⟩
  refine ⟨flags, cls, ?_, by omega⟩
  have f := go31_frame_of_keeps keep same
  intro i fi wi
  rw [f i fi (by omega)]
  simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 4000000 in

public theorem go31Compact_phase {n w B : ℕ} {Y : Finset (Fin n)} {x0 : Fin n}
    {lab : Fin n → ℕ} {key : ℕ → ℕ} {ord : List ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (bLo : 256 ≤ B) (hK : Y.card ≤ n) (fits : B + go31W n + 3 * n < 2 ^ w)
    (hkey : ∀ j < Y.card, key j = lab ((Y.sort (· ≤ ·)).getD j x0))
    (hord : IsStableOrder key Y.card ord)
    (bCell : Holds m 160 B) (kCell : Holds m 161 Y.card) (wCell : Holds m 164 (go31W n))
    (nCell : Holds m dir74N n)
    (flags : ∀ u, u < Y.card → Holds m (B + 9 * n + 8 + ord.getD u 0)
      (if olvNew (olvKb key ord) u then olvCnt (olvKb key ord) (u + 1) else 0))
    (cls : ∀ u, u < Y.card → (u + 1 = Y.card ∨ olvNew (olvKb key ord) (u + 1) = true) →
      Holds m (B + 10 * n + 8 + olvCnt (olvKb key ord) (u + 1)) (olvSt (olvKb key ord) (u + 1)) ∧
      Holds m (B + 11 * n + 9 + olvCnt (olvKb key ord) (u + 1))
        (u + 1 - olvSt (olvKb key ord) (u + 1)))
    (idsCells : ∀ p, p < Y.card → Holds m (B + p) ((Y.sort (· ≤ ·)).getD p x0 : ℕ)) :
    MemSpec go31CompactPhase m fun k m' ↦
      (∀ q, q < (repsK (omChoices x0) lab Y).card →
        Holds m' (B + go31W n + q) (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0 : ℕ) ∧
        Holds m' (B + go31W n + n + q) (omStart lab (omRank x0 Y ord)
          (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0)) ∧
        Holds m' (B + go31W n + 2 * n + q)
          (blockK lab Y (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0)).card) ∧
      Holds m' 169 (repsK (omChoices x0) lab Y).card ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 141) ∨ i = 169 ∨
        (B + go31W n ≤ i ∧ i < B + go31W n + 3 * n)) m m' ∧
      k ≤ 130 * Y.card + 115 := by
  have hN : dir74N = 193 := rfl
  have hW : go31W n = 12 * n + 16 := rfl
  rw [hN] at nCell
  unfold go31CompactPhase
  rw [hN]
  have hr := card_repsK_le (omChoices x0) lab Y
  mstep copyWordCell_spec (by vr_read kCell)
  mstep bumpCell_spec (mult := 9) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 9 * n) (k := 8) (by vr_read)
  mstep copyWordCell_spec (by vr_read bCell)
  mstep bumpCell_spec (mult := 10) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 10 * n) (k := 8) (by vr_read)
  mstep bumpCell_spec (mult := 11) (by vr_read bCell) (by vr_read nCell)
  mstep addConstCell_spec (a := B + 11 * n) (k := 9) (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read bCell) (by vr_read wCell)
  mstep bumpCell_spec (mult := 1) (a := B + 1 * go31W n) (by vr_read) (by vr_read nCell)
  mstep bumpCell_spec (mult := 2) (a := B + 1 * go31W n) (by vr_read) (by vr_read nCell)
  have hlab : ∀ x, x ∈ Y → True := fun _ _ ↦ trivial
  have hcard : (Finset.image lab Y).card ≤ Y.card := Finset.card_image_le
  refine MemSpec.bind (olvCompact_classes_spec (C := 128) (F := B + 9 * n + 8) (A := B)
    (CS := B + 10 * n + 8) (CL := B + 11 * n + 9) (N := B + 1 * go31W n)
    (BS := B + 1 * go31W n + 1 * n) (BL := B + 1 * go31W n + 2 * n) hkey hord
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
    (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read) (by vr_read)
    (by vr_read)
    (fun u hu ↦ by have := olv_ord_lt hord hu; vr_read (flags u hu))
    (fun u hu h ↦ by
      have := olvCnt_le (olvKb key ord) (u + 1)
      exact ⟨by vr_read (cls u hu h).1, by vr_read (cls u hu h).2⟩)
    (fun p hp ↦ by vr_read (idsCells p hp))) ?_
  rintro k m₁ ⟨outs, cnt, keep, same, cost⟩
  refine MemSpec.mono (copyWordCell_spec (src := 137) (dst := 169) cnt (by omega) (by omega)) ?_
  rintro k' m' ⟨rfl, rfl⟩
  simp only [Nat.one_mul] at outs
  refine ⟨fun q hq ↦ ?_, by vr_read, ?_, by omega⟩
  · obtain ⟨o1, o2, o3⟩ := outs q hq
    have hq' : q < Y.card := by omega
    refine ⟨by vr_read o1, by vr_read o2, by vr_read o3⟩
  · have f := go31_frame_of_keeps keep same
    intro i fi wi
    rw [cellUpdate_other _ _ fi (by omega) (by omega), f i fi (by omega)]
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def go31Key {n : ℕ} (Y : Finset (Fin n)) (x0 : Fin n) (lab : Fin n → ℕ)
    (j : ℕ) : ℕ :=
  lab ((Y.sort (· ≤ ·)).getD j x0) * 0 + lab ((Y.sort (· ≤ ·)).getD j x0)

@[expose] public def go31TailCost (n K : ℕ) : ℕ :=
  (20 * K + 23) * (2 * Nat.clog 2 (n + 2)) + 521 * K + 393

public theorem go31Key_eq {n : ℕ} (Y : Finset (Fin n)) (x0 : Fin n) (lab : Fin n → ℕ)
    (j : ℕ) : go31Key Y x0 lab j = lab ((Y.sort (· ≤ ·)).getD j x0) := by
  simp [go31Key]

set_option maxHeartbeats 4000000 in

public theorem go31Tail_spec {n w B L : ℕ} {Y : Finset (Fin n)} {x0 : Fin n}
    {lab : Fin n → ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (bLo : 256 ≤ B) (lLo : 256 ≤ L) (lBelow : L + n ≤ B + 3 * n) (hK : Y.card ≤ n)
    (fits : B + go31W n + 3 * n < 2 ^ w) (digits : 2 * Nat.clog 2 (n + 2) ≤ w)
    (labLt : ∀ x, lab x < n)
    (bCell : Holds m 160 B) (kCell : Holds m 161 Y.card) (wCell : Holds m 164 (go31W n))
    (lCell : Holds m 168 L) (nCell : Holds m dir74N n)
    (cCell : Holds m dir74Clog (Nat.clog 2 (n + 2)))
    (idsCells : ∀ p, p < Y.card → Holds m (B + p) ((Y.sort (· ≤ ·)).getD p x0 : ℕ))
    (labCells : ∀ x : Fin n, Holds m (L + x) (lab x)) :
    MemSpec go31TailProgram m fun k m' ↦
      ∃ ord : List ℕ, IsStableOrder (go31Key Y x0 lab) Y.card ord ∧
        (∀ t, t < Y.card → Holds m' (B + 6 * n + 8 + t) (ord.getD t 0)) ∧
        (∀ q, q < (repsK (omChoices x0) lab Y).card →
          Holds m' (B + go31W n + q)
            (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0 : ℕ) ∧
          Holds m' (B + go31W n + n + q) (omStart lab (omRank x0 Y ord)
            (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0)) ∧
          Holds m' (B + go31W n + 2 * n + q)
            (blockK lab Y (((repsK (omChoices x0) lab Y).sort (· ≤ ·)).getD q x0)).card) ∧
        Holds m' 169 (repsK (omChoices x0) lab Y).card ∧
        FrameOn (fun i ↦ (128 ≤ i ∧ i < 160) ∨ i = 169 ∨
          (B + 3 * n ≤ i ∧ i < B + go31W n + 3 * n)) m m' ∧
        k ≤ go31TailCost n Y.card := by
  have hW : go31W n = 12 * n + 16 := rfl
  have hN : dir74N = 193 := rfl
  have hL : dir74Clog = 194 := rfl
  unfold go31TailProgram
  refine MemSpec.bind (go31Gather_phase (x0 := x0) (lab := lab) big bLo lLo lBelow hK
    (by omega) bCell kCell lCell nCell idsCells labCells) ?_
  rintro k₁ m₁ ⟨keys, f₁, c₁⟩
  have r₁ : ∀ a, a < 2 ^ w → (a < 128 ∨ (135 ≤ a ∧ a < B + 3 * n) ∨ B + 4 * n ≤ a) →
      m₁ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := fun a fa ha ↦ f₁.read fa (by omega)
  refine MemSpec.bind (go31Sort_spec (C := 128) (Bc := 160) (Kc := 161) (B := B) (K := Y.card)
    (n := n) (ℓ := Nat.clog 2 (n + 2)) (g := fun j ↦ lab ((Y.sort (· ≤ ·)).getD j x0))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hK (by omega) big digits rfl
    (fun j _ ↦ labLt _)
    (by rw [Holds, r₁ 160 (by omega) (by omega)]; exact bCell)
    (by rw [Holds, r₁ 161 (by omega) (by omega)]; exact kCell)
    (by rw [hN, Holds, r₁ 193 (by omega) (by omega)]; rw [hN] at nCell; exact nCell)
    (by rw [hL, Holds, r₁ 194 (by omega) (by omega)]; rw [hL] at cCell; exact cCell)
    (fun j hj ↦ keys j hj)) ?_
  rintro k₂ m₂ ⟨ord, sorted, ordCells, kbCells, keep₂, same₂, c₂⟩
  have f₂ := go31_frame_of_keeps keep₂ same₂
  have r₂ : ∀ a, a < 2 ^ w → (a < 128 ∨ (142 ≤ a ∧ a < B + 4 * n) ∨ B + 9 * n + 8 ≤ a) →
      m₂ (BitVec.ofNat w a) = m₁ (BitVec.ofNat w a) := fun a fa ha ↦ f₂.read fa (by omega)
  have hkey : ∀ j < Y.card, go31Key Y x0 lab j = lab ((Y.sort (· ≤ ·)).getD j x0) :=
    fun j _ ↦ go31Key_eq Y x0 lab j
  have hl := sorted.length
  refine MemSpec.bind (go31Scan_phase (key := go31Key Y x0 lab) (ord := ord) big bLo hK
    (by omega) sorted
    (fun t ht ↦ by
      unfold olvKb
      rw [go31Key_eq]
      exact labLt _)
    (by rw [Holds, r₂ 160 (by omega) (by omega), r₁ 160 (by omega) (by omega)]; exact bCell)
    (by rw [Holds, r₂ 161 (by omega) (by omega), r₁ 161 (by omega) (by omega)]; exact kCell)
    (by rw [hN] at nCell ⊢; rw [Holds, r₂ 193 (by omega) (by omega),
      r₁ 193 (by omega) (by omega)]; exact nCell)
    ordCells kbCells) ?_
  rintro k₃ m₃ ⟨flags, cls, f₃, c₃⟩
  have r₃ : ∀ a, a < 2 ^ w → (a < 128 ∨ (144 ≤ a ∧ a < B + 9 * n + 8) ∨ B + 12 * n + 10 ≤ a) →
      m₃ (BitVec.ofNat w a) = m₂ (BitVec.ofNat w a) := fun a fa ha ↦ f₃.read fa (by omega)
  have rd : ∀ a, a < 2 ^ w → (160 ≤ a ∧ a < 256) → m₃ (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a fa ha ↦ by
      rw [r₃ a fa (by omega), r₂ a fa (by omega), r₁ a fa (by omega)]
  refine MemSpec.mono (go31Compact_phase (x0 := x0) (lab := lab) (key := go31Key Y x0 lab)
    (ord := ord) big bLo hK fits hkey sorted
    (by rw [Holds, rd 160 (by omega) (by omega)]; exact bCell)
    (by rw [Holds, rd 161 (by omega) (by omega)]; exact kCell)
    (by rw [Holds, rd 164 (by omega) (by omega)]; exact wCell)
    (by rw [hN] at nCell ⊢; rw [Holds, rd 193 (by omega) (by omega)]; exact nCell)
    flags cls
    (fun p hp ↦ by
      rw [Holds, r₃ _ (by omega) (by omega), r₂ _ (by omega) (by omega),
        r₁ _ (by omega) (by omega)]
      exact idsCells p hp)) ?_
  rintro k₄ m₄ ⟨outs, cnt, f₄, c₄⟩
  refine ⟨ord, sorted, fun t ht ↦ ?_, outs, cnt, ?_, ?_⟩
  · rw [Holds, f₄.read (by omega) (by omega), r₃ _ (by omega) (by omega)]
    exact ordCells t ht
  · refine ((((f₁.mono fun i h ↦ by omega).trans (f₂.mono fun i h ↦ by omega)).trans
      (f₃.mono fun i h ↦ by omega)).trans (f₄.mono fun i h ↦ by omega))
  · unfold go31TailCost
    omega

set_option maxHeartbeats 2000000 in

public theorem go31Level_spec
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
      FrameOn (fun j ↦ j < E + 13 ∨ (256 ≤ j ∧ j < seg n) ∨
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

set_option maxHeartbeats 1000000 in

public theorem go31Level_paper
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
      FrameOn (fun i ↦ i < E + 13 ∨ (256 ≤ i ∧ i < seg n) ∨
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
  refine MemSpec.mono (go31Level_spec (par := olvViewPar ctx.σ v) (d := olvDrawVal σd) hbfs st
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

@[expose] public def go31ShrinkPhase : Stmt :=
  .seq (copyWordCell 161 128) (.seq (storeConstCell 50 129) (.seq (storeConstCell 8 130)
  (.seq (ordShrinkProgram 128) (copyWordCell 136 167))))

@[expose] public def go31DrawPhase : Stmt :=
  .seq (copyWordCell 167 128) (.seq (copyWordCell 162 129)
  (.seq (addConstCell 130 (dir74Base .rows) 256) (go31DrawRowProgram 128 172 163)))

set_option maxHeartbeats 1000000 in
public theorem go31Shrink_phase {n K : ℕ} {m : Mem (wordWidth 96 n)} (hK : K ≤ n)
    (kCell : Holds m 161 K) :
    MemSpec go31ShrinkPhase m fun k m' ↦ Holds m' 167 (shrinkS 25 8 K) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 137) ∨ i = 167) m m' ∧
      k ≤ 170 * (shrinkS 25 8 K + 2) + 19 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  unfold go31ShrinkPhase
  mstep copyWordCell_spec (by vr_read kCell)
  mstep storeConstCell_spec (k := 50) (dst := 129)
  mstep storeConstCell_spec (k := 8) (dst := 130)
  refine MemSpec.bind (ordShrinkProgram_spec_word (C := 128) (K := K) (by omega) hK
    (by vr_read) (by vr_read) (by vr_read)) ?_
  rintro k₁ m₁ ⟨-, h8, keep, c₁⟩
  refine MemSpec.mono (copyWordCell_spec (src := 136) (dst := 167) h8) ?_
  rintro k m' ⟨rfl, rfl⟩
  refine ⟨by vr_read, ?_, by omega⟩
  intro i fi wi
  rw [cellUpdate_other _ _ fi (by omega) (by omega), keep.read fi (Nat.zero_le _) (by omega)]
  simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 1000000 in
public theorem go31Draw_phase {n s DRp rem M Rw : ℕ} {u : ℕ → ℕ} {m : Mem (wordWidth 96 n)}
    (rwLo : 256 ≤ Rw) (dstSrc : Rw + 256 + s ≤ DRp) (fits : DRp + s < 2 ^ wordWidth 96 n)
    (hM : 0 < M) (mFit : M < 2 ^ wordWidth 96 n) (remFit : rem < 2 ^ wordWidth 96 n)
    (uFit : rem ≠ 0 → ∀ t, t < s → u t < 2 ^ wordWidth 96 n)
    (sCell : Holds m 167 s) (pCell : Holds m 162 DRp) (remCell : Holds m 163 rem)
    (mCell : Holds m 172 M) (rwCell : Holds m (dir74Base .rows) Rw)
    (uCells : rem ≠ 0 → ∀ t, t < s → Holds m (DRp + t) (u t)) :
    MemSpec go31DrawPhase m fun k m' ↦
      (∀ t, t < s → Holds m' (Rw + 256 + t) (if rem = 0 then 0 else u t % M)) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 134) ∨ (Rw + 256 ≤ i ∧ i < Rw + 256 + s)) m m' ∧
      k ≤ 43 * s + 21 := by
  have hR : dir74Base .rows = 230 := rfl
  rw [hR] at rwCell
  unfold go31DrawPhase
  rw [hR]
  mstep copyWordCell_spec (by vr_read sCell)
  mstep copyWordCell_spec (by vr_read pCell)
  mstep addConstCell_spec (a := Rw) (k := 256) (by vr_read rwCell)
  refine MemSpec.mono (go31DrawRow_spec (C := 128) (Mc := 172) (Dc := 163) (src := DRp)
    (dst := Rw + 256) (s := s) (M := M) (rem := rem) (u := u) (by omega) (by omega) (by omega)
    (by omega) dstSrc fits hM mFit remFit uFit (by vr_read) (by vr_read) (by vr_read)
    (by vr_read mCell) (by vr_read remCell)
    (fun h t ht ↦ by vr_read (uCells h t ht))) ?_
  rintro k m' ⟨out, keep, same, c⟩
  refine ⟨out, ?_, by omega⟩
  have f := go31_frame_of_keeps keep same
  intro i fi wi
  rw [f i fi (by omega)]
  simp (disch := omega) only [cellUpdate_other]

public theorem go31_static_of_frame {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : Static74 m ctx L)
    (f : FrameOn (fun i ↦ i < 192 ∨ regionBase n .labels ≤ i) m m') : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have fits := static74_fits n
  refine h.of_keeps_above (c := 192) (lo := regionBase n .labels) (hi := 2 ^ wordWidth 96 n)
    (by omega) (fun i fi ci wi ↦ f.read fi (by omega)) (by unfold low74Dir; omega) (by omega)

public theorem go31_ready_of_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {n : ℕ} {ctx : Section74Context n}
    {m m' : Mem (wordWidth 96 n)} (r : Ready n ctx m)
    (f : FrameOn (fun i ↦ i < 192 ∨ regionBase n .labels ≤ i) m m') : Ready n ctx m' := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  exact olv_ready_keeps hbfs r (c := 192) (lo := regionBase n .labels)
    (hi := 2 ^ wordWidth 96 n) (le_refl _) (by omega) (fun i fi ci wi ↦ f.read fi (by omega))

@[expose] public def go31RowsSetup : Stmt :=
  .seq (addConstCell 128 (dir74Base .rows) 2)
  (.seq (bumpCell 129 (dir74Base .rows) dir74N 2)
  (.seq (addConstCell 129 129 256)
  (.seq (copyWordCell 175 130)
  (.seq (copyWordCell 167 134)
  (.seq (addConstCell 135 (dir74Base .rows) 256)
  (.seq (storeConstCell 0 137)
  (.seq (bumpCell 147 137 dir74N 2)
  (.seq (bumpCell 148 (dir74Base .labels) dir74N 3)
  (.seq (copyWordCell dir74N 149)
  (.seq (copyWordCell (dir74Base .labels) 150)
  (.seq (bumpCell 151 (dir74Base .labels) dir74N 2)
  (.seq (bumpCell 152 (dir74Base .labels) dir74N 1)
  (.seq (storeConstCell 1 153)
  (.seq (copyWordCell (dir74Base .rows) 154)
  (.seq (bumpCell 155 135 dir74N 1)
  (.seq (storeWordDeref 129 (dir74Base .rows) 0)
  (storeWordDeref 134 (dir74Base .rows) 1)))))))))))))))))

@[expose] public def go31RowsPhase (bfs : Stmt) : Stmt :=
  .seq go31RowsSetup (olvLevelProgram bfs 128 147)

public theorem go31_posWords_fin {w n base : ℕ} {f : Fin n → ℕ} {m : Mem w}
    (h : PositionWords base ((List.finRange n).map f) m) (x : Fin n) :
    Holds m (base + x) (f x) := by
  have hx : (x : ℕ) < ((List.finRange n).map f).length := by simp
  have := h x hx
  simpa using this

@[expose] public noncomputable def go31LevelLab {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) {S : ℕ} (σd : Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (s : ℕ) (x : Fin n) : ℕ :=
  refineMembershipRows (fun _ ↦ 0) (olvLevelRowList ctx v j σd s) x

set_option maxHeartbeats 2000000 in
public theorem go31RowsSetup_spec {n s dep Rw Lb : ℕ} {m : Mem (wordWidth 96 n)}
    (rwLo : 256 ≤ Rw) (fits : Rw + 256 + 2 * n < 2 ^ wordWidth 96 n)
    (lbFit : Lb + 3 * n < 2 ^ wordWidth 96 n)
    (sCell : Holds m 167 s) (dCell : Holds m 175 dep) (nCell : Holds m dir74N n)
    (rwCell : Holds m (dir74Base .rows) Rw) (lbCell : Holds m (dir74Base .labels) Lb) :
    MemSpec go31RowsSetup m fun k m' ↦
      Holds m' 128 (Rw + 2) ∧ Holds m' 129 (Rw + 2 * n + 256) ∧ Holds m' 130 dep ∧
      Holds m' 134 s ∧ Holds m' 135 (Rw + 256) ∧ Holds m' 137 0 ∧ Holds m' 147 (2 * n) ∧
      Holds m' 148 (Lb + 3 * n) ∧ Holds m' 149 n ∧ Holds m' 150 Lb ∧
      Holds m' 151 (Lb + 2 * n) ∧ Holds m' 152 (Lb + n) ∧ Holds m' 153 1 ∧
      Holds m' 154 Rw ∧ Holds m' 155 (Rw + 256 + n) ∧ Holds m' Rw (Rw + 2 * n + 256) ∧
      Holds m' (Rw + 1) s ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 160) ∨ (Rw ≤ i ∧ i < Rw + 2)) m m' ∧ k = 111 := by
  have hN : dir74N = 193 := rfl
  have hR : dir74Base .rows = 230 := rfl
  have hLb : dir74Base .labels = 229 := rfl
  rw [hR] at rwCell
  rw [hLb] at lbCell
  rw [hN] at nCell
  unfold go31RowsSetup
  rw [hR, hLb, hN]
  mstep addConstCell_spec (a := Rw) (k := 2) (by vr_read rwCell)
  mstep bumpCell_spec (mult := 2) (by vr_read rwCell) (by vr_read nCell)
  mstep addConstCell_spec (a := Rw + 2 * n) (k := 256) (by vr_read)
  mstep copyWordCell_spec (by vr_read dCell)
  mstep copyWordCell_spec (by vr_read sCell)
  mstep addConstCell_spec (a := Rw) (k := 256) (by vr_read rwCell)
  mstep storeConstCell_spec (k := 0) (dst := 137)
  mstep bumpCell_spec (mult := 2) (a := 0) (by vr_read) (by vr_read nCell)
  mstep bumpCell_spec (mult := 3) (by vr_read lbCell) (by vr_read nCell)
  mstep copyWordCell_spec (by vr_read nCell)
  mstep copyWordCell_spec (by vr_read lbCell)
  mstep bumpCell_spec (mult := 2) (by vr_read lbCell) (by vr_read nCell)
  mstep bumpCell_spec (mult := 1) (by vr_read lbCell) (by vr_read nCell)
  mstep storeConstCell_spec (k := 1) (dst := 153)
  mstep copyWordCell_spec (by vr_read rwCell)
  mstep bumpCell_spec (mult := 1) (a := Rw + 256) (by vr_read) (by vr_read nCell)
  mstep storeWordDeref_spec (p := Rw) (off := 0) (by vr_read) (by vr_read rwCell)
  mlast storeWordDeref_spec (p := Rw) (off := 1) (by vr_read) (by vr_read rwCell)
  refine ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_val,
    by vr_read, by vr_read, by vr_read, by vr_read, by vr_val, by vr_read, by vr_read, by vr_val,
    by vr_read, by vr_read, by vr_frame, rfl⟩

set_option maxHeartbeats 4000000 in

public theorem go31Rows_phase
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {s S : ℕ} (j : ℕ) (v : RoundPathView)
    (σd : Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (hsS : s ≤ S) (hsn : s ≤ n)
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (sCell : Holds m 167 s) (dCell : Holds m 175 (ctx.E - 4 * ctx.Δ + j))
    (dCells : ∀ t, t < s → Holds m (regionBase n .rows + 256 + t) (olvDrawVal σd t))
    (parCells : ∀ si, si < (omViewSlots ctx.σ v).length →
      m (BitVec.ofNat _ (regionBase n .rows + 2 + 3 * si)) =
        some (.word (bitWord _ (olvViewPar ctx.σ v si).1)) ∧
      Holds m (regionBase n .rows + 2 + 3 * si + 1) (olvViewPar ctx.σ v si).2.1 ∧
      Holds m (regionBase n .rows + 2 + 3 * si + 2) (olvViewPar ctx.σ v si).2.2) :
    MemSpec (go31RowsPhase bfs) m fun k m' ↦
      (∀ x : Fin n, Holds m' (regionBase n .rows + 256 + n + x) (go31LevelLab ctx v j σd s x)) ∧
      (∀ x y : Fin n, go31LevelLab ctx v j σd s x = go31LevelLab ctx v j σd s y ↔
        sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd (levelJ S s) x =
          sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd (levelJ S s) y) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 160 ∨ (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
        (regionBase n .labels ≤ i ∧ i < regionBase n .labels + 5 * n) ∨
        (regionBase n .rows ≤ i ∧ i < regionBase n .rows + 2) ∨
        (regionBase n .rows + 256 + n ≤ i ∧ i < regionBase n .rows + 256 + 2 * n + n * s)) m m' ∧
      k ≤ s * (rowSteps T 153 n + 35 * n + 133) + 41 * n + 220 := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hRw : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have hns : (omViewSlots ctx.σ v).length ≤ 2 * ctx.σ + 1 := by
    unfold omViewSlots
    exact (List.length_filter_le _ _).trans (by simp)
  have sig := st.sigma_eq
  have ns2 : n * s ≤ n * n := Nat.mul_le_mul_left n hsn
  have n8 : 8 * n + 512 ≤ seg n := by nlinarith
  have nn : n * n + 4 * n + 512 ≤ seg n := by nlinarith
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  unfold go31RowsPhase
  refine MemSpec.bind (go31RowsSetup_spec (s := s) (Rw := regionBase n .rows)
    (Lb := regionBase n .labels) (by omega) (by omega) (by omega) sCell dCell dN (dB .rows)
    (dB .labels)) ?_
  rintro k₁ m₁ ⟨c128, c129, c130, c134, c135, c137, c147, c148, c149, c150, c151, c152, c153,
    c154, c155, cRw, cRw1, f₁, rfl⟩
  have f₁' : FrameOn (fun i ↦ i < 192 ∨ regionBase n .labels ≤ i) m m₁ :=
    f₁.mono fun i h ↦ by omega
  set Rw := regionBase n .rows with hRwdef
  set Lb := regionBase n .labels with hLbdef
  refine MemSpec.mono (go31Level_paper (C := 128) (E := 147) (SP := Rw + 2) (dp := Rw + 256)
    (P := Rw + 2 * n + 256) (D := Rw) (s := s) (raw := Lb) (a := Lb + n) (b := Lb + 2 * n)
    (table := Lb + 3 * n) (dest := Rw + 256 + n) hbfs j v σd hsS
    (go31_static_of_frame st f₁') (go31_ready_of_frame hbfs ready f₁')
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hk
    (fun t ht ↦ go31_holds_frame (dCells t ht) f₁ (by omega) (by omega))
    (fun si hsi ↦ by
      obtain ⟨p0, p1, p2⟩ := parCells si hsi
      exact ⟨(f₁.read (by omega) (by omega)).trans p0,
        go31_holds_frame p1 f₁ (by omega) (by omega),
        go31_holds_frame p2 f₁ (by omega) (by omega)⟩)
    c128 c129 c130 c134 c135 c137 c147 c148 c149 c150 c151 c152 c153 c154 c155 cRw cRw1) ?_
  rintro k m' ⟨out, iff, ready', st', f, cost⟩
  refine ⟨fun x ↦ go31_posWords_fin out x, iff, ready', st', ?_, by omega⟩
  exact (f₁.mono fun i h ↦ by omega).trans (f.mono fun i h ↦ by omega)

@[expose] public def go31Advance : Stmt :=
  .seq (bumpCell 160 160 164 1)
  (.seq (copyWordCell 169 161)
  (.seq (addConstCell 165 165 1)
  (.seq (bumpCell 162 162 dir31S 1)
  (.seq (iteCell 163 skipStmt (subConstCell 163 163 1))
  (.seq (storeConstCell 3276800 128) (wordOpCells .lt 166 128 161))))))

@[expose] public def go31DecidePhase : Stmt :=
  .seq (wordOpCells .lt 128 169 161) (iteCell 128 (storeConstCell 0 166) go31Advance)

public theorem go31_shrinkS_le (K : ℕ) : shrinkS 25 8 K ≤ K := by
  have := Nat.findGreatest_le (P := fun u => 2 * 25 * u ^ 8 ≤ K) K
  unfold shrinkS shrinkU
  omega

public theorem go31_big (n : ℕ) : 3276800 < 2 ^ wordWidth 96 n := by
  have h := seg_eq n
  have hc : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have p2 : 2 ≤ 2 ^ Nat.clog 2 (n + 2) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hc
  have h88 : 2 ^ 88 ≤ seg n := by rw [h]; exact Nat.pow_le_pow_left p2 88
  have := seg_lt n
  have : (3276800 : ℕ) < 2 ^ 88 := by norm_num
  omega

public theorem go31Dec_spec {w rem : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (remFit : rem < 2 ^ w) (remCell : Holds m 163 rem) :
    MemSpec (iteCell 163 skipStmt (subConstCell 163 163 1)) m fun k m' ↦
      Holds m' 163 (rem - 1) ∧ FrameOn (fun i ↦ i = 163) m m' ∧ k ≤ 10 := by
  by_cases h0 : rem = 0
  · subst h0
    refine MemSpec.iteCell_zero (by simpa using remCell) ?_ (by omega)
    refine MemSpec.mono (skipStmt_spec _) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨remCell, FrameOn.refl _ _, by omega⟩
  · refine MemSpec.iteCell_nonzero remCell (ofNat_word_ne_zero (by omega) remFit) ?_ (by omega)
    refine MemSpec.mono (subConstCell_spec (k := 1) remCell) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by vr_read, by vr_frame, by omega⟩

set_option maxHeartbeats 2000000 in

public theorem go31Decide_phase {n B K K' p rem W k S : ℕ} {m : Mem (wordWidth 96 n)}
    (hK' : K' ≤ K) (fits : B + W < 2 ^ wordWidth 96 n) (pFit : p + S < 2 ^ wordWidth 96 n)
    (kFit : k + 1 < 2 ^ wordWidth 96 n) (KFit : K < 2 ^ wordWidth 96 n)
    (remFit : rem < 2 ^ wordWidth 96 n)
    (bCell : Holds m 160 B) (kCell : Holds m 161 K) (pCell : Holds m 162 p)
    (remCell : Holds m 163 rem) (wCell : Holds m 164 W) (lCell : Holds m 165 k)
    (k'Cell : Holds m 169 K') (sCell : Holds m dir31S S) :
    MemSpec go31DecidePhase m fun c m' ↦
      (K' < K → Holds m' 160 (B + W) ∧ Holds m' 161 K' ∧ Holds m' 162 (p + S) ∧
        Holds m' 163 (rem - 1) ∧ Holds m' 165 (k + 1) ∧ Holds m' 164 W ∧
        Holds m' 166 (if shrinkB 25 8 < K' then 1 else 0)) ∧
      (¬ K' < K → Holds m' 166 0 ∧ Same 160 166 m m') ∧
      FrameOn (fun i ↦ i = 128 ∨ (160 ≤ i ∧ i < 167)) m m' ∧ c ≤ 80 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  have bigB : 3276800 < 2 ^ wordWidth 96 n := go31_big n
  have hS : dir31S = 217 := rfl
  rw [hS] at sCell
  unfold go31DecidePhase
  refine MemSpec.bind (wordOpCells_spec (dst := 128) k'Cell kCell
    (eval_lt_ofNat (by omega) KFit)) ?_
  rintro c₁ m₁ ⟨rfl, rfl⟩
  by_cases hlt : K' < K
  · simp only [hlt, ↓reduceIte]
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ 1) (by vr_read)
      (ofNat_word_ne_zero (by norm_num) (by omega)) ?_ (by omega)
    unfold go31Advance
    rw [hS]
    mstep bumpCell_spec (mult := 1) (by vr_read bCell) (by vr_read wCell)
    mstep copyWordCell_spec (by vr_read k'Cell)
    mstep addConstCell_spec (by vr_read lCell)
    mstep bumpCell_spec (mult := 1) (by vr_read pCell) (by vr_read sCell)
    refine MemSpec.bind (go31Dec_spec (by omega) remFit (by vr_read remCell)) ?_
    rintro c₂ m₂ ⟨h163, f₂, c₂⟩
    have rd : ∀ a, a < 2 ^ wordWidth 96 n → a ≠ 163 → m₂ (BitVec.ofNat _ a) = _ :=
      fun a fa ha ↦ f₂.read fa ha
    refine MemSpec.bind (storeConstCell_spec (k := 3276800) (dst := 128) (by omega) (by omega)) ?_
    rintro c₃ m₃ ⟨rfl, rfl⟩
    refine MemSpec.mono (wordOpCells_spec (dst := 166) (a := BitVec.ofNat _ 3276800)
      (b := BitVec.ofNat _ K') (by vr_read)
      (by rw [cellUpdate_other _ _ (by omega) (by omega) (by omega), rd 161 (by omega) (by omega)];
          vr_read k'Cell)
      (eval_lt_ofNat (by omega) (by omega))) ?_
    rintro c₄ m₄ ⟨rfl, rfl⟩
    refine ⟨fun _ ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [shrinkB_25_8]; vr_read⟩,
      fun h ↦ absurd trivial h, ?_, by omega⟩
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega), rd 160 (by omega) (by omega)]
      vr_val
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega), rd 161 (by omega) (by omega)]
      vr_read
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega), rd 162 (by omega) (by omega)]
      vr_val
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      exact h163
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega), rd 165 (by omega) (by omega)]
      vr_read
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega), rd 164 (by omega) (by omega)]
      vr_read wCell
    · intro i fi wi
      rw [cellUpdate_other _ _ fi (by omega) (by omega),
        cellUpdate_other _ _ fi (by omega) (by omega), f₂.read fi (by omega)]
      simp (disch := omega) only [cellUpdate_other]
  · simp only [hlt, ↓reduceIte]
    refine MemSpec.iteCell_zero (by vr_read) ?_ (by omega)
    mlast storeConstCell_spec (k := 0) (dst := 166)
    refine ⟨fun h ↦ h.elim, fun _ ↦ ⟨by vr_read, ?_⟩, by vr_frame, by omega⟩
    intro i fi li ui
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def go31TailSetup : Stmt :=
  .seq (bumpCell 168 (dir74Base .rows) dir74N 1) (addConstCell 168 168 256)

@[expose] public def go31LevelBody (bfs : Stmt) : Stmt :=
  .seq go31ShrinkPhase (.seq go31DrawPhase (.seq (go31RowsPhase bfs)
  (.seq go31TailSetup (.seq go31TailProgram go31DecidePhase))))

@[expose] public def go31LevelW (n B : ℕ) (i : ℕ) : Prop :=
  i < 170 ∨ (256 ≤ i ∧ i < seg n) ∨
    (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
    (regionBase n .labels ≤ i ∧ i < regionBase n .labels + 5 * n) ∨
    (regionBase n .rows ≤ i ∧ i < regionBase n .rows + 2) ∨
    (regionBase n .rows + 256 ≤ i ∧ i < regionBase n .rows + seg n) ∨
    (B + 3 * n ≤ i ∧ i < B + go31W n + 3 * n)

@[expose] public def go31LevelCost (T : ℕ → ℕ) (n K : ℕ) : ℕ :=
  shrinkS 25 8 K * (rowSteps T 153 n + 35 * n + 346) + 41 * n + go31TailCost n K + 700

set_option maxHeartbeats 1000000 in
public theorem go31TailSetup_spec {n Rw : ℕ} {m : Mem (wordWidth 96 n)}
    (rwCell : Holds m 230 Rw) (nCell : Holds m 193 n)
    (fits : Rw + n + 256 < 2 ^ wordWidth 96 n) :
    MemSpec go31TailSetup m fun c m' ↦ Holds m' 168 (Rw + 256 + n) ∧
      FrameOn (fun i ↦ i = 168) m m' ∧ c = 14 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  unfold go31TailSetup
  rw [show dir74Base .rows = 230 from rfl, show dir74N = 193 from rfl]
  mstep bumpCell_spec (mult := 1) rwCell nCell
  mlast addConstCell_spec (k := 256) (by vr_read)
  exact ⟨by vr_val, by vr_frame, rfl⟩

set_option maxHeartbeats 8000000 in

public theorem go31Level_body
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {S B p rem k : ℕ} (j : ℕ) (v : RoundPathView) (x0 : Fin n) (Y : Finset (Fin n))
    (σd : Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (u : ℕ → ℕ)
    (hM : 0 < (viewRows (roundTag ctx.σ n) v).card)
    (hdraw : ∀ t, t < S → olvDrawVal σd t =
      if rem = 0 then 0 else u t % (viewRows (roundTag ctx.σ n) v).card)
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (hY : Y.card ≤ n) (hS : shrinkS 25 8 Y.card ≤ S)
    (bLo : regionBase n .rows + seg n ≤ B) (bFit : B + go31W n + 3 * n < 2 ^ wordWidth 96 n)
    (pLo : regionBase n .rows + seg n ≤ p) (pFit : p + S < 2 ^ wordWidth 96 n)
    (remFit : rem < 2 ^ wordWidth 96 n) (kFit : k + 1 < 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (uFit : rem ≠ 0 → ∀ t, t < S → u t < 2 ^ wordWidth 96 n)
    (bCell : Holds m 160 B) (kCell : Holds m 161 Y.card) (pCell : Holds m 162 p)
    (remCell : Holds m 163 rem) (wCell : Holds m 164 (go31W n)) (lCell : Holds m 165 k)
    (mCell : Holds m 172 (viewRows (roundTag ctx.σ n) v).card)
    (dCell : Holds m 175 (ctx.E - 4 * ctx.Δ + j)) (sCell : Holds m dir31S S)
    (idsCells : ∀ q, q < Y.card → Holds m (B + q) ((Y.sort (· ≤ ·)).getD q x0 : ℕ))
    (uCells : rem ≠ 0 → ∀ t, t < S → Holds m (p + t) (u t))
    (parCells : ∀ si, si < (omViewSlots ctx.σ v).length →
      m (BitVec.ofNat _ (regionBase n .rows + 2 + 3 * si)) =
        some (.word (bitWord _ (olvViewPar ctx.σ v si).1)) ∧
      Holds m (regionBase n .rows + 2 + 3 * si + 1) (olvViewPar ctx.σ v si).2.1 ∧
      Holds m (regionBase n .rows + 2 + 3 * si + 2) (olvViewPar ctx.σ v si).2.2) :
    MemSpec (go31LevelBody bfs) m fun c m' ↦
      (∀ x y : Fin n, go31LevelLab ctx v j σd (shrinkS 25 8 Y.card) x =
          go31LevelLab ctx v j σd (shrinkS 25 8 Y.card) y ↔
        sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd
            (levelJ S (shrinkS 25 8 Y.card)) x =
          sampleKey (omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v) σd
            (levelJ S (shrinkS 25 8 Y.card)) y) ∧
      (∃ ord : List ℕ,
        IsStableOrder (go31Key Y x0 (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card))) Y.card ord ∧
        (∀ t, t < Y.card → Holds m' (B + 6 * n + 8 + t) (ord.getD t 0)) ∧
        (∀ q, q < (repsK (omChoices x0) (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).card →
          Holds m' (B + go31W n + q) (((repsK (omChoices x0)
            (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).sort (· ≤ ·)).getD q x0 : ℕ) ∧
          Holds m' (B + go31W n + n + q)
            (omStart (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card))
              (omRank x0 Y ord) (((repsK (omChoices x0)
              (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).sort (· ≤ ·)).getD q x0)) ∧
          Holds m' (B + go31W n + 2 * n + q)
            (blockK (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y (((repsK (omChoices x0)
              (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).sort (· ≤ ·)).getD q x0)).card)) ∧
      ((repsK (omChoices x0) (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).card < Y.card →
        Holds m' 160 (B + go31W n) ∧
        Holds m' 161 (repsK (omChoices x0) (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).card ∧
        Holds m' 162 (p + S) ∧ Holds m' 163 (rem - 1) ∧ Holds m' 165 (k + 1) ∧
        Holds m' 164 (go31W n) ∧
        Holds m' 166 (if shrinkB 25 8 <
          (repsK (omChoices x0) (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).card
          then 1 else 0)) ∧
      (¬ (repsK (omChoices x0) (go31LevelLab ctx v j σd (shrinkS 25 8 Y.card)) Y).card < Y.card →
        Holds m' 166 0 ∧ Holds m' 160 B ∧ Holds m' 161 Y.card ∧ Holds m' 162 p ∧
        Holds m' 163 rem ∧ Holds m' 164 (go31W n) ∧ Holds m' 165 k) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧ FrameOn (go31LevelW n B) m m' ∧
      c ≤ go31LevelCost T n Y.card := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hRw : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have n8 : 8 * n + 512 ≤ seg n := by nlinarith
  have hW : go31W n = 12 * n + 16 := rfl
  have sig := st.sigma_eq
  obtain ⟨dN, dC, -, -, dB⟩ := st.dirs.dir
  have hN : dir74N = 193 := rfl
  have hC : dir74Clog = 194 := rfl
  have hR : dir74Base .rows = 230 := rfl
  have hS' : dir31S = 217 := rfl
  set s := shrinkS 25 8 Y.card with hsdef
  have hsY : s ≤ Y.card := go31_shrinkS_le _
  have hMn : (viewRows (roundTag ctx.σ n) v).card ≤ 73 * n := by
    rw [omViewRows_card]
    have hns : (omViewSlots ctx.σ v).length ≤ 2 * ctx.σ + 1 := by
      unfold omViewSlots
      exact (List.length_filter_le _ _).trans (by simp)
    nlinarith
  set lab := go31LevelLab ctx v j σd s with hlabdef
  have labLt : ∀ x, lab x < n := fun x ↦
    refineMembershipRows_lt (fun y ↦ Nat.zero_lt_of_lt y.isLt) _ x
  unfold go31LevelBody

  refine MemSpec.bind (go31Shrink_phase hY kCell) ?_
  rintro c₁ m₁ ⟨sCell₁, f₁, cost₁⟩

  refine MemSpec.bind (go31Draw_phase (s := s) (DRp := p) (rem := rem) (M := (viewRows (roundTag ctx.σ n) v).card)
    (Rw := regionBase n .rows) (u := u) (by omega) (by omega) (by omega) hM (by omega) remFit
    (fun h t ht ↦ uFit h t (by omega)) sCell₁
    (go31_holds_frame pCell f₁ (by omega) (by omega))
    (go31_holds_frame remCell f₁ (by omega) (by omega))
    (go31_holds_frame mCell f₁ (by omega) (by omega))
    (go31_holds_frame (dB .rows) f₁ (by rw [hR]; omega) (by rw [hR]; omega))
    (fun h t ht ↦ go31_holds_frame (uCells h t (by omega)) f₁ (by omega) (by omega))) ?_
  rintro c₂ m₂ ⟨drow, f₂, cost₂⟩
  have f₁₂ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 137) ∨ i = 167 ∨
      (regionBase n .rows + 256 ≤ i ∧ i < regionBase n .rows + 256 + s)) m m₂ :=
    (f₁.mono fun i h ↦ by omega).trans (f₂.mono fun i h ↦ by omega)
  have st₂ := go31_static_of_frame st (f₁₂.mono fun i h ↦ by omega)
  have ready₂ := go31_ready_of_frame hbfs ready (f₁₂.mono fun i h ↦ by omega)

  refine MemSpec.bind (go31Rows_phase hbfs (s := s) (S := S) j v σd hS (by omega) st₂ ready₂ hk
    (go31_holds_frame sCell₁ f₂ (by omega) (by omega))
    (go31_holds_frame dCell f₁₂ (by omega) (by omega))
    (fun t ht ↦ by rw [hdraw t (by omega)]; exact drow t ht)
    (fun si hsi ↦ by
      have hns : (omViewSlots ctx.σ v).length ≤ 2 * ctx.σ + 1 := by
        unfold omViewSlots
        exact (List.length_filter_le _ _).trans (by simp)
      obtain ⟨p0, p1, p2⟩ := parCells si hsi
      exact ⟨(f₁₂.read (by omega) (by omega)).trans p0,
        go31_holds_frame p1 f₁₂ (by omega) (by omega),
        go31_holds_frame p2 f₁₂ (by omega) (by omega)⟩)) ?_
  rintro c₃ m₃ ⟨labs, iff, ready₃, st₃, f₃, cost₃⟩
  have ns : n * s ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have nn : n * n + 8 * n + 512 ≤ seg n := by nlinarith
  have f₁₃ : FrameOn (go31LevelW n B) m m₃ :=
    (f₁₂.mono fun i h ↦ by unfold go31LevelW; omega).trans
      (f₃.mono fun i h ↦ by unfold go31LevelW; omega)

  have rwCell₃ : Holds m₃ 230 (regionBase n .rows) :=
    go31_holds_frame (by have := dB .rows; rw [hR] at this; exact this) f₁₃ (by omega) (by unfold go31LevelW; omega)
  have nCell₃ : Holds m₃ 193 n :=
    go31_holds_frame (by rw [hN] at dN; exact dN) f₁₃ (by omega) (by unfold go31LevelW; omega)
  refine MemSpec.bind (go31TailSetup_spec rwCell₃ nCell₃ (by omega)) ?_
  rintro c₄ m₄ ⟨c168, f₄, rfl⟩
  have f₁₄ : FrameOn (go31LevelW n B) m m₄ :=
    f₁₃.trans (f₄.mono fun i h ↦ by unfold go31LevelW; omega)
  have st₄ := go31_static_of_frame st₃ (f₄.mono fun i h ↦ by omega)
  have ready₄ := go31_ready_of_frame hbfs ready₃ (f₄.mono fun i h ↦ by omega)
  have keepLow : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → 170 ≤ a → a < 256 →
      Holds m₄ a v := fun a v h fa la ua ↦
    go31_holds_frame h f₁₄ fa (by unfold go31LevelW; omega)
  have keepState : ∀ a v, Holds m a v → 160 ≤ a → a < 166 → Holds m₄ a v := fun a v h la ua ↦ by
    have h3 : Holds m₃ a v := by
      refine go31_holds_frame (go31_holds_frame h f₁₂ (by omega) (by omega)) f₃ (by omega)
        (by omega)
    exact go31_holds_frame h3 f₄ (by omega) (by omega)
  have nCell₄ : Holds m₄ dir74N n := by
    rw [hN]; rw [hN] at dN; exact keepLow 193 n dN (by omega) (by omega) (by omega)
  have cCell₄ : Holds m₄ dir74Clog (Nat.clog 2 (n + 2)) := by
    rw [hC]; rw [hC] at dC; exact keepLow 194 _ dC (by omega) (by omega) (by omega)

  refine MemSpec.bind (go31Tail_spec (n := n) (B := B)
    (L := regionBase n .rows + 256 + n) (Y := Y) (x0 := x0) (lab := lab) (by omega) (by omega)
    (by omega) (by omega) hY bFit (by unfold wordWidth at *; omega) labLt
    (keepState 160 B bCell (by omega) (by omega)) (keepState 161 _ kCell (by omega) (by omega))
    (keepState 164 _ wCell (by omega) (by omega))
    c168
    nCell₄ cCell₄
    (fun q hq ↦ go31_holds_frame (idsCells q hq) f₁₄ (by omega) (by unfold go31LevelW; omega))
    (fun x ↦ go31_holds_frame (labs x) f₄ (by omega) (by omega))) ?_
  rintro c₅ m₅ ⟨ord, sorted, ordCells, outs, cnt, f₅, cost₅⟩
  have st₅ := go31_static_of_frame st₄ (f₅.mono fun i h ↦ by omega)
  have ready₅ := go31_ready_of_frame hbfs ready₄ (f₅.mono fun i h ↦ by omega)
  have keep5 : ∀ a v, Holds m a v → 160 ≤ a → a < 166 → Holds m₅ a v := fun a v h la ua ↦
    go31_holds_frame (keepState a v h la ua) f₅ (by omega) (by omega)
  have hr : (repsK (omChoices x0) lab Y).card ≤ Y.card :=
    (card_repsK_le _ _ _).trans Finset.card_image_le

  refine MemSpec.mono (go31Decide_phase (S := S) hr (by omega) (by omega) kFit (by omega) remFit
    (keep5 160 B bCell (by omega) (by omega)) (keep5 161 _ kCell (by omega) (by omega))
    (keep5 162 p pCell (by omega) (by omega)) (keep5 163 rem remCell (by omega) (by omega))
    (keep5 164 _ wCell (by omega) (by omega)) (keep5 165 k lCell (by omega) (by omega)) cnt
    (by rw [hS']; exact go31_holds_frame (keepLow 217 S (by rw [hS'] at sCell; exact sCell)
      (by omega) (by omega) (by omega)) f₅ (by omega) (by omega))) ?_
  rintro c₆ m₆ ⟨yes, no, f₆, cost₆⟩
  refine ⟨iff, ⟨ord, sorted, fun t ht ↦ go31_holds_frame (ordCells t ht) f₆ (by omega)
      (by omega), fun q hq ↦ ?_⟩, yes, fun h ↦ ?_, go31_ready_of_frame hbfs ready₅
      (f₆.mono fun i h ↦ by omega), go31_static_of_frame st₅ (f₆.mono fun i h ↦ by omega),
      (f₁₄.trans (f₅.mono fun i h ↦ by unfold go31LevelW; omega)).trans
        (f₆.mono fun i h ↦ by unfold go31LevelW; omega), ?_⟩
  · obtain ⟨o1, o2, o3⟩ := outs q hq
    exact ⟨go31_holds_frame o1 f₆ (by omega) (by omega),
      go31_holds_frame o2 f₆ (by omega) (by omega), go31_holds_frame o3 f₆ (by omega) (by omega)⟩
  · obtain ⟨h166, same⟩ := no h
    refine ⟨h166, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Holds.of_same (keep5 160 B bCell (by omega) (by omega))
          same (by omega) (by omega) (by omega)
    · exact Holds.of_same (keep5 161 _ kCell (by omega) (by omega)) same (by omega) (by omega)
        (by omega)
    · exact Holds.of_same (keep5 162 _ pCell (by omega) (by omega)) same (by omega) (by omega)
        (by omega)
    · exact Holds.of_same (keep5 163 _ remCell (by omega) (by omega)) same (by omega) (by omega)
        (by omega)
    · exact Holds.of_same (keep5 164 _ wCell (by omega) (by omega)) same (by omega) (by omega)
        (by omega)
    · exact Holds.of_same (keep5 165 _ lCell (by omega) (by omega)) same (by omega) (by omega)
        (by omega)
  · unfold go31LevelCost
    rw [← hsdef]
    have e : s * (rowSteps T 153 n + 35 * n + 346) =
        s * (rowSteps T 153 n + 35 * n + 133) + 213 * s := by ring
    omega

@[expose] public def go31DownLoop (bfs : Stmt) : Stmt := whileCell 166 (go31LevelBody bfs)

@[expose] public def Go31Rec {n : ℕ} (x0 : Fin n) (Y Y' : Finset (Fin n)) (lab : Fin n → ℕ)
    (B : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  ∃ ord : List ℕ, IsStableOrder (go31Key Y x0 lab) Y.card ord ∧
    (∀ t, t < Y.card → Holds m (B + 6 * n + 8 + t) (ord.getD t 0)) ∧
    (∀ q, q < Y'.card →
      Holds m (B + go31W n + n + q) (omStart lab (omRank x0 Y ord) ((Y'.sort (· ≤ ·)).getD q x0)) ∧
      Holds m (B + go31W n + 2 * n + q) (blockK lab Y ((Y'.sort (· ≤ ·)).getD q x0)).card)

public theorem Go31Rec.of_frame {n : ℕ} {x0 : Fin n} {Y Y' : Finset (Fin n)} {lab : Fin n → ℕ}
    {B : ℕ} {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)} (h : Go31Rec x0 Y Y' lab B m)
    (f : FrameOn W m m') (hY : Y.card ≤ n) (hY' : Y'.card ≤ n)
    (fit : B + go31W n + 3 * n < 2 ^ wordWidth 96 n)
    (off : ∀ a, B + 6 * n + 8 ≤ a → a < B + go31W n + 3 * n → ¬ W a) :
    Go31Rec x0 Y Y' lab B m' := by
  have hW : go31W n = 12 * n + 16 := rfl
  obtain ⟨ord, so, c1, c2⟩ := h
  refine ⟨ord, so, fun t ht ↦ go31_holds_frame (c1 t ht) f (by omega) (off _ (by omega) (by omega)),
    fun q hq ↦ ⟨go31_holds_frame (c2 q hq).1 f (by omega) (off _ (by omega) (by omega)),
      go31_holds_frame (c2 q hq).2 f (by omega) (off _ (by omega) (by omega))⟩⟩

@[expose] public noncomputable abbrev go31Memb {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) : Fin (viewRows (roundTag ctx.σ n) v).card → Fin n → Bool :=
  omViewRow ctx.point ctx.kind (ctx.radius j) ctx.σ v

@[expose] public noncomputable abbrev go31Lvl {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (Y0 : Finset (Fin n)) (i : ℕ) :
    Finset (Fin n) :=
  omLevel (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0 i

@[expose] public noncomputable abbrev go31Act {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (Y0 : Finset (Fin n)) (i : ℕ) :
    Bool :=
  omActive (omChoices x0) (go31Memb ctx v j) 25 8 ω i (go31Lvl ctx v j x0 ω Y0 i)

@[expose] public noncomputable abbrev go31Lab {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (Y0 : Finset (Fin n)) (i : ℕ) :
    Fin n → ℕ :=
  go31LevelLab ctx v j (ω i) (shrinkS 25 8 (go31Lvl ctx v j x0 ω Y0 i).card)

public theorem go31_exists_depth {n : ℕ} (ctx : Section74Context n) (v : RoundPathView)
    (j : ℕ) (x0 : Fin n) {S : ℕ} (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (Y0 : Finset (Fin n)) : ∃ i, go31Act ctx v j x0 ω Y0 i = false := by
  obtain ⟨L, -, -, h⟩ := om_exists_depth (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0
  exact ⟨L, h⟩

@[expose] public noncomputable def go31Depth {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (Y0 : Finset (Fin n)) : ℕ :=
  Nat.find (go31_exists_depth ctx v j x0 ω Y0)

@[expose] public def go31DownW (n B1 : ℕ) (a : ℕ) : Prop :=
  a < 170 ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (regionBase n .labels ≤ a ∧ a < regionBase n .labels + 5 * n) ∨
    (regionBase n .rows ≤ a ∧ a < regionBase n .rows + 2) ∨
    (regionBase n .rows + 256 ≤ a ∧ a < regionBase n .rows + seg n) ∨
    (B1 + 3 * n ≤ a ∧ a < B1 + (n + 1) * go31W n + 3 * n)

@[expose] public def Go31DownInv
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) (v : RoundPathView)
    (x0 : Fin n) {S : ℕ} (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (Y0 : Finset (Fin n)) (D B1 DR0 : ℕ) (m0 : Mem (wordWidth 96 n)) (g : ℕ × Bool)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Static74 m ctx L ∧ Ready n ctx m ∧ g.1 ≤ Y0.card ∧
  (∀ i, i < g.1 → go31Act ctx v j x0 ω Y0 i = true) ∧
  Holds m 160 (B1 + g.1 * go31W n) ∧ Holds m 161 (go31Lvl ctx v j x0 ω Y0 g.1).card ∧
  Holds m 162 (DR0 + g.1 * S) ∧ Holds m 163 (D - g.1) ∧ Holds m 164 (go31W n) ∧
  Holds m 165 (g.1 + 1) ∧
  (g.2 = false →
    Holds m 166 (if shrinkB 25 8 < (go31Lvl ctx v j x0 ω Y0 g.1).card then 1 else 0)) ∧
  (g.2 = true → Holds m 166 0 ∧ go31Act ctx v j x0 ω Y0 g.1 = false) ∧
  (∀ q, q < (go31Lvl ctx v j x0 ω Y0 g.1).card → Holds m (B1 + g.1 * go31W n + q)
    (((go31Lvl ctx v j x0 ω Y0 g.1).sort (· ≤ ·)).getD q x0 : ℕ)) ∧
  (∀ i, i < g.1 → Go31Rec x0 (go31Lvl ctx v j x0 ω Y0 i) (go31Lvl ctx v j x0 ω Y0 (i + 1))
    (go31Lab ctx v j x0 ω Y0 i) (B1 + i * go31W n) m) ∧
  FrameOn (go31DownW n B1) m0 m

@[expose] public def go31Mu (K0 : ℕ) (g : ℕ × Bool) : ℕ := if g.2 then 0 else K0 + 1 - g.1

@[expose] public noncomputable def go31Phi (T : ℕ → ℕ) {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (Y0 : Finset (Fin n))
    (g : ℕ × Bool) : ℕ :=
  if g.2 then 0 else ∑ t ∈ Finset.Ico g.1 (go31Depth ctx v j x0 ω Y0 + 1),
    (go31LevelCost T n (go31Lvl ctx v j x0 ω Y0 t).card + 4)

public theorem go31_le_depth {n : ℕ} (ctx : Section74Context n) (v : RoundPathView)
    (j : ℕ) (x0 : Fin n) {S : ℕ} (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (Y0 : Finset (Fin n)) {i : ℕ} (h : ∀ i', i' < i → go31Act ctx v j x0 ω Y0 i' = true) :
    i ≤ go31Depth ctx v j x0 ω Y0 := by
  by_contra hlt
  have := h (go31Depth ctx v j x0 ω Y0) (by omega)
  rw [show go31Act ctx v j x0 ω Y0 (go31Depth ctx v j x0 ω Y0) = false from
    Nat.find_spec (go31_exists_depth ctx v j x0 ω Y0)] at this
  exact absurd this (by decide)

public theorem go31Lvl_card_le {n : ℕ} (ctx : Section74Context n) (v : RoundPathView)
    (j : ℕ) (x0 : Fin n) {S : ℕ} (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (Y0 : Finset (Fin n)) (i : ℕ) : (go31Lvl ctx v j x0 ω Y0 i).card ≤ Y0.card :=
  Finset.card_le_card (omLevel_subset (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0 i)

@[expose] public def Go31Draws {S D N : ℕ} (M : ℕ) (ω : ℕ → Fin S → Fin M)
    (U : Fin D → Fin S → Fin N) : Prop :=
  ∀ i t (ht : t < S), olvDrawVal (ω i) t = if h : i < D then ((U ⟨i, h⟩ ⟨t, ht⟩ : ℕ) % M) else 0

public theorem go31Tape_draws {D S N M : ℕ} (hM : 0 < M) (U : Fin D → Fin S → Fin N) :
    Go31Draws M (go31Tape hM U) U := fun i t ht ↦ go31_drawRow_val hM U i t ht

set_option maxHeartbeats 8000000 in

public theorem go31Down_step
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m0 m : Mem (wordWidth 96 n)}
    {S D N B1 DR0 : ℕ} (j : ℕ) (v : RoundPathView) (x0 : Fin n) (Y0 : Finset (Fin n))
    (hM : 0 < (viewRows (roundTag ctx.σ n) v).card)
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (U : Fin D → Fin S → Fin N)
    (hω : Go31Draws (viewRows (roundTag ctx.σ n) v).card ω U)
    (hN : N < 2 ^ wordWidth 96 n) (hY0 : Y0.card ≤ n) (hSn : shrinkS 25 8 n ≤ S)
    (bLo : regionBase n .rows + seg n ≤ B1)
    (bFit : B1 + (n + 1) * go31W n + 3 * n < 2 ^ wordWidth 96 n)
    (pLo : regionBase n .rows + seg n ≤ DR0) (dBelow : DR0 + D * S ≤ B1 + 3 * n)
    (pFit : DR0 + (n + 1) * S < 2 ^ wordWidth 96 n) (dFit : D < 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (mCell : Holds m0 172 (viewRows (roundTag ctx.σ n) v).card)
    (dCell : Holds m0 175 (ctx.E - 4 * ctx.Δ + j)) (sCell : Holds m0 dir31S S)
    (uCells : ∀ (i : Fin D) (t : Fin S), Holds m0 (DR0 + i * S + t) (U i t))
    (parCells : ∀ si, si < (omViewSlots ctx.σ v).length →
      m0 (BitVec.ofNat _ (regionBase n .rows + 2 + 3 * si)) =
        some (.word (bitWord _ (olvViewPar ctx.σ v si).1)) ∧
      Holds m0 (regionBase n .rows + 2 + 3 * si + 1) (olvViewPar ctx.σ v si).2.1 ∧
      Holds m0 (regionBase n .rows + 2 + 3 * si + 2) (olvViewPar ctx.σ v si).2.2)
    (i : ℕ) (inv : Go31DownInv Ready ctx L j v x0 ω Y0 D B1 DR0 m0 (i, false) m)
    (hflag : shrinkB 25 8 < (go31Lvl ctx v j x0 ω Y0 i).card) :
    MemSpec (go31LevelBody bfs) m fun c m' ↦ ∃ g',
      Go31DownInv Ready ctx L j v x0 ω Y0 D B1 DR0 m0 g' m' ∧
      go31Mu Y0.card g' < go31Mu Y0.card (i, false) ∧
      c + 4 + go31Phi T ctx v j x0 ω Y0 g' ≤ go31Phi T ctx v j x0 ω Y0 (i, false) := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hRw : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have n8 : 8 * n + 512 ≤ seg n := by nlinarith
  have hW : go31W n = 12 * n + 16 := rfl
  obtain ⟨st, ready, hi, hact, c160, c161, c162, c163, c164, c165, c166, -, ids, recs, fr⟩ := inv
  have hi' : i ≤ Y0.card := hi
  have ids' : ∀ q, q < (go31Lvl ctx v j x0 ω Y0 i).card → Holds m (B1 + i * go31W n + q)
      (((go31Lvl ctx v j x0 ω Y0 i).sort (· ≤ ·)).getD q x0 : ℕ) := ids
  have hYin : (go31Lvl ctx v j x0 ω Y0 i).card ≤ n := (go31Lvl_card_le ctx v j x0 ω Y0 i).trans hY0
  have hin : i ≤ n := hi'.trans hY0
  have iW : i * go31W n ≤ n * go31W n := Nat.mul_le_mul_right _ hin
  have i1W : (i + 1) * go31W n = i * go31W n + go31W n := Nat.succ_mul _ _
  have n1W : (n + 1) * go31W n = n * go31W n + go31W n := Nat.succ_mul _ _
  have iS : i * S ≤ n * S := Nat.mul_le_mul_right _ hin
  have i1S : (i + 1) * S = i * S + S := Nat.succ_mul _ _
  have n1S : (n + 1) * S = n * S + S := Nat.succ_mul _ _
  have rd0 : ∀ a b, Holds m0 a b → a < 2 ^ wordWidth 96 n → ¬ go31DownW n B1 a → Holds m a b :=
    fun a b h fa wa ↦ go31_holds_frame h fr fa wa
  have hS' : dir31S = 217 := rfl
  let u : ℕ → ℕ := fun t ↦ if h : i < D ∧ t < S then (U ⟨i, h.1⟩ ⟨t, h.2⟩ : ℕ) else 0
  have hdraw : ∀ t, t < S → olvDrawVal (ω i) t =
      if D - i = 0 then 0 else u t % (viewRows (roundTag ctx.σ n) v).card := by
    intro t ht
    rw [hω i t ht]
    by_cases hiD : i < D
    · simp [hiD, ht, u, show D - i ≠ 0 by omega]
    · simp [hiD, u, show D - i = 0 by omega]
  refine MemSpec.mono (go31Level_body hbfs (S := S) (B := B1 + i * go31W n) (p := DR0 + i * S)
    (rem := D - i) (k := i + 1) j v x0 (go31Lvl ctx v j x0 ω Y0 i) (ω i) u hM hdraw st ready
    hYin ((shrinkS_mono hYin).trans hSn) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hk
    (fun h t ht ↦ by
      simp only [u]
      split
      · exact (Fin.isLt _).trans hN
      · omega)
    c160 c161 c162 c163 c164 c165
    (rd0 _ _ mCell (by omega) (by unfold go31DownW; omega))
    (rd0 _ _ dCell (by omega) (by unfold go31DownW; omega))
    (by rw [hS'] at sCell ⊢; exact rd0 _ _ sCell (by omega) (by unfold go31DownW; omega))
    ids
    (fun h t ht ↦ by
      have hiD : i < D := by omega
      have iD : (i + 1) * S ≤ D * S := Nat.mul_le_mul_right _ hiD
      have := uCells ⟨i, hiD⟩ ⟨t, ht⟩
      simp only [u, hiD, ht, and_self, ↓reduceDIte]
      exact rd0 _ _ this (by omega) (by unfold go31DownW; omega))
    (fun si hsi ↦ by
      have hns : (omViewSlots ctx.σ v).length ≤ 2 * ctx.σ + 1 := by
        unfold omViewSlots
        exact (List.length_filter_le _ _).trans (by simp)
      have := st.sigma_eq
      obtain ⟨p0, p1, p2⟩ := parCells si hsi
      exact ⟨(fr.read (by omega) (by unfold go31DownW; omega)).trans p0,
        rd0 _ _ p1 (by omega) (by unfold go31DownW; omega),
        rd0 _ _ p2 (by omega) (by unfold go31DownW; omega)⟩)) ?_
  rintro c m' ⟨iff, ⟨ord, so, oc, nb⟩, yes, no, ready', st', f, cost⟩
  have hlabY : ∀ x ∈ go31Lvl ctx v j x0 ω Y0 i, ∀ y ∈ go31Lvl ctx v j x0 ω Y0 i,
      go31Lab ctx v j x0 ω Y0 i x = go31Lab ctx v j x0 ω Y0 i y ↔
      sampleKey (go31Memb ctx v j) (ω i)
          (levelJ S (shrinkS 25 8 (go31Lvl ctx v j x0 ω Y0 i).card)) x =
        sampleKey (go31Memb ctx v j) (ω i)
          (levelJ S (shrinkS 25 8 (go31Lvl ctx v j x0 ω Y0 i).card)) y :=
    fun x _ y _ ↦ iff x y
  obtain ⟨hR, -⟩ := om_level_classes (omChoices x0) (go31Memb ctx v j) (ω i)
    (levelJ S (shrinkS 25 8 (go31Lvl ctx v j x0 ω Y0 i).card)) (go31Lvl ctx v j x0 ω Y0 i)
    (go31Lab ctx v j x0 ω Y0 i) hlabY
  have frame' : FrameOn (go31DownW n B1) m0 m' :=
    fr.trans (f.mono fun a h ↦ by unfold go31LevelW at h; unfold go31DownW; omega)
  have recs' : ∀ i', i' < i → Go31Rec x0 (go31Lvl ctx v j x0 ω Y0 i')
      (go31Lvl ctx v j x0 ω Y0 (i' + 1)) (go31Lab ctx v j x0 ω Y0 i')
      (B1 + i' * go31W n) m' := by
    intro i' hi''
    have e : (i' + 1) * go31W n ≤ i * go31W n := Nat.mul_le_mul_right _ hi''
    have e2 : (i' + 1) * go31W n = i' * go31W n + go31W n := Nat.succ_mul _ _
    exact (recs i' hi'').of_frame f ((go31Lvl_card_le ctx v j x0 ω Y0 i').trans hY0)
      ((go31Lvl_card_le ctx v j x0 ω Y0 (i' + 1)).trans hY0) (by omega)
      (fun a h1 h2 ↦ by unfold go31LevelW; omega)
  have hle := go31_le_depth ctx v j x0 ω Y0 hact
  have homR : omReps (omChoices x0) (go31Memb ctx v j) 25 8 ω i (go31Lvl ctx v j x0 ω Y0 i) =
      repsK (omChoices x0) (go31Lab ctx v j x0 ω Y0 i) (go31Lvl ctx v j x0 ω Y0 i) := by
    rw [hR]; rfl
  by_cases hlt : (repsK (omChoices x0) (go31Lab ctx v j x0 ω Y0 i)
      (go31Lvl ctx v j x0 ω Y0 i)).card < (go31Lvl ctx v j x0 ω Y0 i).card
  · obtain ⟨y160, y161, y162, y163, y165, y164, y166⟩ := yes hlt
    have hactI : go31Act ctx v j x0 ω Y0 i = true := by
      simp only [go31Act, omActive, decide_eq_true_eq]
      exact ⟨hflag, by rw [homR]; exact hlt⟩
    have hnext : go31Lvl ctx v j x0 ω Y0 (i + 1) =
        repsK (omChoices x0) (go31Lab ctx v j x0 ω Y0 i) (go31Lvl ctx v j x0 ω Y0 i) := by
      rw [← homR]
      simp only [go31Lvl, omLevel]
      rw [if_pos hactI]
    have hall : ∀ i', i' < i + 1 → go31Act ctx v j x0 ω Y0 i' = true := fun i' h ↦ by
      rcases Nat.lt_or_ge i' i with h' | h'
      · exact hact i' h'
      · obtain rfl : i' = i := by omega
        exact hactI
    have hcard := omLevel_card_add (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0 (i + 1) hall
    have hle1 := go31_le_depth ctx v j x0 ω Y0 hall
    refine ⟨(i + 1, false), ⟨st', ready', ?_, hall, ?_, ?_, ?_, ?_, y164, y165,
      fun _ ↦ by rw [hnext]; exact y166, fun h ↦ by simp at h, fun q hq ↦ ?_, fun i' hi'' ↦ ?_,
      frame'⟩, ?_, ?_⟩
    · show i + 1 ≤ Y0.card
      have : (go31Lvl ctx v j x0 ω Y0 (i + 1)).card + (i + 1) ≤ Y0.card := hcard
      omega
    · show Holds m' 160 (B1 + (i + 1) * go31W n)
      rw [i1W, ← Nat.add_assoc]; exact y160
    · show Holds m' 161 (go31Lvl ctx v j x0 ω Y0 (i + 1)).card
      rw [hnext]; exact y161
    · show Holds m' 162 (DR0 + (i + 1) * S)
      rw [i1S, ← Nat.add_assoc]; exact y162
    · show Holds m' 163 (D - (i + 1))
      rw [show D - (i + 1) = D - i - 1 by omega]; exact y163
    · change q < (go31Lvl ctx v j x0 ω Y0 (i + 1)).card at hq
      show Holds m' (B1 + (i + 1) * go31W n + q) _
      rw [hnext] at hq ⊢
      have := (nb q hq).1
      rw [i1W, ← Nat.add_assoc]
      exact this
    · change i' < i + 1 at hi''
      rcases Nat.lt_or_ge i' i with h' | h'
      · exact recs' i' h'
      · obtain rfl : i' = i := by omega
        refine ⟨ord, so, oc, fun q hq ↦ ?_⟩
        rw [hnext] at hq ⊢
        exact ⟨(nb q hq).2.1, (nb q hq).2.2⟩
    · simp only [go31Mu, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [go31Phi, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i < go31Depth ctx v j x0 ω Y0 + 1 by omega)]
      omega
  · obtain ⟨n166, n160, n161, n162, n163, n164, n165⟩ := no hlt
    have hactI : go31Act ctx v j x0 ω Y0 i = false := by
      simp only [go31Act, omActive, decide_eq_false_iff_not, not_and]
      intro _
      rw [homR]
      exact hlt
    refine ⟨(i, true), ⟨st', ready', hi, hact, n160, n161, n162, n163, n164, n165,
      fun h ↦ by simp at h, fun _ ↦ ⟨n166, hactI⟩,
      fun q hq ↦ by
        have hq' : q < (go31Lvl ctx v j x0 ω Y0 i).card := hq
        show Holds m' (B1 + i * go31W n + q) _
        exact go31_holds_frame (ids' q hq') f (by omega) (by unfold go31LevelW; omega),
      recs', frame'⟩, ?_, ?_⟩
    · simp only [go31Mu, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [go31Phi, ↓reduceIte, Bool.false_eq_true]
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i < go31Depth ctx v j x0 ω Y0 + 1 by omega)]
      omega

set_option maxHeartbeats 2000000 in

public theorem go31Down_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m0 m : Mem (wordWidth 96 n)}
    {S D N B1 DR0 : ℕ} (j : ℕ) (v : RoundPathView) (x0 : Fin n) (Y0 : Finset (Fin n))
    (hM : 0 < (viewRows (roundTag ctx.σ n) v).card)
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (U : Fin D → Fin S → Fin N)
    (hω : Go31Draws (viewRows (roundTag ctx.σ n) v).card ω U)
    (hN : N < 2 ^ wordWidth 96 n) (hY0 : Y0.card ≤ n) (hSn : shrinkS 25 8 n ≤ S)
    (bLo : regionBase n .rows + seg n ≤ B1)
    (bFit : B1 + (n + 1) * go31W n + 3 * n < 2 ^ wordWidth 96 n)
    (pLo : regionBase n .rows + seg n ≤ DR0) (dBelow : DR0 + D * S ≤ B1 + 3 * n)
    (pFit : DR0 + (n + 1) * S < 2 ^ wordWidth 96 n) (dFit : D < 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (mCell : Holds m0 172 (viewRows (roundTag ctx.σ n) v).card)
    (dCell : Holds m0 175 (ctx.E - 4 * ctx.Δ + j)) (sCell : Holds m0 dir31S S)
    (uCells : ∀ (i : Fin D) (t : Fin S), Holds m0 (DR0 + i * S + t) (U i t))
    (parCells : ∀ si, si < (omViewSlots ctx.σ v).length →
      m0 (BitVec.ofNat _ (regionBase n .rows + 2 + 3 * si)) =
        some (.word (bitWord _ (olvViewPar ctx.σ v si).1)) ∧
      Holds m0 (regionBase n .rows + 2 + 3 * si + 1) (olvViewPar ctx.σ v si).2.1 ∧
      Holds m0 (regionBase n .rows + 2 + 3 * si + 2) (olvViewPar ctx.σ v si).2.2)
    (start : Go31DownInv Ready ctx L j v x0 ω Y0 D B1 DR0 m0 (0, false) m) :
    MemSpec (go31DownLoop bfs) m fun c m' ↦ ∃ g',
      Go31DownInv Ready ctx L j v x0 ω Y0 D B1 DR0 m0 g' m' ∧
      g'.1 = go31Depth ctx v j x0 ω Y0 ∧
      c ≤ (∑ t ∈ Finset.range (go31Depth ctx v j x0 ω Y0 + 1),
        (go31LevelCost T n (go31Lvl ctx v j x0 ω Y0 t).card + 4)) + 3 := by
  have low := low_le_seg n
  have sl := seg_lt n
  unfold go31DownLoop
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ × Bool)
    (fun g m' ↦ Go31DownInv Ready ctx L j v x0 ω Y0 D B1 DR0 m0 g m')
    (go31Mu Y0.card) (go31Phi T ctx v j x0 ω Y0) (by omega) ?_ ?_ start) ?_
  · rintro ⟨i, b⟩ m' inv
    cases b with
    | false => exact ⟨_, inv.2.2.2.2.2.2.2.2.2.2.1 rfl⟩
    | true => exact ⟨_, (inv.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1⟩
  · rintro ⟨i, b⟩ m' w inv hw hz
    cases b with
    | true =>
      have h0 := (inv.2.2.2.2.2.2.2.2.2.2.2.1 rfl).1
      rw [Holds, hw] at h0
      exact absurd (Value.word.inj (Option.some.inj h0)) hz
    | false =>
      have h1 := inv.2.2.2.2.2.2.2.2.2.2.1 rfl
      by_cases hflag : shrinkB 25 8 < (go31Lvl ctx v j x0 ω Y0 i).card
      · exact go31Down_step hbfs j v x0 Y0 hM ω U hω hN hY0 hSn bLo bFit pLo dBelow pFit dFit hk mCell
          dCell sCell uCells parCells i inv hflag
      · simp only [hflag, ↓reduceIte] at h1
        rw [Holds, hw] at h1
        exact absurd (Value.word.inj (Option.some.inj h1)) hz
  · rintro c m' ⟨⟨i, b⟩, inv, hz, hc⟩
    have hact := inv.2.2.2.1
    have hinact : go31Act ctx v j x0 ω Y0 i = false := by
      cases b with
      | true => exact (inv.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2
      | false =>
        have h1 := inv.2.2.2.2.2.2.2.2.2.2.1 rfl
        have hB : ¬ shrinkB 25 8 < (go31Lvl ctx v j x0 ω Y0 i).card := by
          intro hB
          simp only [hB, ↓reduceIte] at h1
          rw [Holds, hz] at h1
          have := Value.word.inj (Option.some.inj h1)
          exact ofNat_word_ne_zero (w := wordWidth 96 n) (a := 1) (by norm_num) (by omega)
            this.symm
        simp only [go31Act, omActive, decide_eq_false_iff_not, not_and]
        intro h; exact absurd h hB
    have hdep : i = go31Depth ctx v j x0 ω Y0 :=
      le_antisymm (go31_le_depth ctx v j x0 ω Y0 hact)
        (Nat.find_min' (go31_exists_depth ctx v j x0 ω Y0) hinact)
    refine ⟨(i, b), inv, hdep, ?_⟩
    simp only [go31Phi, Bool.false_eq_true, ↓reduceIte] at hc
    rw [Finset.range_eq_Ico]
    exact hc

@[expose] public def go31ExpandBody : Stmt :=
  .seq (derefWordCell 129 0 134)
  (.seq (bumpCell 135 132 134 1)
  (.seq (derefWordCell 135 0 136)
  (.seq (bumpCell 135 133 134 1)
  (.seq (derefWordCell 135 0 137)
  (.seq (copyWordCell 137 138)
  (.seq (bumpCell 139 131 136 1)
  (.seq (copyWordCell 130 140)
  (.seq (moveWordsDown 138)
  (.seq (bumpCell 130 130 137 1)
  (.seq (addConstCell 129 129 1) (subConstCell 128 128 1)))))))))))

@[expose] public def go31ExpandProgram : Stmt := whileCell 128 go31ExpandBody

@[expose] public def go31Expand (ordv bs bl : ℕ → ℕ) (τ : List ℕ) : List ℕ :=
  τ.flatMap fun q ↦ (List.range (bl q)).map fun r ↦ ordv (bs q + r)

public theorem go31Expand_append (ordv bs bl : ℕ → ℕ) (a b : List ℕ) :
    go31Expand ordv bs bl (a ++ b) = go31Expand ordv bs bl a ++ go31Expand ordv bs bl b := by
  simp [go31Expand, List.flatMap_append]

public theorem go31Expand_length (ordv bs bl : ℕ → ℕ) (τ : List ℕ) :
    (go31Expand ordv bs bl τ).length = (τ.map bl).sum := by
  induction τ with
  | nil => simp [go31Expand]
  | cons q τ ih =>
    simp only [go31Expand, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.map_cons, List.sum_cons] at ih ⊢
    omega

public theorem go31Expand_eq (ord : List ℕ) (bs bl : ℕ → ℕ) (τ : List ℕ)
    (h : ∀ q ∈ τ, bs q + bl q ≤ ord.length) :
    go31Expand (fun r ↦ ord.getD r 0) bs bl τ =
      τ.flatMap fun q ↦ (ord.drop (bs q)).take (bl q) := by
  unfold go31Expand
  apply List.flatMap_congr
  intro q hq
  have hq' := h q hq
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro r h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [List.getD_eq_getElem _ _ (by omega)]

@[expose] public def Go31ExpInv {w : ℕ} (T U ORD BS BL n : ℕ) (ordv bs bl : ℕ → ℕ)
    (τ : List ℕ) (m0 : Mem w) (p : ℕ) (m : Mem w) : Prop :=
  p ≤ τ.length ∧ Holds m 128 (τ.length - p) ∧ Holds m 129 (T + p) ∧
  Holds m 130 (U + (go31Expand ordv bs bl (τ.take p)).length) ∧
  Holds m 131 ORD ∧ Holds m 132 BS ∧ Holds m 133 BL ∧
  PositionWords U (go31Expand ordv bs bl (τ.take p)) m ∧
  FrameOn (fun a ↦ (128 ≤ a ∧ a < 142) ∨ (U ≤ a ∧ a < U + n)) m0 m

public theorem go31_posWords_range {w base len : ℕ} {g : ℕ → ℕ} {m : Mem w}
    (h : ∀ j, j < len → m (BitVec.ofNat w (base + j)) = some (.word (BitVec.ofNat w (g j)))) :
    PositionWords base ((List.range len).map g) m := by
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  simpa using h j hj

public theorem go31_posWords_frame {w base : ℕ} {xs : List ℕ} {W : ℕ → Prop} {m m' : Mem w}
    (h : PositionWords base xs m) (f : FrameOn W m m')
    (off : ∀ j, j < xs.length → base + j < 2 ^ w ∧ ¬ W (base + j)) :
    PositionWords base xs m' := fun j hj ↦ (f.read (off j hj).1 (off j hj).2).trans (h j hj)

set_option maxHeartbeats 4000000 in

public theorem go31ExpandBody_spec {w T U ORD BS BL n K K' : ℕ} {ordv bs bl : ℕ → ℕ}
    {τ : List ℕ} {m0 m : Mem w} {p : ℕ} (big : 256 ≤ 2 ^ w)
    (tLo : 256 ≤ T) (uLo : 256 ≤ U) (uBelow : U + n ≤ ORD)
    (tOff : T + τ.length ≤ U ∨ U + n ≤ T) (bsOff : U + n ≤ BS) (blOff : U + n ≤ BL)
    (ordFit : ORD + K < 2 ^ w) (bsFit : BS + K' < 2 ^ w) (blFit : BL + K' < 2 ^ w)
    (tFit : T + τ.length < 2 ^ w) (uFit : U + n < 2 ^ w)
    (hlen : (go31Expand ordv bs bl τ).length ≤ n)
    (hτ : ∀ q ∈ τ, q < K') (hr : ∀ q ∈ τ, bs q + bl q ≤ K)
    (τCells : ∀ p, p < τ.length → Holds m0 (T + p) (τ.getD p 0))
    (ordCells : ∀ r, r < K → Holds m0 (ORD + r) (ordv r))
    (bsCells : ∀ q, q < K' → Holds m0 (BS + q) (bs q))
    (blCells : ∀ q, q < K' → Holds m0 (BL + q) (bl q))
    (hp : p < τ.length) (inv : Go31ExpInv T U ORD BS BL n ordv bs bl τ m0 (p + 0) m) :
    MemSpec go31ExpandBody m fun c m' ↦
      Go31ExpInv T U ORD BS BL n ordv bs bl τ m0 (p + 1) m' ∧
        c ≤ 80 + 36 * bl (τ.getD p 0) := by
  obtain ⟨-, c128, c129, c130, c131, c132, c133, words, fr⟩ := inv
  rw [Nat.add_zero] at c128 c129 c130 words
  set q := τ.getD p 0 with hqdef
  have hqmem : q ∈ τ := by rw [hqdef, List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _
  have hq := hτ q hqmem
  have hrq := hr q hqmem
  set A := go31Expand ordv bs bl (τ.take p) with hA
  have hsplit : go31Expand ordv bs bl (τ.take (p + 1)) =
      A ++ (List.range (bl q)).map fun r ↦ ordv (bs q + r) := by
    have hq2 : τ[p] = q := by rw [hqdef, List.getD_eq_getElem _ _ hp]
    rw [List.take_succ_eq_append_getElem hp, go31Expand_append, hA, hq2]
    simp [go31Expand]
  have hle : (go31Expand ordv bs bl (τ.take (p + 1))).length ≤ n := by
    have e := go31Expand_append ordv bs bl (τ.take (p + 1)) (τ.drop (p + 1))
    rw [List.take_append_drop] at e
    have := congrArg List.length e
    simp only [List.length_append] at this
    omega
  have hAl : A.length + bl q ≤ n := by rw [hsplit] at hle; simpa using hle
  have rdT : Holds m (T + p) q :=
    go31_holds_frame (τCells p hp) fr (by omega) (by omega)
  have rdBS : Holds m (BS + q) (bs q) := go31_holds_frame (bsCells q hq) fr (by omega) (by omega)
  have rdBL : Holds m (BL + q) (bl q) := go31_holds_frame (blCells q hq) fr (by omega) (by omega)
  unfold go31ExpandBody
  mstep derefWordCell_spec (p := T + p) (off := 0) c129 (by rw [Nat.add_zero]; exact rdT)
  mstep bumpCell_spec (mult := 1) (by vr_read c132) (by vr_read)
  mstep derefWordCell_spec (p := BS + 1 * q) (off := 0) (by vr_read) (by vr_read rdBS)
  mstep bumpCell_spec (mult := 1) (by vr_read c133) (by vr_read)
  mstep derefWordCell_spec (p := BL + 1 * q) (off := 0) (by vr_read) (by vr_read rdBL)
  mstep copyWordCell_spec (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read c131) (by vr_read)
  mstep copyWordCell_spec (by vr_read c130)
  refine MemSpec.bind (moveWordsDown_spec (C := 138) (src := ORD + 1 * bs q)
    (dst := U + A.length) (len := bl q) (v := fun r ↦ BitVec.ofNat w (ordv (bs q + r)))
    (by omega) (by omega) (by omega) (by vr_read) (by vr_read) (by vr_read)
    (fun r hr' ↦ by
      have := go31_holds_frame (ordCells (bs q + r) (by omega)) fr (by omega) (by omega)
      rw [Nat.one_mul, Nat.add_assoc]
      vr_read this)) ?_
  rintro c₁ m₁ ⟨moved, keep, same, cost⟩
  have h128 : Holds m₁ 128 (τ.length - p) := by
    show m₁ _ = _
    rw [same.read (i := 128) (by omega) (Nat.zero_le _) (by omega)]
    vr_read c128
  have h129 : Holds m₁ 129 (T + p) := by
    show m₁ _ = _
    rw [same.read (i := 129) (by omega) (Nat.zero_le _) (by omega)]
    vr_read c129
  have h130 : Holds m₁ 130 (U + A.length) := by
    show m₁ _ = _
    rw [same.read (i := 130) (by omega) (Nat.zero_le _) (by omega)]
    vr_read c130
  have h131 : Holds m₁ 131 ORD := by
    show m₁ _ = _
    rw [same.read (i := 131) (by omega) (Nat.zero_le _) (by omega)]
    vr_read c131
  have h132 : Holds m₁ 132 BS := by
    show m₁ _ = _
    rw [same.read (i := 132) (by omega) (Nat.zero_le _) (by omega)]
    vr_read c132
  have h133 : Holds m₁ 133 BL := by
    show m₁ _ = _
    rw [same.read (i := 133) (by omega) (Nat.zero_le _) (by omega)]
    vr_read c133
  have h137 : Holds m₁ 137 (bl q) := by
    show m₁ _ = _
    rw [same.read (i := 137) (by omega) (Nat.zero_le _) (by omega)]
    vr_read
  mstep bumpCell_spec (dst := 130) (mult := 1) h130 h137
  mstep addConstCell_spec (dst := 129) (k := 1) (by vr_read h129)
  mlast subConstCell_spec (dst := 128) (k := 1) (by vr_read h128)
  refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [hsplit]
    simp only [List.length_append, List.length_map, List.length_range, Nat.one_mul]
    vr_val
  · vr_read h131
  · vr_read h132
  · vr_read h133
  · rw [hsplit]
    refine positionWords_append ?_ ?_
    · intro jj hjj
      simp (disch := omega) only [cellUpdate_other]
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]
      simp (disch := omega) only [cellUpdate_other]
      exact words jj hjj
    · intro jj hjj
      simp only [List.length_map, List.length_range] at hjj
      simp (disch := omega) only [cellUpdate_other]
      simpa using moved jj hjj
  · intro a fa wa
    simp (disch := omega) only [cellUpdate_other]
    rcases Nat.lt_or_ge a 128 with ha | ha
    · rw [same.read fa (Nat.zero_le _) (by omega)]
      simp (disch := omega) only [cellUpdate_other]
      exact fr.read fa wa
    · rw [keep.read fa (by omega) (by omega)]
      simp (disch := omega) only [cellUpdate_other]
      exact fr.read fa wa

set_option maxHeartbeats 2000000 in

public theorem go31Expand_spec {w T U ORD BS BL n K K' : ℕ} {ordv bs bl : ℕ → ℕ}
    {τ : List ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (tLo : 256 ≤ T) (uLo : 256 ≤ U) (uBelow : U + n ≤ ORD)
    (tOff : T + τ.length ≤ U ∨ U + n ≤ T) (bsOff : U + n ≤ BS) (blOff : U + n ≤ BL)
    (ordFit : ORD + K < 2 ^ w) (bsFit : BS + K' < 2 ^ w) (blFit : BL + K' < 2 ^ w)
    (tFit : T + τ.length < 2 ^ w) (uFit : U + n < 2 ^ w)
    (hlen : (go31Expand ordv bs bl τ).length ≤ n)
    (hτ : ∀ q ∈ τ, q < K') (hr : ∀ q ∈ τ, bs q + bl q ≤ K)
    (c128 : Holds m 128 τ.length) (c129 : Holds m 129 T) (c130 : Holds m 130 U)
    (c131 : Holds m 131 ORD) (c132 : Holds m 132 BS) (c133 : Holds m 133 BL)
    (τCells : ∀ p, p < τ.length → Holds m (T + p) (τ.getD p 0))
    (ordCells : ∀ r, r < K → Holds m (ORD + r) (ordv r))
    (bsCells : ∀ q, q < K' → Holds m (BS + q) (bs q))
    (blCells : ∀ q, q < K' → Holds m (BL + q) (bl q)) :
    MemSpec go31ExpandProgram m fun c m' ↦
      PositionWords U (go31Expand ordv bs bl τ) m' ∧
      Holds m' 130 (U + (go31Expand ordv bs bl τ).length) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 142) ∨ (U ≤ a ∧ a < U + n)) m m' ∧
      c ≤ 84 * τ.length + 36 * (go31Expand ordv bs bl τ).length + 3 := by
  have hlenτ : τ.length < 2 ^ w := by omega
  unfold go31ExpandProgram
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun p m' ↦ Go31ExpInv T U ORD BS BL n ordv bs bl τ m p m')
    (fun p ↦ τ.length - p) (fun p ↦ 84 * (τ.length - p) + 36 * ((τ.drop p).map bl).sum)
    (by omega) (fun p m' inv ↦ ⟨_, inv.2.1⟩) ?_
    (g := 0) ⟨Nat.zero_le _, by simpa using c128, by simpa using c129,
      by simpa [go31Expand] using c130,
      c131, c132, c133, by intro j hj; simp [go31Expand] at hj, FrameOn.refl _ _⟩) ?_
  · intro p m' v inv hv hz
    have hp : p < τ.length := by
      by_contra hge
      have h0 := inv.2.1
      rw [show τ.length - p = 0 by omega, Holds, hv] at h0
      exact hz (Value.word.inj (Option.some.inj h0))
    refine MemSpec.mono (go31ExpandBody_spec (K := K) (K' := K') big tLo uLo uBelow tOff bsOff
      blOff ordFit bsFit blFit tFit uFit hlen hτ hr τCells ordCells bsCells blCells hp
      (by rw [Nat.add_zero]; exact inv)) ?_
    rintro c m'' ⟨inv', hc⟩
    refine ⟨p + 1, inv', by omega, ?_⟩
    rw [List.drop_eq_getElem_cons hp, List.map_cons, List.sum_cons,
      ← List.getD_eq_getElem _ 0 hp]
    omega
  · rintro c m' ⟨p, inv, hz, hc⟩
    have hp : p = τ.length := by
      obtain ⟨hle, h0, -⟩ := inv
      by_contra hne
      rw [Holds, hz] at h0
      exact ofNat_word_ne_zero (w := w) (a := τ.length - p) (by omega) (by omega)
        (Value.word.inj (Option.some.inj h0)).symm
    subst hp
    obtain ⟨-, -, -, h130, -, -, -, words, fr⟩ := inv
    rw [List.take_length] at h130 words
    refine ⟨words, h130, fr, ?_⟩
    rw [go31Expand_length]
    simp only [Nat.sub_zero, List.drop_zero] at hc
    omega

@[expose] public def go31UpBody : Stmt :=
  .seq (copyWordCell 161 128)
  (.seq (copyWordCell 162 129)
  (.seq (copyWordCell 163 130)
  (.seq (bumpCell 132 160 dir74N 1)
  (.seq (bumpCell 133 160 dir74N 2)
  (.seq (subCells 160 160 164)
  (.seq (bumpCell 131 160 dir74N 6)
  (.seq (addConstCell 131 131 8)
  (.seq go31ExpandProgram
  (.seq (subCells 161 130 163)
  (.seq (copyWordCell 162 142)
  (.seq (copyWordCell 163 162)
  (.seq (copyWordCell 142 163) (subConstCell 165 165 1)))))))))))))

@[expose] public def go31UpLoop : Stmt := whileCell 165 go31UpBody

@[expose] public def go31Bs {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) (k q : ℕ) : ℕ :=
  omStart (labm k) (omRank x0 (Ym k) (ords k)) (((Ym (k + 1)).sort (· ≤ ·)).getD q x0)

@[expose] public def go31Bl {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (k q : ℕ) : ℕ :=
  (blockK (labm k) (Ym k) (((Ym (k + 1)).sort (· ≤ ·)).getD q x0)).card

@[expose] public def go31UpStep {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) (k : ℕ) (τ : List ℕ) : List ℕ :=
  τ.flatMap fun q ↦ ((ords k).drop (go31Bs x0 Ym labm ords k q)).take (go31Bl x0 Ym labm k q)

@[expose] public def Go31LevelOk {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) (k : ℕ) : Prop :=
  IsStableOrder (go31Key (Ym k) x0 (labm k)) (Ym k).card (ords k) ∧
    repsK (omChoices x0) (labm k) (Ym k) = Ym (k + 1)

public theorem go31_upStep_math {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) (k : ℕ) (ok : Go31LevelOk x0 Ym labm ords k)
    (τ : List ℕ) (hτ : ∀ q ∈ τ, q < (Ym (k + 1)).card)
    (hnd : (τ.map fun j ↦ ((Ym (k + 1)).sort (· ≤ ·)).getD j x0).Nodup)
    (hfs : (τ.map fun j ↦ ((Ym (k + 1)).sort (· ≤ ·)).getD j x0).toFinset = Ym (k + 1)) :
    (∀ q ∈ τ, go31Bs x0 Ym labm ords k q + go31Bl x0 Ym labm k q ≤ (Ym k).card) ∧
    ((go31UpStep x0 Ym labm ords k τ).map fun j ↦ ((Ym k).sort (· ≤ ·)).getD j x0).Nodup ∧
    ((go31UpStep x0 Ym labm ords k τ).map fun j ↦ ((Ym k).sort (· ≤ ·)).getD j x0).toFinset =
      Ym k ∧
    (∀ q ∈ go31UpStep x0 Ym labm ords k τ, q < (Ym k).card) := by
  obtain ⟨hord, hreps⟩ := ok
  have hkey : ∀ j < (Ym k).card, go31Key (Ym k) x0 (labm k) j =
      labm k (((Ym k).sort (· ≤ ·)).getD j x0) := fun j _ ↦ go31Key_eq _ _ _ j
  have hmemY : ∀ q, q < (Ym (k + 1)).card →
      ((Ym (k + 1)).sort (· ≤ ·)).getD q x0 ∈ Ym k := by
    intro q hq
    have hl : q < ((Ym (k + 1)).sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hq
    rw [List.getD_eq_getElem _ _ hl]
    have h1 := (Finset.mem_sort _).mp (List.getElem_mem hl)
    have hsub : Ym (k + 1) ⊆ Ym k := hreps ▸ repsK_subset _ _ _
    exact hsub h1
  refine ⟨fun q hq ↦ (olv_run_interval hkey hord (hmemY q (hτ q hq))).1, ?_, ?_, ?_⟩
  · have hexp := om_expand_positions x0 (labm k) (Ym k) hkey hord
      (fun q ↦ (go31Bs x0 Ym labm ords k q, go31Bl x0 Ym labm k q))
      (fun q hq ↦ by rw [hreps] at hq ⊢; rfl) τ (fun q hq ↦ by rw [hreps]; exact hτ q hq)
    rw [hreps] at hexp
    have hperm := permK_expand (omChoices x0) (labm k) (Ym k) _
      ⟨hnd, by rw [hfs, hreps]⟩
    unfold go31UpStep
    rw [hexp]
    exact hperm.1
  · have hexp := om_expand_positions x0 (labm k) (Ym k) hkey hord
      (fun q ↦ (go31Bs x0 Ym labm ords k q, go31Bl x0 Ym labm k q))
      (fun q hq ↦ by rw [hreps] at hq ⊢; rfl) τ (fun q hq ↦ by rw [hreps]; exact hτ q hq)
    rw [hreps] at hexp
    have hperm := permK_expand (omChoices x0) (labm k) (Ym k) _
      ⟨hnd, by rw [hfs, hreps]⟩
    unfold go31UpStep
    rw [hexp]
    exact hperm.2
  · intro q hq
    obtain ⟨q', -, hq'⟩ := List.mem_flatMap.mp hq
    have hmem := List.mem_of_mem_drop (List.mem_of_mem_take hq')
    exact List.mem_range.mp (hord.1.mem_iff.mp hmem)

@[expose] public def Go31UpInv {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) (Lm B0 TA TB : ℕ)
    (m0 : Mem (wordWidth 96 n)) (c : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  c ≤ Lm ∧ Holds m 165 c ∧ Holds m 160 (B0 + c * go31W n) ∧ Holds m 164 (go31W n) ∧
  ∃ (T U : ℕ) (τ : List ℕ), ((T = TA ∧ U = TB) ∨ (T = TB ∧ U = TA)) ∧
    Holds m 161 τ.length ∧ Holds m 162 T ∧ Holds m 163 U ∧ PositionWords T τ m ∧
    omUpLoop (go31UpStep x0 Ym labm ords) c τ =
      omUpLoop (go31UpStep x0 Ym labm ords) Lm (List.range (Ym Lm).card) ∧
    (τ.map fun j ↦ ((Ym c).sort (· ≤ ·)).getD j x0).Nodup ∧
    (τ.map fun j ↦ ((Ym c).sort (· ≤ ·)).getD j x0).toFinset = Ym c ∧
    (∀ q ∈ τ, q < (Ym c).card) ∧
    FrameOn (fun a ↦ (128 ≤ a ∧ a < 166) ∨ (TA ≤ a ∧ a < TA + n) ∨ (TB ≤ a ∧ a < TB + n)) m0 m

@[expose] public def Go31Cells {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) (B0 k : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ t, t < (Ym k).card → Holds m (B0 + k * go31W n + 6 * n + 8 + t) ((ords k).getD t 0)) ∧
  (∀ q, q < (Ym (k + 1)).card →
    Holds m (B0 + k * go31W n + go31W n + n + q) (go31Bs x0 Ym labm ords k q) ∧
    Holds m (B0 + k * go31W n + go31W n + 2 * n + q) (go31Bl x0 Ym labm k q))

@[expose] public def go31UpPhi {n : ℕ} (Ym : ℕ → Finset (Fin n)) (c : ℕ) : ℕ :=
  ∑ k ∈ Finset.range c, (84 * (Ym (k + 1)).card + 36 * (Ym k).card + 87)

public theorem go31_len_of_nodup {n : ℕ} {Y : Finset (Fin n)} {g : ℕ → Fin n} {τ : List ℕ}
    (hnd : (τ.map g).Nodup) (hfs : (τ.map g).toFinset = Y) : τ.length = Y.card := by
  rw [← hfs, List.toFinset_card_of_nodup hnd, List.length_map]

set_option maxHeartbeats 8000000 in

public theorem go31UpBody_spec {n : ℕ} {x0 : Fin n} {Ym : ℕ → Finset (Fin n)}
    {labm : ℕ → Fin n → ℕ} {ords : ℕ → List ℕ} {Lm B0 TA TB : ℕ}
    {m0 m : Mem (wordWidth 96 n)} {c : ℕ}
    (tLo : 256 ≤ TA) (tab : TA + n ≤ TB) (tbB : TB + n ≤ B0)
    (bFit : B0 + (Lm + 1) * go31W n + 3 * n < 2 ^ wordWidth 96 n)
    (hYn : ∀ k, k ≤ Lm → (Ym k).card ≤ n)
    (ok : ∀ k, k < Lm → Go31LevelOk x0 Ym labm ords k)
    (cells : ∀ k, k < Lm → Go31Cells x0 Ym labm ords B0 k m0)
    (nCell : Holds m0 dir74N n)
    (inv : Go31UpInv x0 Ym labm ords Lm B0 TA TB m0 (c + 1) m) :
    MemSpec go31UpBody m fun k m' ↦ Go31UpInv x0 Ym labm ords Lm B0 TA TB m0 c m' ∧
      k + 4 + go31UpPhi Ym c ≤ go31UpPhi Ym (c + 1) := by
  have hN : dir74N = 193 := rfl
  rw [hN] at nCell
  have big : 256 ≤ 2 ^ wordWidth 96 n := by omega
  obtain ⟨hc, c165, c160, c164, T, U, τ, hTU, c161, c162, c163, words, hloop, hnd, hfs, hτ,
    fr⟩ := inv
  set W := go31W n with hWdef
  have hW : W = 12 * n + 16 := rfl
  have hcL : c < Lm := by omega
  have cW : (c + 1) * W = c * W + W := Nat.succ_mul _ _
  have c1W : (c + 1) * W ≤ Lm * W := Nat.mul_le_mul_right _ hcL
  have LW : (Lm + 1) * W = Lm * W + W := Nat.succ_mul _ _
  obtain ⟨hr, hnd', hfs', hτ'⟩ := go31_upStep_math x0 Ym labm ords c (ok c hcL) τ hτ hnd hfs
  have hlenτ := go31_len_of_nodup hnd hfs
  have hlenτ' := go31_len_of_nodup hnd' hfs'
  have hYc := hYn c (by omega)
  have hYc1 := hYn (c + 1) (by omega)
  obtain ⟨ordC, blkC⟩ := cells c hcL
  have hordlen := (ok c hcL).1.length
  have heq := go31Expand_eq (ords c) (go31Bs x0 Ym labm ords c) (go31Bl x0 Ym labm c) τ
    (fun q hq ↦ by rw [hordlen]; exact hr q hq)
  have hlenE : (go31Expand (fun r ↦ (ords c).getD r 0) (go31Bs x0 Ym labm ords c)
      (go31Bl x0 Ym labm c) τ).length = (Ym c).card := by
    rw [heq]; exact hlenτ'
  have rd : ∀ a v, Holds m0 a v → a < 2 ^ wordWidth 96 n →
      (a < 128 ∨ (166 ≤ a ∧ a < TA) ∨ (TA + n ≤ a ∧ a < TB) ∨ TB + n ≤ a) → Holds m a v :=
    fun a v h fa ha ↦ go31_holds_frame h fr fa (by omega)
  have nCell' := rd _ _ nCell (by omega) (by omega)
  unfold go31UpBody
  rw [hN]
  mstep copyWordCell_spec (by vr_read c161)
  mstep copyWordCell_spec (by vr_read c162)
  mstep copyWordCell_spec (by vr_read c163)
  mstep bumpCell_spec (mult := 1) (by vr_read c160) (by vr_read nCell')
  mstep bumpCell_spec (mult := 2) (by vr_read c160) (by vr_read nCell')
  mstep subCells_spec (by vr_read c160) (by vr_read c164)
  mstep bumpCell_spec (mult := 6) (by vr_read) (by vr_read nCell')
  mstep addConstCell_spec (k := 8) (by vr_read)
  have hT : T = TA ∨ T = TB := by omega
  refine MemSpec.bind (go31Expand_spec (T := T) (U := U) (ORD := B0 + c * W + 6 * n + 8)
    (BS := B0 + c * W + W + n) (BL := B0 + c * W + W + 2 * n) (n := n) (K := (Ym c).card)
    (K' := (Ym (c + 1)).card) (ordv := fun r ↦ (ords c).getD r 0)
    (bs := go31Bs x0 Ym labm ords c) (bl := go31Bl x0 Ym labm c) (τ := τ) big
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hτ hr
    (by vr_read) (by vr_read) (by vr_read) (by vr_val) (by vr_val) (by vr_val)
    (fun p hp ↦ by
      have := words p hp
      rw [List.getD_eq_getElem _ _ hp]
      vr_read this)
    (fun r hr' ↦ by vr_read (rd _ _ (ordC r hr') (by omega) (by omega)))
    (fun q hq ↦ by vr_read (rd _ _ (blkC q hq).1 (by omega) (by omega)))
    (fun q hq ↦ by vr_read (rd _ _ (blkC q hq).2 (by omega) (by omega)))) ?_
  rintro k₁ m₁ ⟨outs, end130, frE, costE⟩
  rw [hlenE] at end130 costE
  rw [heq] at outs
  have e160 : Holds m₁ 160 (B0 + c * W) := go31_holds_frame (by vr_val) frE (by omega) (by omega)
  have e162 : Holds m₁ 162 T := go31_holds_frame (by vr_read c162) frE (by omega) (by omega)
  have e163 : Holds m₁ 163 U := go31_holds_frame (by vr_read c163) frE (by omega) (by omega)
  have e164 : Holds m₁ 164 W := go31_holds_frame (by vr_read c164) frE (by omega) (by omega)
  have e165 : Holds m₁ 165 (c + 1) := go31_holds_frame (by vr_read c165) frE (by omega)
    (by omega)
  mstep subCells_spec (a := U + (Ym c).card) (b := U) end130 e163
  mstep copyWordCell_spec (by vr_read e162)
  mstep copyWordCell_spec (by vr_read e163)
  mstep copyWordCell_spec (by vr_read)
  mlast subConstCell_spec (k := 1) (by vr_read e165)
  refine ⟨⟨by omega, by vr_val, ?_, ?_, U, T, go31UpStep x0 Ym labm ords c τ, by omega, ?_,
    by vr_read, by vr_read, ?_, ?_, hnd', hfs', hτ', ?_⟩, ?_⟩
  · vr_read e160
  · vr_read e164
  · rw [hlenτ']; vr_val
  · intro p hp
    have := outs p hp
    simp (disch := omega) only [cellUpdate_other]
    exact this
  · rw [← hloop]; rfl
  · intro a fa wa
    simp (disch := omega) only [cellUpdate_other]
    rw [frE.read fa (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    exact fr.read fa wa
  · simp only [go31UpPhi, Finset.sum_range_succ]
    omega

set_option maxHeartbeats 2000000 in

public theorem go31Up_spec {n : ℕ} {x0 : Fin n} {Ym : ℕ → Finset (Fin n)}
    {labm : ℕ → Fin n → ℕ} {ords : ℕ → List ℕ} {Lm B0 TA TB : ℕ}
    {m0 m : Mem (wordWidth 96 n)}
    (tLo : 256 ≤ TA) (tab : TA + n ≤ TB) (tbB : TB + n ≤ B0)
    (bFit : B0 + (Lm + 1) * go31W n + 3 * n < 2 ^ wordWidth 96 n)
    (hYn : ∀ k, k ≤ Lm → (Ym k).card ≤ n)
    (ok : ∀ k, k < Lm → Go31LevelOk x0 Ym labm ords k)
    (cells : ∀ k, k < Lm → Go31Cells x0 Ym labm ords B0 k m0)
    (nCell : Holds m0 dir74N n)
    (start : Go31UpInv x0 Ym labm ords Lm B0 TA TB m0 Lm m) :
    MemSpec go31UpLoop m fun k m' ↦ Go31UpInv x0 Ym labm ords Lm B0 TA TB m0 0 m' ∧
      k ≤ go31UpPhi Ym Lm + 3 := by
  have LW : Lm ≤ (Lm + 1) * go31W n := by
    have : 1 ≤ go31W n := by unfold go31W; omega
    nlinarith
  unfold go31UpLoop
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun c m' ↦ Go31UpInv x0 Ym labm ords Lm B0 TA TB m0 c m') id (go31UpPhi Ym)
    (by omega) (fun c m' inv ↦ ⟨_, inv.2.1⟩) ?_ start) ?_
  · intro c m' v inv hv hz
    cases c with
    | zero =>
      have h0 := inv.2.1
      rw [Holds, hv] at h0
      exact absurd (Value.word.inj (Option.some.inj h0)) (by simpa using hz)
    | succ c =>
      refine MemSpec.mono (go31UpBody_spec tLo tab tbB bFit hYn ok cells nCell inv) ?_
      rintro k m'' ⟨inv', hk⟩
      exact ⟨c, inv', by simp, hk⟩
  · rintro k m' ⟨c, inv, hz, hk⟩
    have hc0 : c = 0 := by
      by_contra hne
      have h0 := inv.2.1
      rw [Holds, hz] at h0
      exact ofNat_word_ne_zero (w := wordWidth 96 n) (a := c) (by omega) (by have := inv.1; omega)
        (Value.word.inj (Option.some.inj h0)).symm
    subst hc0
    exact ⟨inv, hk⟩

@[expose] public def go31IotaBody : Stmt :=
  .seq (storeWordDeref 130 129 0)
  (.seq (addConstCell 129 129 1) (.seq (addConstCell 130 130 1) (subConstCell 128 128 1)))

@[expose] public def go31IotaProgram : Stmt :=
  .seq (storeConstCell 0 130) (whileCell 128 go31IotaBody)

set_option maxHeartbeats 1000000 in
public theorem go31Iota_spec {w A K : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w) (aLo : 256 ≤ A)
    (fits : A + K < 2 ^ w) (kCell : Holds m 128 K) (aCell : Holds m 129 A) :
    MemSpec go31IotaProgram m fun c m' ↦
      (∀ p, p < K → Holds m' (A + p) p) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (A ≤ a ∧ a < A + K)) m m' ∧ c ≤ 29 * K + 6 := by
  unfold go31IotaProgram
  mstep storeConstCell_spec (k := 0) (dst := 130)
  refine MemSpec.mono (MemSpec.countdown_const (c := 25)
    (fun i m' ↦ i ≤ K ∧ Holds m' 128 i ∧ Holds m' 129 (A + (K - i)) ∧ Holds m' 130 (K - i) ∧
      (∀ p, p < K - i → Holds m' (A + p) p) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (A ≤ a ∧ a < A + K)) m m') (by omega) ?_ ?_
    (N := K) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, hv, done, fr⟩
    unfold go31IotaBody
    mstep storeWordDeref_spec (p := A + (K - (i + 1))) (off := 0) hv hp
    mstep addConstCell_spec (by vr_read hp)
    mstep addConstCell_spec (by vr_read hv)
    mlast subConstCell_spec (by vr_read hc)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, fun p hp' ↦ ?_, by vr_frame⟩, by omega⟩
    by_cases hpp : p = K - (i + 1)
    · subst hpp; vr_read
    · have := done p (by omega)
      vr_read this
  · refine ⟨le_rfl, by vr_read kCell, by vr_read (by simpa using aCell), by vr_val,
      fun p hp ↦ by omega, by vr_frame⟩
  · rintro c m' ⟨⟨-, -, -, -, done, fr⟩, hc⟩
    exact ⟨fun p hp ↦ done p (by omega), fr, by omega⟩

@[expose] public def go31ParBody : Stmt :=
  .seq (derefWordCell 129 1 131) (.seq (storeWordDeref 131 130 0)
  (.seq (derefWordCell 129 2 131) (.seq (storeWordDeref 131 130 1)
  (.seq (derefWordCell 129 3 131) (.seq (storeWordDeref 131 130 2)
  (.seq (addConstCell 129 129 4) (.seq (addConstCell 130 130 3) (subConstCell 128 128 1))))))))

@[expose] public def go31ParProgram : Stmt := whileCell 128 go31ParBody

set_option maxHeartbeats 2000000 in
public theorem go31Par_spec {w FT SP F : ℕ} {par : ℕ → BitVec w × ℕ × ℕ} {m : Mem w}
    (big : 256 ≤ 2 ^ w) (spLo : 256 ≤ SP) (below : SP + 3 * F ≤ FT) (fits : FT + 4 * F < 2 ^ w)
    (fCell : Holds m 128 F) (ftCell : Holds m 129 FT) (spCell : Holds m 130 SP)
    (cells : ∀ f, f < F → m (BitVec.ofNat w (FT + 4 * f + 1)) = some (.word (par f).1) ∧
      Holds m (FT + 4 * f + 2) (par f).2.1 ∧ Holds m (FT + 4 * f + 3) (par f).2.2) :
    MemSpec go31ParProgram m fun c m' ↦
      (∀ f, f < F → m' (BitVec.ofNat w (SP + 3 * f)) = some (.word (par f).1) ∧
        Holds m' (SP + 3 * f + 1) (par f).2.1 ∧ Holds m' (SP + 3 * f + 2) (par f).2.2) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 132) ∨ (SP ≤ a ∧ a < SP + 3 * F)) m m' ∧
      c ≤ 70 * F + 3 := by
  unfold go31ParProgram
  refine MemSpec.mono (MemSpec.countdown_const (c := 66)
    (fun i m' ↦ i ≤ F ∧ Holds m' 128 i ∧ Holds m' 129 (FT + 4 * (F - i)) ∧
      Holds m' 130 (SP + 3 * (F - i)) ∧
      (∀ f, f < F - i → m' (BitVec.ofNat w (SP + 3 * f)) = some (.word (par f).1) ∧
        Holds m' (SP + 3 * f + 1) (par f).2.1 ∧ Holds m' (SP + 3 * f + 2) (par f).2.2) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 132) ∨ (SP ≤ a ∧ a < SP + 3 * F)) m m') (by omega) ?_ ?_
    (N := F) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, hq, done, fr⟩
    set f := F - (i + 1) with hf
    obtain ⟨p0, p1, p2⟩ := cells f (by omega)
    have r0 := (fr.read (by omega) (by omega)).trans p0
    have r1 := go31_holds_frame p1 fr (by omega) (by omega)
    have r2 := go31_holds_frame p2 fr (by omega) (by omega)
    unfold go31ParBody
    mstep derefWordCell_spec (p := FT + 4 * f) (off := 1) hp (by exact r0)
    mstep storeWordDeref_spec (p := SP + 3 * f) (off := 0) (by vr_read) (by vr_read hq)
    mstep derefWordCell_spec (p := FT + 4 * f) (off := 2) (by vr_read hp) (by vr_read r1)
    mstep storeWordDeref_spec (p := SP + 3 * f) (off := 1) (by vr_read) (by vr_read hq)
    mstep derefWordCell_spec (p := FT + 4 * f) (off := 3) (by vr_read hp) (by vr_read r2)
    mstep storeWordDeref_spec (p := SP + 3 * f) (off := 2) (by vr_read) (by vr_read hq)
    mstep addConstCell_spec (by vr_read hp)
    mstep addConstCell_spec (by vr_read hq)
    mlast subConstCell_spec (by vr_read hc)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, fun g hg ↦ ?_, by vr_frame⟩, by omega⟩
    by_cases hgg : g = f
    · subst hgg
      refine ⟨by vr_read, by vr_read, by vr_read⟩
    · obtain ⟨d0, d1, d2⟩ := done g (by omega)
      exact ⟨by vr_read d0, by vr_read d1, by vr_read d2⟩
  · refine ⟨le_rfl, fCell, by simpa using ftCell, by simpa using spCell, fun g hg ↦ by omega,
      FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, done, fr⟩, hc⟩
    exact ⟨fun f hf ↦ done f (by omega), fr, by omega⟩

@[expose] public def go31OutBody : Stmt :=
  .seq (derefWordCell 129 0 132)
  (.seq (storeWordDeref 132 130 0)
  (.seq (bumpCell 133 134 132 1)
  (.seq (storeWordDeref 131 133 0)
  (.seq (addConstCell 129 129 1)
  (.seq (addConstCell 130 130 1)
  (.seq (addConstCell 131 131 1) (subConstCell 128 128 1)))))))

@[expose] public def go31OutProgram : Stmt := whileCell 128 go31OutBody

set_option maxHeartbeats 2000000 in

public theorem go31Out_spec {w T OUT n : ℕ} {l : List ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (tLo : 256 ≤ T) (oLo : 256 ≤ OUT) (tOff : T + n ≤ OUT) (fits : OUT + 2 * n < 2 ^ w)
    (hl : l.length = n) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n)
    (c128 : Holds m 128 n) (c129 : Holds m 129 T) (c130 : Holds m 130 OUT) (c131 : Holds m 131 0)
    (c134 : Holds m 134 (OUT + n)) (words : PositionWords T l m) :
    MemSpec go31OutProgram m fun c m' ↦
      (∀ r (h : r < l.length), Holds m' (OUT + r) l[r] ∧ Holds m' (OUT + n + l[r]) r) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 135) ∨ (OUT ≤ a ∧ a < OUT + 2 * n)) m m' ∧
      c ≤ 60 * n + 3 := by
  unfold go31OutProgram
  refine MemSpec.mono (MemSpec.countdown_const (c := 56)
    (fun i m' ↦ i ≤ n ∧ Holds m' 128 i ∧ Holds m' 129 (T + (n - i)) ∧
      Holds m' 130 (OUT + (n - i)) ∧ Holds m' 131 (n - i) ∧ Holds m' 134 (OUT + n) ∧
      (∀ r (h : r < l.length), r < n - i →
        Holds m' (OUT + r) l[r] ∧ Holds m' (OUT + n + l[r]) r) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 135) ∨ (OUT ≤ a ∧ a < OUT + 2 * n)) m m') (by omega) ?_ ?_
    (N := n) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, ho, hr, h134, done, fr⟩
    set r := n - (i + 1) with hrdef
    have hrl : r < l.length := by omega
    have hx := hlt _ (List.getElem_mem hrl)
    have rdT : m₁ (BitVec.ofNat w (T + r + 0)) = some (.word (BitVec.ofNat w l[r])) := by
      rw [Nat.add_zero]
      exact go31_holds_frame (words r hrl) fr (by omega) (by omega)
    unfold go31OutBody
    mstep derefWordCell_spec hp rdT
    mstep storeWordDeref_spec (p := OUT + r) (off := 0) (by vr_read) (by vr_read ho)
    mstep bumpCell_spec (mult := 1) (by vr_read h134) (by vr_read)
    mstep storeWordDeref_spec (p := OUT + n + 1 * l[r]) (off := 0) (by vr_read hr) (by vr_read)
    mstep addConstCell_spec (by vr_read hp)
    mstep addConstCell_spec (by vr_read ho)
    mstep addConstCell_spec (by vr_read hr)
    mlast subConstCell_spec (by vr_read hc)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, by vr_read h134,
      fun r' hr' hr'' ↦ ?_, by vr_frame⟩, by omega⟩
    by_cases hrr : r' = r
    · subst hrr
      refine ⟨by vr_read, by simp only [Nat.one_mul] at *; vr_read⟩
    · have hne : l[r'] ≠ l[r] := fun e ↦ hrr ((hnd.getElem_inj_iff).mp e)
      have hx' := hlt _ (List.getElem_mem hr')
      obtain ⟨d0, d1⟩ := done r' hr' (by omega)
      refine ⟨by vr_read d0, ?_⟩
      have : OUT + n + l[r'] ≠ OUT + n + 1 * l[r] := by omega
      vr_read d1
  · refine ⟨le_rfl, c128, by simpa using c129, by simpa using c130, by simpa using c131, c134,
      fun r _ h ↦ by omega, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, -, done, fr⟩, hc⟩
    exact ⟨fun r h ↦ done r h (by omega), fr, by omega⟩

@[expose] public def go31TopBits {n : ℕ} (ctx : Section74Context n) (jr : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (v : RoundPathView)
    (k : Fin (viewRows (roundTag ctx.σ n) v).card) : Bool :=
  raw (roundTableIndex jr (omViewIdx ctx.σ n v k))

public theorem go31_topLabels_iff {n : ℕ} (ctx : Section74Context n)
    (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) {idx : List (Fin ((2 * ctx.σ + 1) * n))} {rows : List (Fin n → Bool)}
    (h : SampleRowList (viewSample ctx.tag (view74Draw ctx jr raw) v) (ctx.rowMatrix jr) idx rows)
    (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x = refineMembershipRows (fun _ ↦ 0) rows y ↔
      topKey (omViewRow ctx.point ctx.kind (ctx.radius jr) ctx.σ v) (go31TopBits ctx jr raw v) x =
        topKey (omViewRow ctx.point ctx.kind (ctx.radius jr) ctx.σ v)
          (go31TopBits ctx jr raw v) y := by
  refine om_topLabels_iff _ _ rows (fun r ↦ ?_) x y
  rw [h.rows_eq, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hs := (h.mem_iff i).mp hi
    simp only [viewSample, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hmem, hdraw⟩ := hs
    have hl : i ∈ omViewList ctx.σ n v := (omViewList_mem_iff ctx.σ n v i).mpr hmem
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hl
    have hk' : k < (viewRows (roundTag ctx.σ n) v).card := by
      rw [← omViewList_length]; exact hk
    have hidx : omViewIdx ctx.σ n v ⟨k, hk'⟩ = i := he
    refine ⟨⟨k, hk'⟩, ?_, ?_⟩
    · simp only [go31TopBits, hidx]; exact hdraw
    · funext z
      rw [← hidx]
      rfl
  · rintro ⟨k, hb, rfl⟩
    refine ⟨omViewIdx ctx.σ n v k, (h.mem_iff _).mpr ?_, rfl⟩
    simp only [viewSample, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨omViewIdx_mem ctx.σ n v k, hb⟩

@[expose] public noncomputable def go31Ym {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (Y0 : Finset (Fin n)) :
    ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | k + 1 => go31Lvl ctx v j x0 ω Y0 k

@[expose] public noncomputable def go31Labm {n : ℕ} (ctx : Section74Context n)
    (v : RoundPathView) (j : ℕ) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) (Y0 : Finset (Fin n))
    (lab0 : Fin n → ℕ) : ℕ → Fin n → ℕ
  | 0 => lab0
  | k + 1 => go31Lab ctx v j x0 ω Y0 k

public theorem go31_upStep_lt {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) (k : ℕ)
    (hord : IsStableOrder (go31Key (Ym k) x0 (labm k)) (Ym k).card (ords k)) (τ : List ℕ) :
    ∀ q ∈ go31UpStep x0 Ym labm ords k τ, q < (Ym k).card := by
  intro q hq
  obtain ⟨q', -, hq'⟩ := List.mem_flatMap.mp hq
  have hmem := List.mem_of_mem_drop (List.mem_of_mem_take hq')
  exact List.mem_range.mp (hord.1.mem_iff.mp hmem)

public theorem go31_upLoop_lt {n : ℕ} (x0 : Fin n) (Ym : ℕ → Finset (Fin n))
    (labm : ℕ → Fin n → ℕ) (ords : ℕ → List ℕ) :
    ∀ (L : ℕ) (τ : List ℕ), (∀ q ∈ τ, q < (Ym (L + 1)).card) →
      (∀ k, k < L → IsStableOrder (go31Key (Ym (k + 1)) x0 (labm (k + 1))) (Ym (k + 1)).card
        (ords (k + 1))) →
      ∀ q ∈ omUpLoop (fun i ↦ go31UpStep x0 Ym labm ords (i + 1)) L τ, q < (Ym 1).card
  | 0, τ, hτ, _ => hτ
  | L + 1, τ, _, hord => go31_upLoop_lt x0 Ym labm ords L _
      (go31_upStep_lt x0 Ym labm ords (L + 1) (hord L (by omega)) τ)
      (fun k hk ↦ hord k (by omega))

public theorem go31_univ_getD {n : ℕ} (x0 : Fin n) {j : ℕ} (hj : j < n) :
    (((Finset.univ : Finset (Fin n)).sort (· ≤ ·)).getD j x0 : ℕ) = j := by
  rw [Fin.sort_univ, List.getD_eq_getElem _ _ (by simp [hj])]
  simp

set_option maxHeartbeats 2000000 in

public theorem go31_final_eq {n : ℕ} (ctx : Section74Context n) (v : RoundPathView) (j : ℕ)
    (x0 : Fin n) {S : ℕ} (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (b : Fin (viewRows (roundTag ctx.σ n) v).card → Bool) (lab0 : Fin n → ℕ)
    (htop : ∀ x y : Fin n, lab0 x = lab0 y ↔
      topKey (go31Memb ctx v j) b x = topKey (go31Memb ctx v j) b y)
    (hSn : ∀ i, shrinkS 25 8
      (go31Lvl ctx v j x0 ω (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ)
        i).card ≤ S)
    (ords : ℕ → List ℕ)
    (hord : ∀ k, k ≤ go31Depth ctx v j x0 ω
        (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ) →
      IsStableOrder (go31Key (go31Ym ctx v j x0 ω
          (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ) k) x0
        (go31Labm ctx v j x0 ω
          (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ) lab0 k))
        (go31Ym ctx v j x0 ω
          (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ) k).card (ords k)) :
    go31UpStep x0 (go31Ym ctx v j x0 ω
        (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ))
      (go31Labm ctx v j x0 ω
        (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ) lab0) ords 0
      (omUpLoop (fun i ↦ go31UpStep x0 (go31Ym ctx v j x0 ω
          (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ))
        (go31Labm ctx v j x0 ω
          (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ) lab0) ords (i + 1))
        (go31Depth ctx v j x0 ω
          (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ))
        (List.range (go31Lvl ctx v j x0 ω
          (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ)
          (go31Depth ctx v j x0 ω
            (repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ))).card)) =
      (finalOrder (omChoices x0) (go31Memb ctx v j) 25 8 b ω Finset.univ).map Fin.val := by
  set Y0 := repsK (omChoices x0) (topKey (go31Memb ctx v j) b) Finset.univ with hY0
  set Ym := go31Ym ctx v j x0 ω Y0 with hYm
  set labm := go31Labm ctx v j x0 ω Y0 lab0 with hlabm
  set L := go31Depth ctx v j x0 ω Y0 with hL
  have hall : ∀ i < L, omActive (omChoices x0) (go31Memb ctx v j) 25 8 ω i
      (omLevel (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0 i) = true := by
    intro i hi
    have := Nat.find_min (go31_exists_depth ctx v j x0 ω Y0) hi
    simpa using this
  have hLf : omActive (omChoices x0) (go31Memb ctx v j) 25 8 ω L
      (omLevel (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0 L) = false :=
    Nat.find_spec (go31_exists_depth ctx v j x0 ω Y0)
  have hpos := om_posUpLoop_eq_recOrder (go31Memb ctx v j) 25 8 x0 ω Y0 L hall hLf
    (fun i ↦ go31Lab ctx v j x0 ω Y0 i)
    (fun i ↦ go31Key (go31Lvl ctx v j x0 ω Y0 i) x0 (go31Lab ctx v j x0 ω Y0 i))
    (fun i ↦ ords (i + 1))
    (fun i q ↦ (go31Bs x0 Ym labm ords (i + 1) q, go31Bl x0 Ym labm (i + 1) q))
    (fun i _ x _ y _ ↦ olv_levelLabels_iff ctx v j (ω i) (hSn i) x y)
    (fun i _ jj _ ↦ go31Key_eq _ _ _ jj)
    (fun i hi ↦ hord (i + 1) (by omega))
    (fun i _ q _ ↦ rfl)
  have hτ0 := go31_upLoop_lt x0 Ym labm ords L (List.range (go31Lvl ctx v j x0 ω Y0 L).card)
    (fun q hq ↦ List.mem_range.mp hq) (fun k hk ↦ hord (k + 1) (by omega))
  set τ0 := omUpLoop (fun i ↦ go31UpStep x0 Ym labm ords (i + 1)) L
    (List.range (go31Lvl ctx v j x0 ω Y0 L).card) with hτ0def
  have hpos' : τ0.map (fun jj ↦ (Y0.sort (· ≤ ·)).getD jj x0) =
      recOrder (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0 := hpos
  obtain ⟨hR, hB⟩ := om_top_classes (omChoices x0) (go31Memb ctx v j) b Finset.univ lab0
    (fun x _ y _ ↦ htop x y)
  have hkey0 : ∀ jj < (Finset.univ : Finset (Fin n)).card,
      go31Key Finset.univ x0 lab0 jj = lab0 (((Finset.univ : Finset (Fin n)).sort (· ≤ ·)).getD jj x0) :=
    fun jj _ ↦ go31Key_eq _ _ _ jj
  have hexp := om_expand_positions x0 lab0 Finset.univ hkey0 (hord 0 (Nat.zero_le _))
    (fun q ↦ (go31Bs x0 Ym labm ords 0 q, go31Bl x0 Ym labm 0 q))
    (fun q hq ↦ by rw [hR] at hq ⊢; rfl) τ0 (fun q hq ↦ by rw [hR]; exact hτ0 q hq)
  rw [hR] at hexp
  have hexp' : (go31UpStep x0 Ym labm ords 0 τ0).map
      (fun jj ↦ ((Finset.univ : Finset (Fin n)).sort (· ≤ ·)).getD jj x0) =
      (τ0.map fun q ↦ (Y0.sort (· ≤ ·)).getD q x0).flatMap
        fun r ↦ (omChoices x0).arrange (blockK lab0 Finset.univ r) := hexp
  rw [hpos'] at hexp'
  have hfin : finalOrder (omChoices x0) (go31Memb ctx v j) 25 8 b ω Finset.univ =
      (recOrder (omChoices x0) (go31Memb ctx v j) 25 8 ω Y0).flatMap
        fun r ↦ (omChoices x0).arrange (blockK lab0 Finset.univ r) := by
    unfold finalOrder
    apply List.flatMap_congr
    intro r _
    rw [hB r (Finset.mem_univ r)]
  rw [hfin, ← hexp', List.map_map]
  have hlt := go31_upStep_lt x0 Ym labm ords 0 (hord 0 (Nat.zero_le _)) τ0
  conv_lhs => rw [← List.map_id (go31UpStep x0 Ym labm ords 0 τ0)]
  apply List.map_congr_left
  intro jj hjj
  have := hlt jj hjj
  simp only [Ym, go31Ym, Finset.card_univ, Fintype.card_fin] at this
  simp only [Function.comp_apply, id]
  exact (go31_univ_getD x0 this).symm

@[expose] public def go31TopSetup : Stmt :=
  .seq (order74OpCells .add 175 dir74R0 162)
  (.seq (copyWordCell 160 128)
  (.seq (copyWordCell 161 129)
  (.seq (addConstCell 130 (dir74Base .rows) 2)
  (.seq go31ParProgram
  (.seq (copyWordCell 165 168)
  (.seq (addConstCell 160 170 64)
  (.seq (bumpCell 160 160 dir74N 2)
  (.seq (copyWordCell dir74N 161)
  (.seq (storeConstCell 16 164)
  (.seq (bumpCell 164 164 dir74N 12)
  (.seq (copyWordCell dir74N 128)
  (.seq (copyWordCell 160 129) go31IotaProgram))))))))))))

@[expose] public def go31DownInit : Stmt :=
  .seq (bumpCell 160 160 164 1)
  (.seq (copyWordCell 169 161)
  (.seq (copyWordCell 171 162)
  (.seq (copyWordCell dir31D 163)
  (.seq (storeConstCell 1 165)
  (.seq (storeConstCell 3276800 128) (wordOpCells .lt 166 128 161))))))

set_option maxHeartbeats 4000000 in
public theorem go31TopSetup_spec {n F FT j V R r0 Rw : ℕ} {par : ℕ → BitVec (wordWidth 96 n) × ℕ × ℕ}
    {m : Mem (wordWidth 96 n)} (hF : F ≤ 73) (rwLo : 256 ≤ Rw) (ftLo : Rw + 256 ≤ FT)
    (ftFit : FT + 4 * F < 2 ^ wordWidth 96 n) (rLo : Rw + 256 ≤ R)
    (rFit : R + 64 + 3 * n < 2 ^ wordWidth 96 n) (r0j : r0 + j < 2 ^ wordWidth 96 n)
    (fCell : Holds m 160 F) (ftCell : Holds m 161 FT) (jCell : Holds m 162 j)
    (vCell : Holds m 165 V) (rCell : Holds m 170 R) (nCell : Holds m dir74N n)
    (r0Cell : Holds m dir74R0 r0) (rwCell : Holds m (dir74Base .rows) Rw)
    (cells : ∀ f, f < F → m (BitVec.ofNat _ (FT + 4 * f + 1)) = some (.word (par f).1) ∧
      Holds m (FT + 4 * f + 2) (par f).2.1 ∧ Holds m (FT + 4 * f + 3) (par f).2.2) :
    MemSpec go31TopSetup m fun c m' ↦
      Holds m' 175 (r0 + j) ∧ Holds m' 168 V ∧ Holds m' 160 (R + 64 + 2 * n) ∧
      Holds m' 161 n ∧ Holds m' 164 (go31W n) ∧
      (∀ f, f < F → m' (BitVec.ofNat _ (Rw + 2 + 3 * f)) = some (.word (par f).1) ∧
        Holds m' (Rw + 2 + 3 * f + 1) (par f).2.1 ∧ Holds m' (Rw + 2 + 3 * f + 2) (par f).2.2) ∧
      (∀ p, p < n → Holds m' (R + 64 + 2 * n + p) p) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 170) ∨ a = 175 ∨ (Rw + 2 ≤ a ∧ a < Rw + 2 + 3 * F) ∨
        (R + 64 + 2 * n ≤ a ∧ a < R + 64 + 3 * n)) m m' ∧
      c ≤ 70 * F + 29 * n + 120 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  have hN : dir74N = 193 := rfl
  have hR0 : dir74R0 = 202 := rfl
  have hR : dir74Base .rows = 230 := rfl
  rw [hN] at nCell
  rw [hR0] at r0Cell
  rw [hR] at rwCell
  unfold go31TopSetup
  rw [hN, hR0, hR]
  mstep order74AddCells_spec (dst := 175) r0Cell jCell
  mstep copyWordCell_spec (by vr_read fCell)
  mstep copyWordCell_spec (by vr_read ftCell)
  mstep addConstCell_spec (k := 2) (by vr_read rwCell)
  refine MemSpec.bind (go31Par_spec (FT := FT) (SP := Rw + 2) (F := F) (par := par) (by omega)
    (by omega) (by omega) ftFit (by vr_read) (by vr_read) (by vr_read)
    (fun f hf ↦ by
      obtain ⟨c0, c1, c2⟩ := cells f hf
      exact ⟨by vr_read c0, by vr_read c1, by vr_read c2⟩)) ?_
  rintro c₁ m₁ ⟨pars, f₁, cost₁⟩
  have g : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → 176 ≤ a → a < 256 → Holds m₁ a v :=
    fun a v h fa la ua ↦ go31_holds_frame (by vr_read h) f₁ fa (by omega)
  have g170 : Holds m₁ 170 R := go31_holds_frame (by vr_read rCell) f₁ (by omega) (by omega)
  have g165 : Holds m₁ 165 V := go31_holds_frame (by vr_read vCell) f₁ (by omega) (by omega)
  have g175 : Holds m₁ 175 (r0 + j) := go31_holds_frame (by vr_read) f₁ (by omega) (by omega)
  mstep copyWordCell_spec g165
  mstep addConstCell_spec (k := 64) (by vr_read g170)
  mstep bumpCell_spec (mult := 2) (by vr_read) (by vr_read (g 193 n nCell (by omega) (by omega)
    (by omega)))
  mstep copyWordCell_spec (by vr_read (g 193 n nCell (by omega) (by omega) (by omega)))
  mstep storeConstCell_spec (k := 16) (dst := 164)
  mstep bumpCell_spec (mult := 12) (by vr_read) (by vr_read (g 193 n nCell (by omega) (by omega)
    (by omega)))
  mstep copyWordCell_spec (by vr_read (g 193 n nCell (by omega) (by omega) (by omega)))
  mstep copyWordCell_spec (by vr_read)
  refine MemSpec.mono (go31Iota_spec (A := R + 64 + 2 * n) (K := n) (by omega) (by omega)
    (by omega) (by vr_read) (by vr_read)) ?_
  rintro c₂ m₂ ⟨iota, f₂, cost₂⟩
  have hW : go31W n = 12 * n + 16 := rfl
  refine ⟨go31_holds_frame (by vr_read g175) f₂ (by omega) (by omega),
    go31_holds_frame (by vr_read) f₂ (by omega) (by omega),
    go31_holds_frame (by vr_val) f₂ (by omega) (by omega),
    go31_holds_frame (by vr_read) f₂ (by omega) (by omega),
    go31_holds_frame (by vr_val) f₂ (by omega) (by omega), fun f hf ↦ ?_, iota, ?_, ?_⟩
  · obtain ⟨p0, p1, p2⟩ := pars f hf
    refine ⟨(f₂.read (by omega) (by omega)).trans (by vr_read p0),
      go31_holds_frame (by vr_read p1) f₂ (by omega) (by omega),
      go31_holds_frame (by vr_read p2) f₂ (by omega) (by omega)⟩
  · intro a fa wa
    rw [f₂.read fa (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    rw [f₁.read fa (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · omega

set_option maxHeartbeats 2000000 in
public theorem go31DownInit_spec {n B0 K0 DR0 D : ℕ} {m : Mem (wordWidth 96 n)}
    (bFit : B0 + go31W n < 2 ^ wordWidth 96 n) (kFit : K0 < 2 ^ wordWidth 96 n)
    (bCell : Holds m 160 B0) (wCell : Holds m 164 (go31W n)) (kCell : Holds m 169 K0)
    (pCell : Holds m 171 DR0) (dCell : Holds m dir31D D) :
    MemSpec go31DownInit m fun c m' ↦
      Holds m' 160 (B0 + go31W n) ∧ Holds m' 161 K0 ∧ Holds m' 162 DR0 ∧ Holds m' 163 D ∧
      Holds m' 164 (go31W n) ∧ Holds m' 165 1 ∧
      Holds m' 166 (if shrinkB 25 8 < K0 then 1 else 0) ∧
      FrameOn (fun a ↦ a = 128 ∨ (160 ≤ a ∧ a < 167)) m m' ∧ c ≤ 60 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  have bigB := go31_big n
  have hD : dir31D = 216 := rfl
  rw [hD] at dCell
  unfold go31DownInit
  rw [hD]
  mstep bumpCell_spec (mult := 1) bCell wCell
  mstep copyWordCell_spec (by vr_read kCell)
  mstep copyWordCell_spec (by vr_read pCell)
  mstep copyWordCell_spec (by vr_read dCell)
  mstep storeConstCell_spec (k := 1) (dst := 165)
  mstep storeConstCell_spec (k := 3276800) (dst := 128)
  mlast wordOpCells_spec (dst := 166) (by vr_read) (by vr_read)
    (eval_lt_ofNat (by omega) kFit)
  refine ⟨by vr_val, by vr_read, by vr_read, by vr_read, by vr_read wCell, by vr_read,
    by rw [shrinkB_25_8]; vr_read, by vr_frame, by omega⟩

@[expose] public def go31TopPhase (bfs : Stmt) : Stmt :=
  .seq (view74BuildProgram bfs) (.seq go31TopSetup (.seq go31TailProgram go31DownInit))

@[expose] public def go31TopW (n V R : ℕ) (a : ℕ) : Prop :=
  a < 170 ∨ a = 175 ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (regionBase n .labels ≤ a ∧ a < regionBase n .sort + seg n) ∨ (V ≤ a ∧ a < V + 4 * n) ∨
    (R + 64 + 2 * n ≤ a ∧ a < R + 64 + 2 * n + go31W n + 3 * n)

@[expose] public noncomputable def go31TopLab {n : ℕ} (ctx : Section74Context n)
    (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) (x : Fin n) : ℕ :=
  refineMembershipRows (fun _ ↦ 0) (view74Blocks ctx jr raw (omViewSlots ctx.σ v)).flatten x

@[expose] public noncomputable def go31Z {n : ℕ} (ctx : Section74Context n)
    (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) : ℕ :=
  (view74Blocks ctx jr raw (omViewSlots ctx.σ v)).flatten.length

@[expose] public noncomputable def go31TopCost (T : ℕ → ℕ) {n : ℕ} (ctx : Section74Context n)
    (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) : ℕ :=
  go31Z ctx jr raw v * rowSteps T 153 n + (35 * n + 50) * go31Z ctx jr raw v +
    200 * (n + 1) * ((omViewSlots ctx.σ v).length + 1) +
    229 * (n + 1) * (2 * Nat.clog 2 (n + 2) + 1) + 70 * (omViewSlots ctx.σ v).length +
    29 * n + 180 + go31TailCost n n

set_option maxHeartbeats 8000000 in

public theorem go31Top_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (x0 : Fin n) (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) {FT Dv P0 V R DR0 : ℕ}
    (st : Static74 m ctx L) (ready : Ready n ctx m) (bits : View74TableBits ctx raw m)
    (fam : View74FamilyTable ctx jr (omViewSlots ctx.σ v) FT m)
    (ftLo : regionBase n .rows + 256 ≤ FT) (ftD : FT + 4 * (omViewSlots ctx.σ v).length ≤ Dv)
    (dP : Dv + 2 * (omViewSlots ctx.σ v).length ≤ P0)
    (rowsEnd : P0 + n * n * ((omViewSlots ctx.σ v).length + 1) ≤ regionBase n .rows + seg n)
    (vIn : regionBase n .views ≤ V) (vEnd : V + 4 * n ≤ regionBase n .views + seg n)
    (rLo : regionBase n .views + seg n ≤ R) (rFit : R + seg n ≤ 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + jr < 2 ^ wordWidth 96 n)
    (fCell : Holds m 160 (omViewSlots ctx.σ v).length) (ftCell : Holds m 161 FT)
    (jCell : Holds m 162 jr) (dCell : Holds m 163 Dv) (pCell : Holds m 164 P0)
    (vCell : Holds m 165 V) (rCell : Holds m 170 R) (drCell : Holds m 171 DR0)
    (dDir : Holds m dir31D (lay31D n)) :
    MemSpec (go31TopPhase bfs) m fun c m' ↦
      (∀ x y : Fin n, go31TopLab ctx jr raw v x = go31TopLab ctx jr raw v y ↔
        topKey (omViewRow ctx.point ctx.kind (ctx.radius jr) ctx.σ v) (go31TopBits ctx jr raw v) x =
          topKey (omViewRow ctx.point ctx.kind (ctx.radius jr) ctx.σ v)
            (go31TopBits ctx jr raw v) y) ∧
      Go31Rec x0 Finset.univ (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ)
        (go31TopLab ctx jr raw v) (R + 64 + 2 * n) m' ∧
      (∀ q, q < (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ).card →
        Holds m' (R + 64 + 2 * n + go31W n + q)
          (((repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ).sort (· ≤ ·)).getD
            q x0 : ℕ)) ∧
      Holds m' 160 (R + 64 + 2 * n + go31W n) ∧
      Holds m' 161 (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ).card ∧
      Holds m' 162 DR0 ∧ Holds m' 163 (lay31D n) ∧ Holds m' 164 (go31W n) ∧ Holds m' 165 1 ∧
      Holds m' 166 (if shrinkB 25 8 <
        (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ).card then 1 else 0) ∧
      Holds m' 175 (ctx.E - 4 * ctx.Δ + jr) ∧
      (∀ si, si < (omViewSlots ctx.σ v).length →
        m' (BitVec.ofNat _ (regionBase n .rows + 2 + 3 * si)) =
          some (.word (bitWord _ (olvViewPar ctx.σ v si).1)) ∧
        Holds m' (regionBase n .rows + 2 + 3 * si + 1) (olvViewPar ctx.σ v si).2.1 ∧
        Holds m' (regionBase n .rows + 2 + 3 * si + 2) (olvViewPar ctx.σ v si).2.2) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧ FrameOn (go31TopW n V R) m m' ∧
      c ≤ go31TopCost T ctx jr raw v := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hRw : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have hSo : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  have hVi : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have n8 : 32 * n + 512 ≤ seg n := by nlinarith
  have hW : go31W n = 12 * n + 16 := rfl
  have sig := st.sigma_eq
  have hns : (omViewSlots ctx.σ v).length ≤ 2 * ctx.σ + 1 := by
    unfold omViewSlots
    exact (List.length_filter_le _ _).trans (by simp)
  obtain ⟨dN, dC, -, -, dB⟩ := st.dirs.dir
  have r0 := st.dirs.r0
  unfold go31TopPhase
  refine MemSpec.bind (view74Build_spec hbfs jr raw v (omViewSlots ctx.σ v)
    (omViewSlots_nodup ctx.σ v) (omViewSlots_mem_iff ctx.σ v) st ready bits fam (by omega) ftD dP
    rowsEnd vIn vEnd hk fCell ftCell jCell dCell pCell vCell) ?_
  rintro c₁ m₁ ⟨rowsOk, labsW, -, -, ready₁, st₁, s160, s176, f₁, cost₁⟩
  have tot := view74Blocks_total_le ctx jr raw (omViewSlots ctx.σ v)
  have hZ : n * (view74Blocks ctx jr raw (omViewSlots ctx.σ v)).flatten.length ≤
      n * n * ((omViewSlots ctx.σ v).length + 1) := by
    have := Nat.mul_le_mul_left n tot
    nlinarith
  have h176 : ∀ a v', Holds m a v' → 176 ≤ a → a < 256 → Holds m₁ a v' := fun a v' h la ua ↦
    Holds.of_same h s176 (by omega) la ua
  have r170 : Holds m₁ 170 R := go31_holds_frame rCell f₁ (by omega) (by omega)
  have r171 : Holds m₁ 171 DR0 := go31_holds_frame drCell f₁ (by omega) (by omega)
  have hpar : ∀ f, f < (omViewSlots ctx.σ v).length →
      m₁ (BitVec.ofNat _ (FT + 4 * f + 1)) =
        some (.word (bitWord _ (olvViewPar ctx.σ v f).1)) ∧
      Holds m₁ (FT + 4 * f + 2) (olvViewPar ctx.σ v f).2.1 ∧
      Holds m₁ (FT + 4 * f + 3) (olvViewPar ctx.σ v f).2.2 := by
    intro f hf
    obtain ⟨-, a1, a2, a3⟩ := fam f hf
    have e : olvViewPar ctx.σ v f =
        familyParams ctx.σ (slotFamily ctx.σ ((omViewSlots ctx.σ v)[f]'hf)) := by
      unfold olvViewPar; rw [List.getD_eq_getElem _ _ hf]
    rw [e]
    refine ⟨(f₁.read (by omega) (by omega)).trans a1, go31_holds_frame a2 f₁ (by omega)
      (by omega), go31_holds_frame a3 f₁ (by omega) (by omega)⟩
  refine MemSpec.bind (go31TopSetup_spec (F := (omViewSlots ctx.σ v).length) (FT := FT)
    (j := jr) (V := V) (R := R) (r0 := ctx.E - 4 * ctx.Δ) (Rw := regionBase n .rows)
    (par := fun f ↦ (bitWord _ (olvViewPar ctx.σ v f).1, (olvViewPar ctx.σ v f).2.1,
      (olvViewPar ctx.σ v f).2.2)) (by omega) (by omega) ftLo (by omega) (by omega) (by omega)
    (by omega)
    (Holds.of_same fCell s160 (by omega) (by omega) (by omega))
    (Holds.of_same ftCell s160 (by omega) (by omega) (by omega))
    (Holds.of_same jCell s160 (by omega) (by omega) (by omega))
    (Holds.of_same vCell s160 (by omega) (by omega) (by omega)) r170
    (h176 _ _ dN (by decide) (by decide)) (h176 _ _ r0 (by decide) (by decide))
    (h176 _ _ (dB .rows) (by decide) (by decide)) hpar) ?_
  rintro c₂ m₂ ⟨d175, v168, b160, k161, w164, pars, iota, f₂, cost₂⟩
  have f₁₂ : FrameOn (go31TopW n V R) m m₂ :=
    (f₁.mono fun a h ↦ by unfold go31TopW; omega).trans
      (f₂.mono fun a h ↦ by unfold go31TopW; omega)
  have st₂ := go31_static_of_frame st₁ (f₂.mono fun a h ↦ by omega)
  have ready₂ := go31_ready_of_frame hbfs ready₁ (f₂.mono fun a h ↦ by omega)
  have g : ∀ a v', Holds m a v' → 176 ≤ a → a < 256 → Holds m₂ a v' := fun a v' h la ua ↦
    go31_holds_frame (h176 a v' h la ua) f₂ (by omega) (by omega)
  have hcu : (Finset.univ : Finset (Fin n)).card = n := by simp
  refine MemSpec.bind (go31Tail_spec (n := n) (B := R + 64 + 2 * n) (L := V)
    (Y := Finset.univ) (x0 := x0) (lab := go31TopLab ctx jr raw v) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by unfold wordWidth; omega)
    (fun x ↦ refineMembershipRows_lt (fun y ↦ Nat.zero_lt_of_lt y.isLt) _ x)
    b160 (by rw [hcu]; exact k161) w164 v168 (g _ _ dN (by decide) (by decide))
    (g _ _ dC (by decide) (by decide))
    (fun p hp ↦ by
      rw [hcu] at hp
      rw [go31_univ_getD x0 hp]
      exact iota p hp)
    (fun x ↦ go31_holds_frame (go31_posWords_fin labsW x) f₂ (by omega) (by omega))) ?_
  rintro c₃ m₃ ⟨ord0, sorted, ordCells, outs, cnt, f₃, cost₃⟩
  have st₃ := go31_static_of_frame st₂ (f₃.mono fun a h ↦ by omega)
  have ready₃ := go31_ready_of_frame hbfs ready₂ (f₃.mono fun a h ↦ by omega)
  have hr : (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ).card ≤ n :=
    (card_repsK_le _ _ _).trans (Finset.card_image_le.trans (by simp))
  refine MemSpec.mono (go31DownInit_spec (B0 := R + 64 + 2 * n)
    (K0 := (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ).card) (DR0 := DR0)
    (D := lay31D n) (by omega) (by omega) (go31_holds_frame b160 f₃ (by omega) (by omega))
    (go31_holds_frame w164 f₃ (by omega) (by omega)) cnt
    (go31_holds_frame (go31_holds_frame r171 f₂ (by omega) (by omega)) f₃ (by omega) (by omega))
    (show Holds m₃ 216 (lay31D n) from
      go31_holds_frame (g 216 _ dDir (by decide) (by decide)) f₃ (by omega) (by omega))) ?_
  rintro c₄ m₄ ⟨i160, i161, i162, i163, i164, i165, i166, f₄, cost₄⟩
  have rd4 : ∀ a v', Holds m₃ a v' → a < 2 ^ wordWidth 96 n → a ≠ 128 → (a < 160 ∨ 167 ≤ a) →
      Holds m₄ a v' := fun a v' h fa h1 h2 ↦ go31_holds_frame h f₄ fa (by omega)
  have hl := sorted.length
  rw [hcu] at hl
  refine ⟨fun x y ↦ go31_topLabels_iff ctx jr raw v rowsOk x y,
    ⟨ord0, sorted, fun t ht ↦ rd4 _ _ (ordCells t ht) (by rw [hcu] at ht; omega) (by omega)
      (by rw [hcu] at ht; omega),
      fun q hq ↦ ⟨rd4 _ _ (outs q hq).2.1 (by omega) (by omega) (by omega),
        rd4 _ _ (outs q hq).2.2 (by omega) (by omega) (by omega)⟩⟩,
    fun q hq ↦ rd4 _ _ (outs q hq).1 (by omega) (by omega) (by omega),
    i160, i161, i162, i163, i164, i165, i166,
    rd4 _ _ (go31_holds_frame d175 f₃ (by omega) (by omega)) (by omega) (by omega) (by omega),
    fun si hsi ↦ ?_, go31_ready_of_frame hbfs ready₃ (f₄.mono fun a h ↦ by omega),
    go31_static_of_frame st₃ (f₄.mono fun a h ↦ by omega), ?_, ?_⟩
  · obtain ⟨p0, p1, p2⟩ := pars si hsi
    refine ⟨(f₄.read (by omega) (by omega)).trans ((f₃.read (by omega) (by omega)).trans p0),
      rd4 _ _ (go31_holds_frame p1 f₃ (by omega) (by omega)) (by omega) (by omega) (by omega),
      rd4 _ _ (go31_holds_frame p2 f₃ (by omega) (by omega)) (by omega) (by omega) (by omega)⟩
  · exact (f₁₂.trans (f₃.mono fun a h ↦ by unfold go31TopW; omega)).trans
      (f₄.mono fun a h ↦ by unfold go31TopW; omega)
  · unfold go31TopCost go31Z
    rw [hcu] at cost₃
    omega

@[expose] public def go31UpInit : Stmt :=
  .seq (addConstCell 162 170 64) (.seq (bumpCell 163 162 dir74N 1)
  (.seq (copyWordCell 161 128) (.seq (copyWordCell 162 129) go31IotaProgram)))

@[expose] public def go31OutPhase : Stmt :=
  .seq (copyWordCell dir74N 128) (.seq (copyWordCell 162 129) (.seq (copyWordCell 174 130)
  (.seq (storeConstCell 0 131) (.seq (bumpCell 134 174 dir74N 1) go31OutProgram))))

@[expose] public def go31OrderProgram (bfs : Stmt) : Stmt :=
  .seq (go31TopPhase bfs) (.seq (go31DownLoop bfs) (.seq go31UpInit (.seq go31UpLoop go31OutPhase)))

set_option maxHeartbeats 1000000 in
public theorem go31UpInit_spec {n R K : ℕ} {m : Mem (wordWidth 96 n)} (rLo : 256 ≤ R)
    (fits : R + 64 + 2 * n < 2 ^ wordWidth 96 n) (hK : K ≤ n)
    (rCell : Holds m 170 R) (kCell : Holds m 161 K) (nCell : Holds m dir74N n) :
    MemSpec go31UpInit m fun c m' ↦ Holds m' 162 (R + 64) ∧ Holds m' 163 (R + 64 + n) ∧
      (∀ p, p < K → Holds m' (R + 64 + p) p) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ a = 162 ∨ a = 163 ∨ (R + 64 ≤ a ∧ a < R + 64 + K))
        m m' ∧ c ≤ 29 * K + 40 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  have hN : dir74N = 193 := rfl
  rw [hN] at nCell
  unfold go31UpInit
  rw [hN]
  mstep addConstCell_spec (k := 64) rCell
  mstep bumpCell_spec (mult := 1) (by vr_read) (by vr_read nCell)
  mstep copyWordCell_spec (by vr_read kCell)
  mstep copyWordCell_spec (by vr_read)
  refine MemSpec.mono (go31Iota_spec (A := R + 64) (K := K) (by omega) (by omega) (by omega)
    (by vr_read) (by vr_read)) ?_
  rintro c m' ⟨iota, f, cost⟩
  refine ⟨go31_holds_frame (by vr_read) f (by omega) (by omega),
    go31_holds_frame (by vr_val) f (by omega) (by omega), iota, ?_, by omega⟩
  intro a fa wa
  rw [f.read fa (by omega)]
  simp (disch := omega) only [cellUpdate_other]

set_option maxHeartbeats 1000000 in
public theorem go31OutPhase_spec {n T OUT : ℕ} {l : List ℕ} {m : Mem (wordWidth 96 n)}
    (tLo : 256 ≤ T) (tOff : T + n ≤ OUT) (fits : OUT + 2 * n < 2 ^ wordWidth 96 n)
    (hl : l.length = n) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n)
    (nCell : Holds m dir74N n) (tCell : Holds m 162 T) (oCell : Holds m 174 OUT)
    (words : PositionWords T l m) :
    MemSpec go31OutPhase m fun c m' ↦
      (∀ r (h : r < l.length), Holds m' (OUT + r) l[r] ∧ Holds m' (OUT + n + l[r]) r) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 135) ∨ (OUT ≤ a ∧ a < OUT + 2 * n)) m m' ∧
      c ≤ 60 * n + 40 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  have hN : dir74N = 193 := rfl
  rw [hN] at nCell
  unfold go31OutPhase
  rw [hN]
  mstep copyWordCell_spec nCell
  mstep copyWordCell_spec (by vr_read tCell)
  mstep copyWordCell_spec (by vr_read oCell)
  mstep storeConstCell_spec (k := 0) (dst := 131)
  mstep bumpCell_spec (mult := 1) (by vr_read oCell) (by vr_read nCell)
  refine MemSpec.mono (go31Out_spec (T := T) (OUT := OUT) (n := n) (l := l) (by omega) tLo
    (by omega) tOff fits hl hnd hlt (by vr_read) (by vr_read) (by vr_read) (by vr_read)
    (by vr_val)
    (fun j hj ↦ by
      have := words j hj
      simp (disch := omega) only [cellUpdate_other]
      exact this)) ?_
  rintro c m' ⟨outs, f, cost⟩
  refine ⟨outs, ?_, by omega⟩
  intro a fa wa
  rw [f.read fa (by omega)]
  simp (disch := omega) only [cellUpdate_other]

public theorem go31_reps_next {n : ℕ} (ctx : Section74Context n) (v : RoundPathView) (j : ℕ)
    (x0 : Fin n) {S : ℕ} (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card)
    (Y0 : Finset (Fin n)) (k : ℕ)
    (hS : shrinkS 25 8 (go31Lvl ctx v j x0 ω Y0 k).card ≤ S)
    (hact : go31Act ctx v j x0 ω Y0 k = true) :
    repsK (omChoices x0) (go31Lab ctx v j x0 ω Y0 k) (go31Lvl ctx v j x0 ω Y0 k) =
      go31Lvl ctx v j x0 ω Y0 (k + 1) := by
  obtain ⟨hR, -⟩ := om_level_classes (omChoices x0) (go31Memb ctx v j) (ω k)
    (levelJ S (shrinkS 25 8 (go31Lvl ctx v j x0 ω Y0 k).card)) (go31Lvl ctx v j x0 ω Y0 k)
    (go31Lab ctx v j x0 ω Y0 k) (fun x _ y _ ↦ olv_levelLabels_iff ctx v j (ω k) hS x y)
  have e : go31Lvl ctx v j x0 ω Y0 (k + 1) =
      omReps (omChoices x0) (go31Memb ctx v j) 25 8 ω k (go31Lvl ctx v j x0 ω Y0 k) := by
    simp only [go31Lvl, omLevel]
    rw [if_pos hact]
  rw [e, hR]
  rfl

@[expose] public def go31OrderW (n V R OUT : ℕ) (a : ℕ) : Prop :=
  a < 170 ∨ a = 175 ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (regionBase n .labels ≤ a ∧ a < regionBase n .sort + seg n) ∨ (V ≤ a ∧ a < V + 4 * n) ∨
    (R ≤ a ∧ a < R + seg n) ∨ (OUT ≤ a ∧ a < OUT + 2 * n)

@[expose] public noncomputable def go31OrderCost (T : ℕ → ℕ) {n : ℕ} (ctx : Section74Context n)
    (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) (x0 : Fin n) {S : ℕ}
    (ω : ℕ → Fin S → Fin (viewRows (roundTag ctx.σ n) v).card) : ℕ :=
  go31TopCost T ctx jr raw v +
    (∑ t ∈ Finset.range (go31Depth ctx v jr x0 ω
        (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ) + 1),
      (go31LevelCost T n (go31Lvl ctx v jr x0 ω
        (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ) t).card + 4)) +
    go31UpPhi (go31Ym ctx v jr x0 ω (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ))
      (go31Depth ctx v jr x0 ω (repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ) + 1) +
    89 * n + 90

set_option maxHeartbeats 16000000 in

public theorem go31Order_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) (hv : 0 < (viewRows (roundTag ctx.σ n) v).card)
    (U : Fin (lay31D n) → Fin (lay31S n) → Fin (6 * n)) {FT Dv P0 V R DR0 OUT : ℕ}
    (st : Static74 m ctx L) (ready : Ready n ctx m) (bits : View74TableBits ctx raw m)
    (fam : View74FamilyTable ctx jr (omViewSlots ctx.σ v) FT m)
    (ftLo : regionBase n .rows + 256 ≤ FT) (ftD : FT + 4 * (omViewSlots ctx.σ v).length ≤ Dv)
    (dP : Dv + 2 * (omViewSlots ctx.σ v).length ≤ P0)
    (rowsEnd : P0 + n * n * ((omViewSlots ctx.σ v).length + 1) ≤ regionBase n .rows + seg n)
    (vIn : regionBase n .views ≤ V) (vEnd : V + 4 * n ≤ regionBase n .views + seg n)
    (drLo : regionBase n .views + seg n ≤ DR0) (drHi : DR0 + lay31D n * lay31S n ≤ R)
    (rFit : R + seg n ≤ OUT) (oFit : OUT + 2 * n < 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + jr < 2 ^ wordWidth 96 n)
    (fCell : Holds m 160 (omViewSlots ctx.σ v).length) (ftCell : Holds m 161 FT)
    (jCell : Holds m 162 jr) (dCell : Holds m 163 Dv) (pCell : Holds m 164 P0)
    (vCell : Holds m 165 V) (rCell : Holds m 170 R) (drCell : Holds m 171 DR0)
    (mCell : Holds m 172 (viewRows (roundTag ctx.σ n) v).card) (oCell : Holds m 174 OUT)
    (dDir : Holds m dir31D (lay31D n)) (sDir : Holds m dir31S (lay31S n))
    (uCells : ∀ (i : Fin (lay31D n)) (t : Fin (lay31S n)),
      Holds m (DR0 + i * lay31S n + t) (U i t)) :
    MemSpec (go31OrderProgram bfs) m fun c m' ↦
      (∀ r (h : r < ((omViewOrder ctx.point ctx.kind (ctx.radius jr) ctx.σ v (ordChoices (⟨0, hn⟩ : Fin n))
        (fun _ ↦ ⟨0, hv⟩) jr raw (fun i s ↦ omModFin hv (U i s))).map Fin.val).length),
        Holds m' (OUT + r) ((omViewOrder ctx.point ctx.kind (ctx.radius jr) ctx.σ v (ordChoices (⟨0, hn⟩ : Fin n))
        (fun _ ↦ ⟨0, hv⟩) jr raw (fun i s ↦ omModFin hv (U i s))).map Fin.val)[r] ∧
        Holds m' (OUT + n + ((omViewOrder ctx.point ctx.kind (ctx.radius jr) ctx.σ v (ordChoices (⟨0, hn⟩ : Fin n))
        (fun _ ↦ ⟨0, hv⟩) jr raw (fun i s ↦ omModFin hv (U i s))).map Fin.val)[r])
          r) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧ FrameOn (go31OrderW n V R OUT) m m' ∧
      c ≤ go31OrderCost T ctx jr raw v ⟨0, hn⟩ (go31Tape hv U) := by
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have hRw : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have hSo : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  have hVi : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  have big := segments_fit n
  have q := quadratic_le_seg n
  have hW : go31W n = 12 * n + 16 := rfl
  have cap : (n + 3) * go31W n + 6 * n + 128 ≤ seg n := by rw [hW]; nlinarith
  have n13 : (n + 3) * go31W n = (n + 1) * go31W n + 2 * go31W n := by ring
  have hS : lay31S n ≤ n := lay31_shrinkS_le n
  have hD : lay31D n ≤ n := lay31_clog_le n
  have nS : (n + 1) * lay31S n ≤ (n + 1) * n := Nat.mul_le_mul_left _ hS
  have nn : (n + 1) * n ≤ seg n := by nlinarith
  have dN193 : Holds m 193 n := st.dirs.dir.1
  have h193 : 193 < 2 ^ wordWidth 96 n := by
    have := low_le_seg n; have := seg_lt n; omega
  set x0 : Fin n := ⟨0, hn⟩ with hx0
  set ω := go31Tape hv U with hω
  unfold go31OrderProgram

  refine MemSpec.bind (go31Top_spec hbfs x0 jr raw v st ready bits fam ftLo ftD dP rowsEnd vIn
    vEnd (by omega) (by omega) hk fCell ftCell jCell dCell pCell vCell rCell drCell dDir) ?_
  rintro c₁ m₁ ⟨htop, rec0, ids0, t160, t161, t162, t163, t164, t165, t166, t175, pars, ready₁,
    st₁, f₁, cost₁⟩
  set lab0 := go31TopLab ctx jr raw v with hlab0
  set Y0 := repsK (omChoices x0) lab0 Finset.univ with hY0
  have hY0n : Y0.card ≤ n := (card_repsK_le _ _ _).trans (Finset.card_image_le.trans (by simp))
  set B0 := R + 64 + 2 * n with hB0
  have rd1 : ∀ a v', Holds m a v' → a < 2 ^ wordWidth 96 n → ¬ go31TopW n V R a →
      Holds m₁ a v' := fun a v' h fa wa ↦ go31_holds_frame h f₁ fa wa

  have start : Go31DownInv Ready ctx L jr v x0 ω Y0 (lay31D n) (B0 + go31W n) DR0 m₁
      (0, false) m₁ :=
    ⟨st₁, ready₁, Nat.zero_le _, fun i h ↦ absurd h (Nat.not_lt_zero _),
      by simpa using t160, t161, by simpa using t162, by simpa using t163, t164,
      by simpa using t165, fun _ ↦ t166, fun h ↦ by simp at h,
      fun q hq ↦ by
        show Holds m₁ (B0 + go31W n + 0 * go31W n + q)
          (((go31Lvl ctx v jr x0 ω Y0 0).sort (· ≤ ·)).getD q x0 : ℕ)
        rw [Nat.zero_mul, Nat.add_zero]
        exact ids0 q hq,
      fun i h ↦ absurd h (Nat.not_lt_zero _),
      FrameOn.refl _ _⟩
  refine MemSpec.bind (go31Down_spec hbfs (S := lay31S n) (D := lay31D n) (N := 6 * n)
    (B1 := B0 + go31W n) (DR0 := DR0) jr v x0 Y0 hv ω U (go31Tape_draws hv U)
    (by omega) hY0n le_rfl (by omega)
    (by have : (n + 3) * go31W n = (n + 1) * go31W n + 2 * go31W n := by ring
        omega)
    (by omega) (by omega) (by omega) (by omega) hk
    (rd1 _ _ mCell (by omega) (by unfold go31TopW; omega)) t175
    (by rw [show dir31S = 217 from rfl] at sDir ⊢
        exact rd1 _ _ sDir (by omega) (by unfold go31TopW; omega))
    (fun i t ↦ by
      have hi := i.isLt
      have ht := t.isLt
      have iD : (i.val + 1) * lay31S n ≤ lay31D n * lay31S n := Nat.mul_le_mul_right _ hi
      have e : (i.val + 1) * lay31S n = i.val * lay31S n + lay31S n := Nat.succ_mul _ _
      exact rd1 _ _ (uCells i t) (by omega) (by unfold go31TopW; omega))
    pars start) ?_
  rintro c₂ m₂ ⟨⟨Lf, b⟩, inv, hLf, cost₂⟩
  simp only at hLf
  subst hLf
  set Ld := go31Depth ctx v jr x0 ω Y0 with hLd
  obtain ⟨st₂, ready₂, hLY, hact, d160, d161, d162, d163, d164, d165, -, -, ids, recs, f₂⟩ := inv
  have hLn : Ld ≤ n := le_trans hLY hY0n
  have LW : Ld * go31W n ≤ n * go31W n := Nat.mul_le_mul_right _ hLn
  have n3W : (n + 3) * go31W n = n * go31W n + 3 * go31W n := by ring
  have L1W : (Ld + 1) * go31W n = Ld * go31W n + go31W n := Nat.succ_mul _ _
  have L2W : (Ld + 2) * go31W n = Ld * go31W n + 2 * go31W n := by ring
  have L2W' : (Ld + 1 + 1) * go31W n = Ld * go31W n + 2 * go31W n := by ring
  have rd2 : ∀ a v', Holds m₁ a v' → a < 2 ^ wordWidth 96 n → ¬ go31DownW n (B0 + go31W n) a →
      Holds m₂ a v' := fun a v' h fa wa ↦ go31_holds_frame h f₂ fa wa
  have hKL : (go31Lvl ctx v jr x0 ω Y0 Ld).card ≤ n :=
    (go31Lvl_card_le ctx v jr x0 ω Y0 Ld).trans hY0n

  refine MemSpec.bind (go31UpInit_spec (R := R) (K := (go31Lvl ctx v jr x0 ω Y0 Ld).card)
    (by omega) (by omega) hKL
    (rd2 _ _ (rd1 _ _ rCell (by omega) (by unfold go31TopW; omega)) (by omega)
      (by unfold go31DownW; omega)) d161
    (rd2 _ _ (rd1 _ _ dN193 h193 (by unfold go31TopW dir74N; omega)) h193
      (by unfold go31DownW dir74N; omega))) ?_
  rintro c₃ m₃ ⟨u162, u163, iotaT, f₃, cost₃⟩
  have rd3 : ∀ a v', Holds m₂ a v' → a < 2 ^ wordWidth 96 n →
      (a < 128 ∨ (131 ≤ a ∧ a < 162) ∨ (164 ≤ a ∧ a < R + 64) ∨
        R + 64 + (go31Lvl ctx v jr x0 ω Y0 Ld).card ≤ a) → Holds m₃ a v' :=
    fun a v' h fa wa ↦ go31_holds_frame h f₃ fa (by omega)

  set Ym := go31Ym ctx v jr x0 ω Y0 with hYm
  set labm := go31Labm ctx v jr x0 ω Y0 lab0 with hlabm
  have hSk : ∀ k, shrinkS 25 8 (go31Lvl ctx v jr x0 ω Y0 k).card ≤ lay31S n := fun k ↦
    shrinkS_mono ((go31Lvl_card_le ctx v jr x0 ω Y0 k).trans hY0n)
  have hex : ∀ k, ∃ ord : List ℕ, k < Ld + 1 →
      IsStableOrder (go31Key (Ym k) x0 (labm k)) (Ym k).card ord ∧
      (∀ t, t < (Ym k).card → Holds m₃ (B0 + k * go31W n + 6 * n + 8 + t) (ord.getD t 0)) ∧
      (∀ q, q < (Ym (k + 1)).card →
        Holds m₃ (B0 + k * go31W n + go31W n + n + q)
          (omStart (labm k) (omRank x0 (Ym k) ord) (((Ym (k + 1)).sort (· ≤ ·)).getD q x0)) ∧
        Holds m₃ (B0 + k * go31W n + go31W n + 2 * n + q)
          (blockK (labm k) (Ym k) (((Ym (k + 1)).sort (· ≤ ·)).getD q x0)).card) := by
    intro k
    cases k with
    | zero =>
      obtain ⟨ord, so, oc, bsl⟩ := rec0
      have e0 : go31Lvl ctx v jr x0 ω Y0 0 = Y0 := rfl
      refine ⟨ord, fun _ ↦ ⟨so, fun t ht ↦ ?_, fun q hq ↦ ?_⟩⟩
      · have ht' : t < n := by simpa [Ym, go31Ym] using ht
        rw [Nat.zero_mul, Nat.add_zero]
        exact rd3 _ _ (rd2 _ _ (oc t ht) (by omega) (by unfold go31DownW; omega)) (by omega)
          (by omega)
      · have hq' : q < Y0.card := hq
        obtain ⟨b1, b2⟩ := bsl q hq'
        rw [Nat.zero_mul, Nat.add_zero]
        exact ⟨rd3 _ _ (rd2 _ _ b1 (by omega) (by unfold go31DownW; omega))
          (by omega) (by omega),
          rd3 _ _ (rd2 _ _ b2 (by omega) (by unfold go31DownW; omega))
          (by omega) (by omega)⟩
    | succ k =>
      by_cases hk' : k < Ld
      · obtain ⟨ord, so, oc, bsl⟩ := recs k hk'
        have hkY : (go31Lvl ctx v jr x0 ω Y0 k).card ≤ n :=
          (go31Lvl_card_le ctx v jr x0 ω Y0 k).trans hY0n
        have hk1Y : (go31Lvl ctx v jr x0 ω Y0 (k + 1)).card ≤ n :=
          (go31Lvl_card_le ctx v jr x0 ω Y0 (k + 1)).trans hY0n
        have kW : (k + 1) * go31W n ≤ Ld * go31W n := Nat.mul_le_mul_right _ hk'
        have e1 : (k + 1) * go31W n = k * go31W n + go31W n := Nat.succ_mul _ _
        have hadd : B0 + (k + 1) * go31W n = B0 + go31W n + k * go31W n := by omega
        have hYk1 : (Ym (k + 1)).card ≤ n := hkY
        have hYk2 : (Ym (k + 1 + 1)).card ≤ n := hk1Y
        refine ⟨ord, fun _ ↦ ⟨so, fun t ht ↦ ?_, fun q hq ↦ ?_⟩⟩
        · rw [hadd]
          exact rd3 _ _ (oc t ht) (by omega) (by omega)
        · rw [hadd]
          exact ⟨rd3 _ _ (bsl q hq).1 (by omega) (by omega),
            rd3 _ _ (bsl q hq).2 (by omega) (by omega)⟩
      · exact ⟨[], fun h ↦ absurd (by omega) hk'⟩
  choose ords hords using hex
  have hord : ∀ k, k ≤ Ld → IsStableOrder (go31Key (Ym k) x0 (labm k)) (Ym k).card (ords k) :=
    fun k hk' ↦ (hords k (by omega)).1
  have okL : ∀ k, k < Ld + 1 → Go31LevelOk x0 Ym labm ords k := by
    intro k hk'
    refine ⟨hord k (by omega), ?_⟩
    cases k with
    | zero =>
      show repsK (omChoices x0) lab0 Finset.univ = go31Lvl ctx v jr x0 ω Y0 0
      rfl
    | succ k =>
      exact go31_reps_next ctx v jr x0 ω Y0 k (hSk k) (hact k (by omega))
  have cellsL : ∀ k, k < Ld + 1 → Go31Cells x0 Ym labm ords B0 k m₃ :=
    fun k hk' ↦ ⟨(hords k hk').2.1, (hords k hk').2.2⟩
  have hYn : ∀ k, k ≤ Ld + 1 → (Ym k).card ≤ n := by
    intro k _
    cases k with
    | zero => simp [Ym, go31Ym]
    | succ k => exact (go31Lvl_card_le ctx v jr x0 ω Y0 k).trans hY0n

  have upStart : Go31UpInv x0 Ym labm ords (Ld + 1) B0 (R + 64) (R + 64 + n) m₃ (Ld + 1) m₃ := by
    refine ⟨le_rfl, rd3 _ _ d165 (by omega) (by omega), ?_, rd3 _ _ d164 (by omega) (by omega),
      R + 64, R + 64 + n, List.range (go31Lvl ctx v jr x0 ω Y0 Ld).card, Or.inl ⟨rfl, rfl⟩,
      by rw [List.length_range]; exact rd3 _ _ d161 (by omega) (by omega), u162, u163,
      fun p hp ↦ ?_, rfl, ?_, ?_, fun q hq ↦ List.mem_range.mp hq, FrameOn.refl _ _⟩
    · have := rd3 _ _ d160 (by omega) (by omega)
      rw [show B0 + (Ld + 1) * go31W n = B0 + go31W n + Ld * go31W n by omega]
      exact this
    · simp only [List.length_range] at hp
      simpa using iotaT p hp
    · have e : (List.range (go31Lvl ctx v jr x0 ω Y0 Ld).card).map
          (fun jj ↦ ((Ym (Ld + 1)).sort (· ≤ ·)).getD jj x0) =
          (go31Lvl ctx v jr x0 ω Y0 Ld).sort (· ≤ ·) := by
        conv_rhs => rw [← om_map_getD_range ((go31Lvl ctx v jr x0 ω Y0 Ld).sort (· ≤ ·)) x0,
          Finset.length_sort]
        rfl
      rw [e]; exact Finset.sort_nodup _ _
    · have e : (List.range (go31Lvl ctx v jr x0 ω Y0 Ld).card).map
          (fun jj ↦ ((Ym (Ld + 1)).sort (· ≤ ·)).getD jj x0) =
          (go31Lvl ctx v jr x0 ω Y0 Ld).sort (· ≤ ·) := by
        conv_rhs => rw [← om_map_getD_range ((go31Lvl ctx v jr x0 ω Y0 Ld).sort (· ≤ ·)) x0,
          Finset.length_sort]
        rfl
      rw [e]; exact Finset.sort_toFinset _ _
  refine MemSpec.bind (go31Up_spec (by omega) (by omega) (by omega)
    (by omega) hYn okL cellsL
    (rd3 _ _ (rd2 _ _ (rd1 _ _ dN193 h193 (by unfold go31TopW dir74N; omega))
      h193 (by unfold go31DownW dir74N; omega)) h193 (by unfold dir74N; omega))
    upStart) ?_
  rintro c₄ m₄ ⟨⟨-, -, -, -, Tb, Ub, τ, hTU, -, c162, -, words, hloop, hnd, hfs, hlt, f₄⟩, cost₄⟩

  have hfinal := go31_final_eq ctx v jr x0 ω (go31TopBits ctx jr raw v) lab0 htop
  rw [← (om_top_classes (omChoices x0) (go31Memb ctx v jr) (go31TopBits ctx jr raw v)
    Finset.univ lab0 (fun x _ y _ ↦ htop x y)).1] at hfinal
  have hτ : τ = ((omViewOrder ctx.point ctx.kind (ctx.radius jr) ctx.σ v (ordChoices (⟨0, hn⟩ : Fin n))
        (fun _ ↦ ⟨0, hv⟩) jr raw (fun i s ↦ omModFin hv (U i s))).map Fin.val) := by
    have h1 : τ = omUpLoop (go31UpStep x0 Ym labm ords) (Ld + 1)
        (List.range (Ym (Ld + 1)).card) := hloop
    rw [h1, omUpLoop_succ']
    exact hfinal hSk ords hord
  have hlen : τ.length = n := by
    have := go31_len_of_nodup hnd hfs
    rw [this]; simp [Ym, go31Ym]
  have hTlo : 256 ≤ Tb := by omega
  refine MemSpec.mono (go31OutPhase_spec (T := Tb) (OUT := OUT) (l := τ) hTlo (by omega) oFit
    hlen (List.Nodup.of_map _ hnd) (fun x hx ↦ by have := hlt x hx; simpa [Ym, go31Ym] using this)
    (go31_holds_frame (rd3 _ _ (rd2 _ _ (rd1 _ _ dN193 h193
      (by unfold go31TopW dir74N; omega)) h193 (by unfold go31DownW dir74N; omega))
      h193 (by unfold dir74N; omega)) f₄ h193 (by unfold dir74N; omega))
    c162
    (go31_holds_frame (rd3 _ _ (rd2 _ _ (rd1 _ _ oCell (by omega) (by unfold go31TopW; omega))
      (by omega) (by unfold go31DownW; omega)) (by omega) (by omega)) f₄ (by omega) (by omega))
    words) ?_
  rintro c₅ m₅ ⟨outs, f₅, cost₅⟩
  subst hτ
  refine ⟨outs, ?_, ?_, ?_, ?_⟩
  · exact go31_ready_of_frame hbfs ready₂ (((f₃.mono fun a h ↦ by omega).trans
      (f₄.mono fun a h ↦ by omega)).trans (f₅.mono fun a h ↦ by omega))
  · exact go31_static_of_frame st₂ (((f₃.mono fun a h ↦ by omega).trans
      (f₄.mono fun a h ↦ by omega)).trans (f₅.mono fun a h ↦ by omega))
  · refine ((((f₁.mono fun a h ↦ by unfold go31TopW at h; unfold go31OrderW; omega).trans
      (f₂.mono fun a h ↦ by unfold go31DownW at h; unfold go31OrderW; omega)).trans
      (f₃.mono fun a h ↦ by unfold go31OrderW; omega)).trans
      (f₄.mono fun a h ↦ by unfold go31OrderW; omega)).trans
      (f₅.mono fun a h ↦ by unfold go31OrderW; omega)
  · unfold go31OrderCost
    rw [← hlab0, ← hY0, ← hLd, ← hYm]
    omega

public theorem go31_orderWords {w n OUT : ℕ} {m : Mem w} {l : List (Fin n)} (hnd : l.Nodup)
    (hlen : l.length = n)
    (h : ∀ r (hr : r < (l.map Fin.val).length), Holds m (OUT + r) (l.map Fin.val)[r] ∧
      Holds m (OUT + n + (l.map Fin.val)[r]) r) :
    (∀ r : Fin n, Holds m (OUT + (r : ℕ)) ((listOrder l hnd hlen).symm r : ℕ)) ∧
      ∀ x : Fin n, Holds m (OUT + n + (x : ℕ)) ((listOrder l hnd hlen) x : ℕ) := by
  have hsymm : ∀ r : Fin n, ((listOrder l hnd hlen).symm r : Fin n) = l[(r : ℕ)]'(by omega) := by
    intro r
    simp [listOrder]
  refine ⟨fun r ↦ ?_, fun x ↦ ?_⟩
  · have hr : (r : ℕ) < (l.map Fin.val).length := by simp; omega
    have := (h r hr).1
    rw [hsymm r]
    simpa using this
  · set r := (listOrder l hnd hlen) x with hr
    have e : l[(r : ℕ)]'(by omega) = x := by
      rw [← hsymm r, hr, Equiv.symm_apply_apply]
    have hr' : (r : ℕ) < (l.map Fin.val).length := by simp; omega
    have := (h r hr').2
    simp only [List.getElem_map, e] at this
    exact this

#print axioms go31Mod_spec
#print axioms go31Zero_spec
#print axioms go31DrawRow_spec
#print axioms go31_drawRow_val
#print axioms go31_keysFit
#print axioms go31Sort_spec
#print axioms go31_holds_keeps
#print axioms go31_holds_frame
#print axioms go31_frame_of_keeps
#print axioms go31Gather_phase
#print axioms go31Scan_phase
#print axioms go31Compact_phase
#print axioms go31Key_eq
#print axioms go31Tail_spec
#print axioms go31Level_spec
#print axioms go31Level_paper
#print axioms go31Shrink_phase
#print axioms go31Draw_phase
#print axioms go31_static_of_frame
#print axioms go31_ready_of_frame
#print axioms go31_posWords_fin
#print axioms go31RowsSetup_spec
#print axioms go31Rows_phase
#print axioms go31_shrinkS_le
#print axioms go31_big
#print axioms go31Dec_spec
#print axioms go31Decide_phase
#print axioms go31TailSetup_spec
#print axioms go31Level_body
#print axioms Go31Rec.of_frame
#print axioms go31_exists_depth
#print axioms go31_le_depth
#print axioms go31Lvl_card_le
#print axioms go31Tape_draws
#print axioms go31Down_step
#print axioms go31Down_spec
#print axioms go31Expand_append
#print axioms go31Expand_length
#print axioms go31Expand_eq
#print axioms go31_posWords_range
#print axioms go31_posWords_frame
#print axioms go31ExpandBody_spec
#print axioms go31Expand_spec
#print axioms go31_upStep_math
#print axioms go31_len_of_nodup
#print axioms go31UpBody_spec
#print axioms go31Up_spec
#print axioms go31Iota_spec
#print axioms go31Par_spec
#print axioms go31Out_spec
#print axioms go31_topLabels_iff
#print axioms go31_upStep_lt
#print axioms go31_upLoop_lt
#print axioms go31_univ_getD
#print axioms go31_final_eq
#print axioms go31TopSetup_spec
#print axioms go31DownInit_spec
#print axioms go31Top_spec
#print axioms go31UpInit_spec
#print axioms go31OutPhase_spec
#print axioms go31_reps_next
#print axioms go31Order_spec
#print axioms go31_orderWords

end ImproveAudit
