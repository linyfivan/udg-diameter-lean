module

public import BeyondImp036OrdBuildAudit
public import Imp13ConvGlueAudit
public import Imp13ChargeAudit
public import Leg74LoopAudit
public import Round74PieceAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Acc

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Conv BeyondImp033Spec
  BeyondImp033Layout BeyondImp036OrdBuild

section Inv

variable {n : ℕ}

@[expose] public def acc36Base (n : ℕ) : ℕ := slotBase74 n 9

@[expose] public def acc36Start (n M : ℕ) : ℕ := acc36Base n + 1 + 2 * M

@[expose] public def acc36Low (a : ℕ) : Prop := 128 ≤ a ∧ a < 150

@[expose] public def acc36W9 (n a : ℕ) : Prop :=
  acc36Low a ∨ (slotBase74 n 9 ≤ a ∧ a < slotBase74 n 9 + seg n)

@[expose] public def acc36W8 (n a : ℕ) : Prop :=
  acc36Low a ∨ (slotBase74 n 8 ≤ a ∧ a < slotBase74 n 8 + seg n)

@[expose] public def acc36W (n a : ℕ) : Prop := acc36W9 n a ∨ acc36W8 n a

@[expose] public def AccAt36 {w : ℕ} (m : Mem w) (B M : ℕ) (a : ℕ → List (ℕ × ℕ)) (cur : ℕ) :
    Prop :=
  Holds m B cur ∧ B + 1 + 2 * M + 3 * glTot a M ≤ cur ∧
  ∃ ptr : ℕ → ℕ, ∀ s, s < M →
    Holds m (B + 1 + 2 * s) (ptr s) ∧ Holds m (B + 1 + 2 * s + 1) (a s).length ∧
    B + 1 + 2 * M ≤ ptr s ∧ ptr s + 3 * (a s).length ≤ cur ∧ RunPairWords m (ptr s) (a s)

public theorem AccAt36.of_frame {w B M cur : ℕ} {a : ℕ → List (ℕ × ℕ)} {m m' : Mem w}
    {W : ℕ → Prop} (h : AccAt36 m B M a cur) (F : FrameOn W m m') (fit : cur ≤ 2 ^ w)
    (off : ∀ x, B ≤ x → x < cur → ¬ W x) : AccAt36 m' B M a cur := by
  obtain ⟨hB, hle, ptr, hp⟩ := h
  have pos : B < cur := by omega
  refine ⟨(F.read (by omega) (off B le_rfl pos)).trans hB, hle, ptr, fun s hs ↦ ?_⟩
  obtain ⟨h0, h1, lo, hi, rw⟩ := hp s hs
  refine ⟨(F.read (by omega) (off _ (by omega) (by omega))).trans h0,
    (F.read (by omega) (off _ (by omega) (by omega))).trans h1, lo, hi,
    runPairWords_of_same rw (F.same fun x l u ↦ off x (by omega) (by omega)) (by omega)⟩

@[expose] public def accUpd36 (a : ℕ → List (ℕ × ℕ)) (rows : List (List (ℕ × ℕ))) (s : ℕ) :
    List (ℕ × ℕ) :=
  if (rows.getD s []).length = 0 then a s else rows.getD s []

@[expose] public def posRow36 (L : StaticData74 n) (p : Fin L.count) (r : Fin n → List (ℕ × ℕ))
    (i : ℕ) : List (ℕ × ℕ) :=
  if h : L.pieceStart p + i < n then r (L.member ⟨L.pieceStart p + i, h⟩) else []

public theorem pieceRows74_eq_glRows (L : StaticData74 n) (p : Fin L.count)
    (r : Fin n → List (ℕ × ℕ)) : L.pieceRows74 p r = glRows (posRow36 L p r) (L.piece p).card :=
  rfl

@[expose] public def restr36 (J : Finset (Fin n)) (U : Fin n → List (ℕ × ℕ)) (v : Fin n) :
    List (ℕ × ℕ) :=
  if v ∈ J then U v else []

end Inv

section Addr

variable {n : ℕ}

public theorem acc36_lay (n : ℕ) :
    slotBase74 n 8 = 21 * seg n ∧ slotBase74 n 9 = 22 * seg n ∧ acc36Base n = 22 * seg n ∧
    512 * (n + 2) ^ 2 ≤ seg n ∧ 256 + n ≤ seg n ∧ 256 * seg n ≤ 2 ^ wordWidth 96 n ∧
    regionBase n .staticData = 3 * seg n := by
  obtain ⟨-, -, -, -, -, -, -, -, quad, low, fit⟩ := pc_lay n
  exact ⟨rfl, rfl, rfl, quad, low, fit, (static74_bases n).2.2.1⟩

public theorem acc36_cells {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count) :
    Holds m 193 n ∧ Holds m 227 (regionBase n .staticData) ∧ Holds m 245 (slotBase74 n 8) ∧
    Holds m 246 (slotBase74 n 9) ∧
    Holds m (regionBase n .staticData + 8 * (n + 1) + p + 16) (L.piece p).card ∧
    (p : ℕ) < n ∧ (L.piece p).card ≤ n := by
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  obtain ⟨cN, -, -⟩ := st.sizes
  refine ⟨dn, db .staticData, db (.slot 8), db (.slot 9), ?_, p.isLt.trans_le cN,
    (Finset.card_le_univ _).trans (by simp)⟩
  have := st.pSize p
  unfold stVec at this
  rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
    regionBase n .staticData + 8 * (n + 1) + p + 16 by ring] at this

end Addr

section Setup

variable {n : ℕ}

@[expose] public def acc36Setup : Stmt :=
  .seq (addConstCell 147 193 1)
  (.seq (bumpCell 148 227 147 8)
  (.seq (bumpCell 148 148 178 1)
  (.seq (derefWordCell 148 16 133) (copyWordCell 246 145))))

public theorem acc36Setup_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) :
    MemSpec acc36Setup m fun k m' ↦
      Holds m' 133 (L.piece p).card ∧ Holds m' 145 (slotBase74 n 9) ∧
      FrameOn (fun a ↦ a = 133 ∨ a = 145 ∨ a = 147 ∨ a = 148) m m' ∧ k = 40 := by
  obtain ⟨cn, cS, -, c246, cP, pn, Pn⟩ := acc36_cells st p
  obtain ⟨e8, e9, -, quad, low, fit, eS⟩ := acc36_lay n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold acc36Setup
  mstep addConstCell_spec cn
  mstep bumpCell_spec (mult := 8) (a := regionBase n .staticData) (b := n + 1)
    (by vr_read cS) (by vr_read)
  mstep bumpCell_spec (mult := 1) (a := regionBase n .staticData + 8 * (n + 1)) (b := p)
    (by vr_read) (by vr_read c178)
  mstep derefWordCell_spec (off := 16) (p := regionBase n .staticData + 8 * (n + 1) + p)
    (by vr_read) (by vr_read cP)
  mlast copyWordCell_spec (src := 246) (dst := 145) (by vr_read c246)
  exact ⟨by vr_read, by vr_read, by vr_frame, rfl⟩

end Setup

section Init

variable {n : ℕ}

macro "acc_frame" : tactic => `(tactic| (repeat (first
  | exact FrameOn.refl _ _
  | assumption
  | refine FrameOn.update ?_ (by omega)
      (by first
        | (unfold acc36W9 acc36Low; omega)
        | (unfold acc36W8 acc36Low; omega)
        | (unfold acc36W acc36W9 acc36W8 acc36Low; omega)))))

@[expose] public def acc36InitBody : Stmt :=
  .seq (storeWordDeref 144 143 0)
  (.seq (storeWordDeref 146 143 1)
  (.seq (addConstCell 143 143 2) (subConstCell 142 142 1)))

@[expose] public def acc36Init : Stmt :=
  .seq acc36Setup
  (.seq (bumpCell 144 145 133 2)
  (.seq (addConstCell 144 144 1)
  (.seq (storeWordDeref 144 145 0)
  (.seq (addConstCell 143 145 1)
  (.seq (copyWordCell 133 142)
  (.seq (storeConstCell 0 146) (whileCell 142 acc36InitBody)))))))

public theorem acc36Init_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) :
    MemSpec acc36Init m fun k m' ↦
      AccAt36 m' (acc36Base n) (L.piece p).card (fun _ ↦ []) (acc36Start n (L.piece p).card) ∧
      Static74 m' ctx L ∧ Holds m' 178 p ∧ FrameOn (acc36W9 n) m m' ∧
      k ≤ 30 * (L.piece p).card + 78 := by
  obtain ⟨cn, cS, c245, c246, cP, pn, Pn⟩ := acc36_cells st p
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  set M := (L.piece p).card with hM
  set B := slotBase74 n 9 with hB
  have eB' : acc36Base n = B := rfl
  have eSt : acc36Start n M = B + 1 + 2 * M := rfl
  rw [eB', eSt]
  unfold acc36Init
  refine MemSpec.bind (acc36Setup_spec st p c178) ?_
  rintro k₀ m₀ ⟨a133, a145, F₀, rfl⟩
  have F₀' : FrameOn (acc36W9 n) m m₀ :=
    F₀.mono fun a h ↦ by unfold acc36W9 acc36Low; omega
  mstep bumpCell_spec (mult := 2) a145 a133
  mstep addConstCell_spec (a := B + 2 * M) (by vr_read)
  mstep storeWordDeref_spec (src := 144) (ptrSlot := 145) (off := 0) (p := B) (by vr_read)
    (by vr_read a145)
  mstep addConstCell_spec (a := B) (by vr_read a145)
  mstep copyWordCell_spec (src := 133) (dst := 142) (by vr_read a133)
  mstep storeConstCell_spec (k := 0) (dst := 146)
  refine MemSpec.mono (MemSpec.countdown_const (c := 26)
    (fun i m' ↦ i ≤ M ∧ Holds m' 142 i ∧ Holds m' 143 (B + 1 + 2 * (M - i)) ∧
      Holds m' 144 (B + 1 + 2 * M) ∧ Holds m' 146 0 ∧ Holds m' B (B + 1 + 2 * M) ∧
      (∀ s, s < M - i → Holds m' (B + 1 + 2 * s) (B + 1 + 2 * M) ∧
        Holds m' (B + 1 + 2 * s + 1) 0) ∧ FrameOn (acc36W9 n) m m')
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_ (N := M) ?_) ?_
  · rintro i m₁ ⟨hi, h142, h143, h144, h146, hBc, hdir, F₁⟩
    unfold acc36InitBody
    mstep storeWordDeref_spec (src := 144) (ptrSlot := 143) (off := 0)
      (p := B + 1 + 2 * (M - (i + 1))) h144 h143
    mstep storeWordDeref_spec (src := 146) (ptrSlot := 143) (off := 1)
      (p := B + 1 + 2 * (M - (i + 1))) (by vr_read h146) (by vr_read h143)
    mstep addConstCell_spec (a := B + 1 + 2 * (M - (i + 1))) (by vr_read h143)
    mlast subConstCell_spec (a := i + 1) (k := 1) (by vr_read h142)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_read h144, by vr_read h146, by vr_read hBc,
      fun s hs ↦ ?_, by acc_frame⟩, by omega⟩
    by_cases hsd : s = M - (i + 1)
    · subst hsd
      exact ⟨by vr_read h144, by vr_read h146⟩
    · obtain ⟨d0, d1⟩ := hdir s (by omega)
      exact ⟨by vr_read d0, by vr_read d1⟩
  · refine ⟨le_rfl, by vr_read, by vr_val, by vr_val, by vr_read, by vr_val,
      fun s hs ↦ by omega, ?_⟩
    refine F₀'.trans ?_
    acc_frame
  · rintro k m' ⟨⟨-, -, -, -, -, hBc, hdir, F⟩, hk⟩
    have hdir' : ∀ s, s < M → Holds m' (B + 1 + 2 * s) (B + 1 + 2 * M) ∧
        Holds m' (B + 1 + 2 * s + 1) 0 := fun s hs ↦ hdir s (by omega)
    have st' : Static74 m' ctx L := pc_static st F fun a h ↦ by
      unfold acc36W9 acc36Low at h; omega
    refine ⟨⟨hBc, ?_, fun _ ↦ B + 1 + 2 * M, fun s hs ↦ ⟨(hdir' s hs).1, (hdir' s hs).2,
      le_rfl, by simp, trivial⟩⟩, st', holds_frame F c178 (by omega)
      (by unfold acc36W9 acc36Low; omega), F, by omega⟩
    have : glTot (fun _ ↦ ([] : List (ℕ × ℕ))) M = 0 := by simp [glTot]
    omega

end Init

section Append

variable {n : ℕ}

public theorem acc36_frame_of {w c C lo hi : ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (k : Keeps c lo hi m m') (s : Same 0 C m m')
    (hW : ∀ i, (C ≤ i ∧ i < c) ∨ (lo ≤ i ∧ i < hi) → W i) : FrameOn W m m' := by
  intro i fi wi
  by_cases h1 : i < C
  · exact s.read fi (Nat.zero_le _) h1
  · refine k.read fi ?_ ?_
    · by_contra h2
      exact wi (hW i (Or.inl ⟨by omega, by omega⟩))
    · by_contra h2
      exact wi (hW i (Or.inr ⟨by omega, by omega⟩))

@[expose] public def accPart36 (a : ℕ → List (ℕ × ℕ)) (rows : List (List (ℕ × ℕ))) (d s : ℕ) :
    List (ℕ × ℕ) :=
  if s < d then accUpd36 a rows s else a s

public theorem glTot_accUpd_le (a : ℕ → List (ℕ × ℕ)) (rows : List (List (ℕ × ℕ))) :
    ∀ d, d ≤ rows.length → glTot (accUpd36 a rows) d ≤ glTot a d + runsBefore rows d
  | 0, _ => by simp [glTot, runsBefore_zero]
  | d + 1, h => by
    have ih := glTot_accUpd_le a rows d (by omega)
    rw [glTot_succ, glTot_succ, runsBefore_succ (show d < rows.length by omega)]
    have e : rows.getD d [] = rows[d] := by simp [List.getD_eq_getElem?_getD, show d < rows.length by omega]
    have : (accUpd36 a rows d).length ≤ (a d).length + rows[d].length := by
      unfold accUpd36; rw [e]; split_ifs <;> omega
    omega

public theorem accPart36_zero (a : ℕ → List (ℕ × ℕ)) (rows : List (List (ℕ × ℕ))) :
    accPart36 a rows 0 = a := by
  funext s; simp [accPart36]

public theorem accPart36_self (a : ℕ → List (ℕ × ℕ)) (rows : List (List (ℕ × ℕ))) (d : ℕ) :
    accPart36 a rows d d = a d := by
  simp [accPart36]

public theorem accPart36_succ_self (a : ℕ → List (ℕ × ℕ)) (rows : List (List (ℕ × ℕ))) (d : ℕ) :
    accPart36 a rows (d + 1) d = accUpd36 a rows d := by
  simp [accPart36]

public theorem accPart36_succ_ne {a : ℕ → List (ℕ × ℕ)} {rows : List (List (ℕ × ℕ))} {d s : ℕ}
    (h : s ≠ d) : accPart36 a rows (d + 1) s = accPart36 a rows d s := by
  unfold accPart36
  by_cases h1 : s < d
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

public theorem accPart36_lt {a : ℕ → List (ℕ × ℕ)} {rows : List (List (ℕ × ℕ))} {d s : ℕ}
    (h : s < d) : accPart36 a rows d s = accUpd36 a rows s := by
  simp [accPart36, h]

public theorem accUpd36_of_zero {a : ℕ → List (ℕ × ℕ)} {rows : List (List (ℕ × ℕ))} {s : ℕ}
    (h : (rows.getD s []).length = 0) : accUpd36 a rows s = a s := by
  unfold accUpd36; rw [if_pos h]

public theorem accUpd36_of_ne {a : ℕ → List (ℕ × ℕ)} {rows : List (List (ℕ × ℕ))} {s : ℕ}
    (h : (rows.getD s []).length ≠ 0) : accUpd36 a rows s = rows.getD s [] := by
  unfold accUpd36; rw [if_neg h]

@[expose] public def acc36Copy : Stmt :=
  .seq (storeWordDeref 144 143 0)
  (.seq (storeWordDeref 128 143 1)
  (.seq (copyWordCell 144 130)
  (.seq (copyRuns 128) (copyWordCell 130 144))))

public theorem acc36Copy_spec {w : ℕ} {m : Mem w} {r src dirp c : ℕ} {row : List (ℕ × ℕ)}
    (hr : row.length = r) (h128 : Holds m 128 r) (h129 : Holds m 129 src)
    (h143 : Holds m 143 dirp) (h144 : Holds m 144 c) (words : RunPairWords m src row)
    (srcLo : 150 ≤ src) (srcDir : src + 3 * r ≤ dirp) (dirHi : dirp + 2 ≤ c)
    (fit : c + 3 * r < 2 ^ w) :
    MemSpec acc36Copy m fun k m' ↦
      Holds m' dirp c ∧ Holds m' (dirp + 1) r ∧ RunPairWords m' c row ∧
      Holds m' 144 (c + 3 * r) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 132) ∨ x = 144 ∨ x = dirp ∨ x = dirp + 1 ∨
        (c ≤ x ∧ x < c + 3 * r)) m m' ∧ k ≤ 50 * r + 25 := by
  subst hr
  unfold acc36Copy
  mstep storeWordDeref_spec (src := 144) (ptrSlot := 143) (off := 0) (p := dirp) h144 h143
  mstep storeWordDeref_spec (src := 128) (ptrSlot := 143) (off := 1) (p := dirp)
    (by vr_read h128) (by vr_read h143)
  mstep copyWordCell_spec (src := 144) (dst := 130) (by vr_read h144)
  have srcSame : Same src (src + 3 * row.length) m
      (cellUpdate (cellUpdate (cellUpdate m (dirp + 0) (.word (BitVec.ofNat w c)))
        (dirp + 1) (.word (BitVec.ofNat w row.length))) 130 (.word (BitVec.ofNat w c))) := by
    rl_same
  refine MemSpec.bind (copyRuns_spec_apart (C := 128) (src := src) (dst := c) (runs := row)
    (by omega) (by omega) fit (by vr_read h128) (by vr_read h129) (by vr_read)
    (runPairWords_of_same words srcSame (by omega))) ?_
  rintro k₁ m₁ ⟨rw₁, -, c2, keep, same, hk⟩
  mlast copyWordCell_spec (src := 130) (dst := 144) c2
  have r0 : Holds m₁ dirp c := by
    rw [Holds, keep.read (by omega) (by omega) (Or.inl (by omega))]; vr_read
  have r1 : Holds m₁ (dirp + 1) row.length := by
    rw [Holds, keep.read (by omega) (by omega) (Or.inl (by omega))]; vr_read
  have F₁ : FrameOn (fun x ↦ (128 ≤ x ∧ x < 132) ∨ x = 144 ∨ x = dirp ∨ x = dirp + 1 ∨
      (c ≤ x ∧ x < c + 3 * row.length)) m m₁ := by
    refine FrameOn.trans (m₂ := cellUpdate (cellUpdate (cellUpdate m (dirp + 0)
      (.word (BitVec.ofNat w c))) (dirp + 1) (.word (BitVec.ofNat w row.length))) 130
      (.word (BitVec.ofNat w c))) (by vr_frame) ?_
    exact acc36_frame_of keep same fun x h ↦ by omega
  refine ⟨by vr_read r0, by vr_read r1, runPairWords_of_same rw₁ (by rl_same) (by omega),
    by vr_read, by vr_frame, by omega⟩

@[expose] public def acc36AppBody : Stmt :=
  .seq (rowListLocate 128)
  (.seq (iteCell 128 skipStmt acc36Copy)
  (.seq (addConstCell 134 134 1)
  (.seq (addConstCell 143 143 2) (subConstCell 142 142 1))))

@[expose] public def acc36Append : Stmt :=
  .seq acc36Setup
  (.seq (copyWordCell 245 132)
  (.seq (storeConstCell 0 134)
  (.seq (derefWordCell 145 0 144)
  (.seq (addConstCell 143 145 1)
  (.seq (copyWordCell 133 142)
  (.seq (whileCell 142 acc36AppBody) (storeWordDeref 144 145 0)))))))

set_option maxHeartbeats 4000000 in

public theorem acc36Append_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) {rows : List (List (ℕ × ℕ))} (hlen : rows.length = (L.piece p).card)
    (src : RowList74 m (slotBase74 n 8) rows) {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur)
    (cap : cur + 3 * runsBefore rows rows.length ≤ acc36Base n + seg n) :
    MemSpec acc36Append m fun k m' ↦
      AccAt36 m' (acc36Base n) (L.piece p).card (accUpd36 a rows)
        (cur + 3 * runsBefore rows rows.length) ∧
      RowList74 m' (slotBase74 n 8) rows ∧ Static74 m' ctx L ∧ Holds m' 178 p ∧
      FrameOn (acc36W9 n) m m' ∧
      k ≤ 50 * runsBefore rows rows.length + 104 * (L.piece p).card + 80 := by
  obtain ⟨cn, cS, c245, c246, cP, pn, Pn⟩ := acc36_cells st p
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  set M := (L.piece p).card with hM
  set B := slotBase74 n 9 with hB
  set S8 := slotBase74 n 8 with hS8
  set Lb := runsBefore rows rows.length with hLb
  have eB' : acc36Base n = B := rfl
  rw [eB'] at acc cap ⊢
  obtain ⟨hBc, hle, ptr0, hp0⟩ := acc
  have rbM : runsBefore rows M = Lb := by rw [hLb, hlen]
  have cells8 : rowListCells rows ≤ seg n := by
    unfold rowListCells; rw [← hLb, hlen]; omega
  have offW8 : ∀ x, S8 ≤ x → x < S8 + rowListCells rows → ¬ acc36W9 n x := fun x l u w ↦ by
    unfold acc36W9 acc36Low at w; omega
  unfold acc36Append
  refine MemSpec.bind (acc36Setup_spec st p c178) ?_
  rintro k₀ m₀ ⟨a133, a145, F₀, rfl⟩
  have F₀' : FrameOn (acc36W9 n) m m₀ :=
    F₀.mono fun a h ↦ by unfold acc36W9 acc36Low; omega
  have hB₀ : Holds m₀ (B + 0) cur := by
    rw [Nat.add_zero]; exact holds_frame F₀ hBc (by omega) (by omega)
  mstep copyWordCell_spec (src := 245) (dst := 132)
    (by rw [F₀.read (by omega) (by omega)]; exact c245)
  mstep storeConstCell_spec (k := 0) (dst := 134)
  mstep derefWordCell_spec (ptrSlot := 145) (off := 0) (dst := 144) (p := B) (by vr_read a145)
    (by vr_read hB₀)
  mstep addConstCell_spec (a := B) (by vr_read a145)
  mstep copyWordCell_spec (src := 133) (dst := 142) (by vr_read a133)

  set Inv : ℕ → Mem (wordWidth 96 n) → Prop := fun i m' ↦
    i ≤ M ∧ Holds m' 142 i ∧ Holds m' 134 (M - i) ∧ Holds m' 143 (B + 1 + 2 * (M - i)) ∧
    Holds m' 144 (cur + 3 * runsBefore rows (M - i)) ∧ Holds m' 132 S8 ∧ Holds m' 133 M ∧
    Holds m' 145 B ∧
    (∃ ptr : ℕ → ℕ, ∀ s, s < M →
      Holds m' (B + 1 + 2 * s) (ptr s) ∧
      Holds m' (B + 1 + 2 * s + 1) (accPart36 a rows (M - i) s).length ∧
      B + 1 + 2 * M ≤ ptr s ∧
      ptr s + 3 * (accPart36 a rows (M - i) s).length ≤ cur + 3 * runsBefore rows (M - i) ∧
      RunPairWords m' (ptr s) (accPart36 a rows (M - i) s)) ∧
    FrameOn (acc36W9 n) m m' with hInv
  refine MemSpec.bind (Q₁ := fun k m' ↦ Inv 0 m' ∧ k ≤ (104 * M + 50 * (Lb - runsBefore rows (M - M))) + 3)
    (gl_countdown_pot Inv (fun i ↦ 104 * i + 50 * (Lb - runsBefore rows (M - i))) (by omega)
      (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_ (N := M) ?_) ?_
  ·
    rintro i m₁ ⟨hi, h142, h134, h143, h144, h132, h133, h145, ⟨ptr, hp⟩, F₁⟩
    set d := M - (i + 1) with hd
    have dM : d < M := by omega
    have hdl : d < rows.length := by omega
    have hdi : M - i = d + 1 := by omega
    have rbs := runsBefore_succ hdl
    have rbm := runsBefore_mono (rows := rows) (show d + 1 ≤ rows.length by omega)
    have rbm0 := runsBefore_mono (rows := rows) (show d ≤ rows.length by omega)
    have rbL : runsBefore rows rows.length = Lb := rfl
    set row := rows[d] with hrow
    have list₁ : RowListBuild74 m₁ S8 M rows := by
      have := rowList_frame F₁ src offW8
      rw [← hlen]; exact this
    have getD : rows.getD d [] = row := by
      simp [List.getD_eq_getElem?_getD, hdl, hrow]
    unfold acc36AppBody
    refine MemSpec.bind (rowListLocate_spec (C := 128) (b := S8) (k := M) (i := d) (by omega)
      list₁ hdl h132 h133 h134) ?_
    rintro k₂ m₂ ⟨l128, l129, -, keep₂, same₂, low₂, rfl⟩
    have F₂ : FrameOn (fun x ↦ x = 128 ∨ x = 129 ∨ (137 ≤ x ∧ x < 140)) m₁ m₂ := by
      intro x fx wx
      by_cases h1 : x < 128
      · exact low₂.read fx (Nat.zero_le _) h1
      by_cases h2 : 130 ≤ x ∧ x < 137
      · exact same₂.read fx h2.1 h2.2
      · exact keep₂.read fx (by omega) (by omega)
    have g₂ : ∀ x v, Holds m₁ x v → x < 2 ^ wordWidth 96 n →
        ¬ (x = 128 ∨ x = 129 ∨ (137 ≤ x ∧ x < 140)) →
        Holds m₂ x v := fun x v h fx wx ↦ holds_frame F₂ h fx wx
    have src₂ : RunPairWords m₂ (S8 + M + 1 + 3 * runsBefore rows d) row := by
      have := list₁.row hdl
      exact runPairWords_of_same this (F₂.same fun x l u ↦ by omega) (by omega)

    set cd := cur + 3 * runsBefore rows d with hcd
    refine MemSpec.bind (Q₁ := fun k m₃ ↦ k ≤ 50 * row.length + 29 ∧
      Holds m₃ 142 (i + 1) ∧ Holds m₃ 134 d ∧ Holds m₃ 143 (B + 1 + 2 * d) ∧
      Holds m₃ 144 (cur + 3 * runsBefore rows (d + 1)) ∧ Holds m₃ 132 S8 ∧ Holds m₃ 133 M ∧
      Holds m₃ 145 B ∧
      (∃ ptr : ℕ → ℕ, ∀ s, s < M →
        Holds m₃ (B + 1 + 2 * s) (ptr s) ∧
        Holds m₃ (B + 1 + 2 * s + 1) (accPart36 a rows (d + 1) s).length ∧
        B + 1 + 2 * M ≤ ptr s ∧
        ptr s + 3 * (accPart36 a rows (d + 1) s).length ≤ cur + 3 * runsBefore rows (d + 1) ∧
        RunPairWords m₃ (ptr s) (accPart36 a rows (d + 1) s)) ∧
      FrameOn (acc36W9 n) m m₃) ?_ ?_
    · by_cases hz : row.length = 0
      ·
        have z128 : m₂ (BitVec.ofNat (wordWidth 96 n) 128) = some (.word 0) := by
          rw [l128, hz]; rfl
        refine MemSpec.iteCell_zero z128 ?_
        refine MemSpec.mono (skipStmt_spec m₂) ?_
        rintro k₃ m₃ ⟨rfl, rfl⟩
        refine ⟨by omega, g₂ _ _ h142 (by omega) (by omega), g₂ _ _ h134 (by omega) (by omega),
          g₂ _ _ h143 (by omega) (by omega), ?_, g₂ _ _ h132 (by omega) (by omega),
          g₂ _ _ h133 (by omega) (by omega), g₂ _ _ h145 (by omega) (by omega),
          ⟨ptr, fun s hs ↦ ?_⟩, F₁.trans (F₂.mono fun x h ↦ by unfold acc36W9 acc36Low; omega)⟩
        · rw [rbs, hz, Nat.add_zero]; exact g₂ _ _ h144 (by omega) (by omega)
        · have e : accPart36 a rows (d + 1) s = accPart36 a rows d s := by
            by_cases hsd : s = d
            · subst hsd
              rw [accPart36_succ_self, accPart36_self, accUpd36_of_zero (by rw [getD]; exact hz)]
            · exact accPart36_succ_ne hsd
          rw [e]
          obtain ⟨d0, d1, lo, hi', rw₁⟩ := hp s hs
          refine ⟨g₂ _ _ d0 (by omega) (by omega), g₂ _ _ d1 (by omega) (by omega), lo,
            by rw [rbs, hz, Nat.add_zero]; exact hi', ?_⟩
          exact runPairWords_of_same rw₁ (F₂.same fun x l u ↦ by omega) (by omega)
      ·
        have nz : BitVec.ofNat (wordWidth 96 n) row.length ≠ 0 :=
          ofNat_word_ne_zero (by omega) (by omega)
        refine MemSpec.iteCell_nonzero l128 nz ?_
        refine MemSpec.mono (acc36Copy_spec (r := row.length)
          (src := S8 + M + 1 + 3 * runsBefore rows d) (dirp := B + 1 + 2 * d) (c := cd) rfl
          l128 l129 (g₂ _ _ h143 (by omega) (by omega)) (g₂ _ _ h144 (by omega) (by omega)) src₂
          (by omega) (by omega) (by omega) (by omega)) ?_
        rintro k₃ m₃ ⟨d0, d1, rw₃, q144, F₃, hk₃⟩
        have g₃ : ∀ x v, Holds m₂ x v → x < 2 ^ wordWidth 96 n → ¬ ((128 ≤ x ∧ x < 132) ∨
            x = 144 ∨ x = B + 1 + 2 * d ∨ x = B + 1 + 2 * d + 1 ∨
            (cd ≤ x ∧ x < cd + 3 * row.length)) → Holds m₃ x v :=
          fun x v h fx wx ↦ holds_frame F₃ h fx wx
        have g : ∀ x v, Holds m₁ x v → 150 ≤ x → x < cd → x ≠ B + 1 + 2 * d →
            x ≠ B + 1 + 2 * d + 1 → Holds m₃ x v := fun x v h l u n1 n2 ↦
          g₃ _ _ (g₂ _ _ h (by omega) (by omega)) (by omega)
            (by intro hh; rcases hh with hh | hh | hh | hh | hh <;> omega)
        have gl : ∀ x v, Holds m₁ x v → (132 ≤ x ∧ x < 137 ∨ 140 ≤ x ∧ x < 150) → x ≠ 144 →
            Holds m₃ x v :=
          fun x v h l n1 ↦ g₃ _ _ (g₂ _ _ h (by omega) (by omega)) (by omega)
            (by intro hh; rcases hh with hh | hh | hh | hh | hh <;> omega)
        refine ⟨by omega, gl _ _ h142 (by omega) (by omega),
          gl _ _ h134 (by omega) (by omega),
          gl _ _ h143 (by omega) (by omega), ?_,
          gl _ _ h132 (by omega) (by omega),
          gl _ _ h133 (by omega) (by omega),
          gl _ _ h145 (by omega) (by omega),
          ⟨fun s ↦ if s = d then cd else ptr s, fun s hs ↦ ?_⟩, ?_⟩
        · rw [rbs]; rw [hcd] at q144; rw [show cur + 3 * (runsBefore rows d + row.length) =
            cur + 3 * runsBefore rows d + 3 * row.length by ring]; exact q144
        · by_cases hsd : s = d
          · have e : accPart36 a rows (s + 1) s = row := by
              rw [hsd, accPart36_succ_self, accUpd36_of_ne (by rw [getD]; exact hz), getD]
            beta_reduce
            rw [if_pos hsd, ← hsd, e]
            rw [← hsd] at d0 d1
            refine ⟨d0, d1, by omega, by rw [hsd, rbs]; omega, rw₃⟩
          · beta_reduce
            rw [if_neg hsd, accPart36_succ_ne hsd]
            obtain ⟨d0', d1', lo, hi', rw₁⟩ := hp s hs
            refine ⟨g _ _ d0' (by omega) (by omega) (by omega) (by omega),
              g _ _ d1' (by omega) (by omega) (by omega) (by omega), lo, by rw [rbs]; omega, ?_⟩
            refine runPairWords_of_same (runPairWords_of_same rw₁
              (F₂.same fun x l u ↦ by omega) (by omega)) (F₃.same fun x l u ↦ ?_) (by omega)
            intro hh; rcases hh with hh | hh | hh | hh | hh <;> omega
        · refine (F₁.trans (F₂.mono fun x h ↦ ?_)).trans (F₃.mono fun x h ↦ ?_)
          · unfold acc36W9 acc36Low; omega
          · unfold acc36W9 acc36Low; omega
    ·
      rintro k₃ m₃ ⟨hk₃, q142, q134, q143, q144, q132, q133, q145, ⟨ptr', hp'⟩, F₃⟩
      mstep addConstCell_spec (a := d) q134
      mstep addConstCell_spec (a := B + 1 + 2 * d) (by vr_read q143)
      mlast subConstCell_spec (a := i + 1) (k := 1) (by vr_read q142)
      refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, by vr_read q132, by vr_read q133,
        by vr_read q145, ⟨ptr', fun s hs ↦ ?_⟩, by acc_frame⟩, ?_⟩
      · rw [hdi]; vr_read q144
      · rw [hdi]
        obtain ⟨d0, d1, lo, hi', rw₁⟩ := hp' s hs
        refine ⟨by vr_read d0, by vr_read d1, lo, hi', runPairWords_of_same rw₁ (by rl_same)
          (by omega)⟩
      · rw [hdi]
        have rbd : runsBefore rows (d + 1) ≤ Lb := rbm
        omega
  ·
    refine ⟨le_rfl, by vr_read, by vr_val, by vr_val, ?_, by vr_read, by vr_read a133,
      by vr_read a145, ⟨ptr0, fun s hs ↦ ?_⟩, by refine F₀'.trans ?_; acc_frame⟩
    · rw [Nat.sub_self, runsBefore_zero, Nat.mul_zero, Nat.add_zero]; vr_read
    · rw [Nat.sub_self, accPart36_zero]
      obtain ⟨d0, d1, lo, hi', rw₁⟩ := hp0 s hs
      have d0' := holds_frame F₀ d0 (by omega) (by omega)
      have d1' := holds_frame F₀ d1 (by omega) (by omega)
      have rw₁' := runPairWords_of_same rw₁ (F₀.same fun x l u ↦ by omega) (by omega)
      refine ⟨by vr_read d0', by vr_read d1', lo, by rw [runsBefore_zero]; omega, ?_⟩
      exact runPairWords_of_same rw₁' (by rl_same) (by omega)
  ·
    rintro k₁ m₁ ⟨⟨-, -, -, -, h144, -, -, h145, ⟨ptr, hp⟩, F₁⟩, hk₁⟩
    rw [Nat.sub_zero, rbM] at h144
    rw [Nat.sub_zero] at hp
    mlast storeWordDeref_spec (src := 144) (ptrSlot := 145) (off := 0) (p := B) h144 h145
    have F₂ : FrameOn (acc36W9 n) m (cellUpdate m₁ (B + 0)
        (.word (BitVec.ofNat (wordWidth 96 n) (cur + 3 * Lb)))) := by acc_frame
    have gt := glTot_accUpd_le a rows M (by omega)
    rw [rbM] at gt
    refine ⟨⟨by vr_read, by omega, ptr, fun s hs ↦ ?_⟩, rowList_frame F₂ src offW8,
      pc_static st F₂ fun a h ↦ by unfold acc36W9 acc36Low at h; omega,
      holds_frame F₂ c178 (by omega) (by unfold acc36W9 acc36Low; omega), F₂, ?_⟩
    · obtain ⟨d0, d1, lo, hi', rw₁⟩ := hp s hs
      rw [accPart36_lt hs] at d1 hi' rw₁
      rw [rbM] at hi'
      exact ⟨by vr_read d0, by vr_read d1, lo, hi', runPairWords_of_same rw₁ (by rl_same)
        (by omega)⟩
    · simp only [Nat.sub_self, runsBefore_zero, Nat.sub_zero] at hk₁
      omega

end Append

section Export

variable {n : ℕ}

@[expose] public def acc36Export : Stmt :=
  .seq acc36Setup
  (.seq (copyWordCell 245 132) (.seq (addConstCell 141 145 1) (glCopyRowsProgram 128)))

public theorem acc36Export_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur)
    (cap : cur ≤ acc36Base n + seg n) :
    MemSpec acc36Export m fun k m' ↦
      RowList74 m' (slotBase74 n 8) (glRows a (L.piece p).card) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card a cur ∧ Static74 m' ctx L ∧ Holds m' 178 p ∧
      FrameOn (acc36W8 n) m m' ∧
      k ≤ 50 * glTot a (L.piece p).card + 101 * (L.piece p).card + 75 := by
  obtain ⟨cn, cS, c245, c246, cP, pn, Pn⟩ := acc36_cells st p
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  set M := (L.piece p).card with hM
  set B := slotBase74 n 9 with hB
  set S8 := slotBase74 n 8 with hS8
  set G := glTot a M with hG
  have eB' : acc36Base n = B := rfl
  rw [eB'] at acc cap ⊢
  obtain ⟨hBc, hle, ptr, hp⟩ := id acc
  unfold acc36Export
  refine MemSpec.bind (acc36Setup_spec st p c178) ?_
  rintro k₀ m₀ ⟨a133, a145, F₀, rfl⟩
  mstep copyWordCell_spec (src := 245) (dst := 132)
    (by rw [F₀.read (by omega) (by omega)]; exact c245)
  mstep addConstCell_spec (a := B) (dst := 141) (by vr_read a145)
  have F₁ : FrameOn (fun x ↦ 128 ≤ x ∧ x < 150) m (cellUpdate (cellUpdate m₀ 132
      (.word (BitVec.ofNat (wordWidth 96 n) S8))) 141
      (.word (BitVec.ofNat (wordWidth 96 n) (B + 1)))) := by
    refine (F₀.mono fun x h ↦ by omega).trans ?_
    vr_frame
  refine MemSpec.mono (glCopyRows_spec (C := 128) (D := S8) (HD := B + 1) (M := M) (ptr := ptr)
    (row := a) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    (fun s hs ↦ by obtain ⟨-, -, lo, hi, -⟩ := hp s hs; exact ⟨by omega, Or.inl (by omega),
      by omega⟩)
    (fun s hs ↦ by
      obtain ⟨d0, d1, -, -, -⟩ := hp s hs
      exact ⟨holds_frame F₁ d0 (by omega) (by omega), holds_frame F₁ d1 (by omega) (by omega)⟩)
    (fun s hs ↦ by
      obtain ⟨-, -, lo, hi, rw⟩ := hp s hs
      exact runPairWords_of_same rw (F₁.same fun x l u ↦ by omega) (by omega))
    (by vr_read) (by vr_read a133) (by vr_read)) ?_
  rintro k m' ⟨list, keep, same, hk⟩
  have cells := glRows_cells a M
  have F₂ : FrameOn (acc36W8 n) m m' := by
    refine (F₁.mono fun x h ↦ by unfold acc36W8 acc36Low; omega).trans ?_
    exact acc36_frame_of keep same fun x h ↦ by unfold acc36W8 acc36Low; omega
  refine ⟨list, acc.of_frame F₂ (by omega) fun x l u w ↦ by unfold acc36W8 acc36Low at w; omega,
    pc_static st F₂ fun a h ↦ by unfold acc36W8 acc36Low at h; omega,
    holds_frame F₂ c178 (by omega) (by unfold acc36W8 acc36Low; omega), F₂, by omega⟩

end Export

section Sem

variable {n : ℕ}

public theorem glTot_congr {a b : ℕ → List (ℕ × ℕ)} {d : ℕ} (h : ∀ s, s < d → a s = b s) :
    glTot a d = glTot b d := by
  unfold glTot
  congr 1
  exact List.map_congr_left fun s hs ↦ by rw [h s (List.mem_range.mp hs)]

public theorem glRows_congr {a b : ℕ → List (ℕ × ℕ)} {d : ℕ} (h : ∀ s, s < d → a s = b s) :
    glRows a d = glRows b d :=
  List.map_congr_left fun s hs ↦ h s (List.mem_range.mp hs)

public theorem AccAt36.congr {w B M cur : ℕ} {a b : ℕ → List (ℕ × ℕ)} {m : Mem w}
    (h : AccAt36 m B M a cur) (e : ∀ s, s < M → a s = b s) : AccAt36 m B M b cur := by
  obtain ⟨hB, hle, ptr, hp⟩ := h
  refine ⟨hB, by rw [← glTot_congr e]; exact hle, ptr, fun s hs ↦ ?_⟩
  rw [← e s hs]
  exact hp s hs

public theorem glTot_eq_sum (a : ℕ → List (ℕ × ℕ)) :
    ∀ d, glTot a d = ∑ t ∈ Finset.range d, (a t).length
  | 0 => by simp [glTot]
  | d + 1 => by rw [glTot_succ, Finset.sum_range_succ, glTot_eq_sum a d]

public theorem glTot_posRow36 {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (r : Fin n → List (ℕ × ℕ)) :
    glTot (posRow36 L p r) (L.piece p).card = ∑ v ∈ L.piece p, (r v).length := by
  rw [glTot_eq_sum, ← StaticData74.sum_piece_positions hv p (fun v ↦ (r v).length)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold posRow36
  split_ifs <;> rfl

public theorem runsBefore_pieceRows74 {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (r : Fin n → List (ℕ × ℕ)) :
    runsBefore (L.pieceRows74 p r) (L.pieceRows74 p r).length = ∑ v ∈ L.piece p, (r v).length := by
  rw [pieceRows74_eq_glRows, glRows_runsBefore, glTot_posRow36 hv]

public theorem pieceRows74_getD {L : StaticData74 n} (p : Fin L.count)
    (r : Fin n → List (ℕ × ℕ)) {s : ℕ} (hs : s < (L.piece p).card) :
    (L.pieceRows74 p r).getD s [] = posRow36 L p r s := by
  rw [pieceRows74_eq_glRows]
  simp [glRows, List.getD_eq_getElem?_getD, hs]

public theorem posRow36_member {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) {s : ℕ} (hs : s < (L.piece p).card)
    (hh : L.pieceStart p + s < n) : L.member ⟨L.pieceStart p + s, hh⟩ ∈ L.piece p :=
  (L.mem_piece).mpr ((hv.member_pieceOf_eq_iff p ⟨L.pieceStart p + s, hh⟩).mpr
    ⟨by show L.pieceStart p ≤ L.pieceStart p + s; omega,
      by show L.pieceStart p + s < L.pieceStart p + (L.piece p).card; omega⟩)

public theorem accUpd36_congr {a b : ℕ → List (ℕ × ℕ)} {rows : List (List (ℕ × ℕ))} {s : ℕ}
    (h : a s = b s) : accUpd36 a rows s = accUpd36 b rows s := by
  unfold accUpd36; rw [h]

public theorem accUpd36_batch {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) {I J : Finset (Fin n)}
    {o U : Fin n → List (ℕ × ℕ)} (off : ∀ v ∈ L.piece p, v ∉ I → o v = [])
    (on : ∀ v ∈ I, o v = U v) {s : ℕ} (hs : s < (L.piece p).card) :
    accUpd36 (posRow36 L p (restr36 J U)) (L.pieceRows74 p o) s =
      posRow36 L p (restr36 (J ∪ I) U) s := by
  unfold accUpd36
  rw [pieceRows74_getD p o hs]
  unfold posRow36
  by_cases hh : L.pieceStart p + s < n
  · simp only [hh, dite_true]
    have mem := posRow36_member hv p hs hh
    set v := L.member ⟨L.pieceStart p + s, hh⟩
    unfold restr36
    by_cases hI : v ∈ I
    · rw [on v hI]
      have hJI : v ∈ J ∪ I := Finset.mem_union_right _ hI
      rw [if_pos hJI]
      split_ifs with h1 h2 <;> first | rfl | exact (List.eq_nil_of_length_eq_zero h1).symm
    · rw [off v mem hI]
      have e : (v ∈ J ∪ I) ↔ v ∈ J := by simp [hI]
      simp only [List.length_nil, if_true, e]
  · simp [hh]

public theorem accUpd36_two {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) {I₁ I₂ : Finset (Fin n)}
    {o₁ o₂ U : Fin n → List (ℕ × ℕ)}
    (off₁ : ∀ v ∈ L.piece p, v ∉ I₁ → o₁ v = []) (on₁ : ∀ v ∈ I₁, o₁ v = U v)
    (off₂ : ∀ v ∈ L.piece p, v ∉ I₂ → o₂ v = []) (on₂ : ∀ v ∈ I₂, o₂ v = U v)
    {s : ℕ} (hs : s < (L.piece p).card) :
    accUpd36 (accUpd36 (fun _ ↦ []) (L.pieceRows74 p o₁)) (L.pieceRows74 p o₂) s =
      posRow36 L p (restr36 (I₁ ∪ I₂) U) s := by
  have e0 : ∀ t, (fun _ ↦ ([] : List (ℕ × ℕ))) t = posRow36 L p (restr36 ∅ U) t := by
    intro t; unfold posRow36 restr36; split_ifs <;> simp_all
  have e1 : ∀ t, t < (L.piece p).card →
      accUpd36 (fun _ ↦ []) (L.pieceRows74 p o₁) t = posRow36 L p (restr36 I₁ U) t := by
    intro t ht
    rw [show (fun _ ↦ ([] : List (ℕ × ℕ))) = posRow36 L p (restr36 ∅ U) from funext e0,
      accUpd36_batch hv p off₁ on₁ ht, Finset.empty_union]
  have : accUpd36 (accUpd36 (fun _ ↦ []) (L.pieceRows74 p o₁)) (L.pieceRows74 p o₂) s =
      accUpd36 (posRow36 L p (restr36 I₁ U)) (L.pieceRows74 p o₂) s := by
    exact accUpd36_congr (e1 s hs)
  rw [this, accUpd36_batch hv p off₂ on₂ hs]

end Sem

section Two

variable {n : ℕ}

public theorem posRow36_nil (L : StaticData74 n) (p : Fin L.count) :
    posRow36 L p (fun _ ↦ []) = fun _ ↦ [] := by
  funext s; unfold posRow36; split_ifs <;> rfl

public theorem acc36Empty_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) :
    MemSpec (.seq acc36Init acc36Export) m fun k m' ↦
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p (fun _ ↦ [])) ∧ Static74 m' ctx L ∧
      Holds m' 178 p ∧ FrameOn (acc36W n) m m' ∧ k ≤ 131 * (L.piece p).card + 153 := by
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  refine MemSpec.bind (acc36Init_spec st p c178) ?_
  rintro k₁ m₁ ⟨acc₁, st₁, h178₁, F₁, hk₁⟩
  refine MemSpec.mono (acc36Export_spec st₁ p h178₁ acc₁
    (by unfold acc36Start; omega)) ?_
  rintro k₂ m₂ ⟨list, -, st₂, h178₂, F₂, hk₂⟩
  have g0 : glTot (fun _ ↦ ([] : List (ℕ × ℕ))) (L.piece p).card = 0 := by simp [glTot]
  refine ⟨?_, st₂, h178₂, (F₁.mono fun x h ↦ Or.inl h).trans (F₂.mono fun x h ↦ Or.inr h),
    by omega⟩
  rw [pieceRows74_eq_glRows, posRow36_nil]
  exact list

@[expose] public def acc36Two (X₁ X₂ : Stmt) : Stmt :=
  .seq acc36Init (.seq X₁ (.seq acc36Append (.seq X₂ (.seq acc36Append acc36Export))))

set_option maxHeartbeats 4000000 in

public theorem acc36Two_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) {X₁ X₂ : Stmt} {J : Mem (wordWidth 96 n) → Prop}
    {W₁ W₂ : ℕ → Prop} {c₁ c₂ : ℕ} {I₁ I₂ : Finset (Fin n)} {o₁ o₂ U : Fin n → List (ℕ × ℕ)}
    (j0 : J m) (hJ : ∀ m m', J m → FrameOn (acc36W n) m m' → J m')
    (hX₁ : ∀ m, J m → Static74 m ctx L → Holds m 178 p → MemSpec X₁ m fun k m' ↦
      J m' ∧ Static74 m' ctx L ∧ Holds m' 178 p ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p o₁) ∧ FrameOn W₁ m m' ∧ k ≤ c₁)
    (hX₂ : ∀ m, J m → Static74 m ctx L → Holds m 178 p → MemSpec X₂ m fun k m' ↦
      J m' ∧ Static74 m' ctx L ∧ Holds m' 178 p ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p o₂) ∧ FrameOn W₂ m m' ∧ k ≤ c₂)
    (off9₁ : ∀ x, acc36Base n ≤ x → x < acc36Base n + seg n → ¬ W₁ x)
    (off9₂ : ∀ x, acc36Base n ≤ x → x < acc36Base n + seg n → ¬ W₂ x)
    (off₁ : ∀ v ∈ L.piece p, v ∉ I₁ → o₁ v = []) (on₁ : ∀ v ∈ I₁, o₁ v = U v)
    (off₂ : ∀ v ∈ L.piece p, v ∉ I₂ → o₂ v = []) (on₂ : ∀ v ∈ I₂, o₂ v = U v)
    (cap : 1 + 2 * (L.piece p).card + 3 * (∑ v ∈ L.piece p, (o₁ v).length +
      ∑ v ∈ L.piece p, (o₂ v).length) ≤ seg n) :
    MemSpec (acc36Two X₁ X₂) m fun k m' ↦
      J m' ∧ Static74 m' ctx L ∧ Holds m' 178 p ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p (restr36 (I₁ ∪ I₂) U)) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card (posRow36 L p (restr36 (I₁ ∪ I₂) U))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ L.piece p, (o₁ v).length +
          3 * ∑ v ∈ L.piece p, (o₂ v).length) ∧
      k ≤ (30 * (L.piece p).card + 78) + c₁ +
        (50 * ∑ v ∈ L.piece p, (o₁ v).length + 104 * (L.piece p).card + 80) + c₂ +
        (50 * ∑ v ∈ L.piece p, (o₂ v).length + 104 * (L.piece p).card + 80) +
        (50 * (∑ v ∈ L.piece p, (o₁ v).length + ∑ v ∈ L.piece p, (o₂ v).length) +
          101 * (L.piece p).card + 75) := by
  have hv := st.valid
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have rb₁ := runsBefore_pieceRows74 hv p o₁
  have rb₂ := runsBefore_pieceRows74 hv p o₂
  have len₁ := L.pieceRows74_length p o₁
  have len₂ := L.pieceRows74_length p o₂
  have eSt : acc36Start n (L.piece p).card = acc36Base n + 1 + 2 * (L.piece p).card := rfl
  unfold acc36Two
  refine MemSpec.bind (acc36Init_spec st p c178) ?_
  rintro k₁ m₁ ⟨acc₁, st₁, h178₁, F₁, hk₁⟩
  have j₁ := hJ m m₁ j0 (F₁.mono fun x h ↦ Or.inl h)
  refine MemSpec.bind (hX₁ m₁ j₁ st₁ h178₁) ?_
  rintro k₂ m₂ ⟨j₂, st₂, h178₂, l₂, F₂, hk₂⟩
  have acc₂ := acc₁.of_frame F₂ (by omega) fun x l u ↦ off9₁ x l (by omega)
  refine MemSpec.bind (acc36Append_spec st₂ p h178₂ len₁ l₂ acc₂ (by rw [rb₁]; omega)) ?_
  rintro k₃ m₃ ⟨acc₃, -, st₃, h178₃, F₃, hk₃⟩
  rw [rb₁] at acc₃ hk₃
  have j₃ := hJ _ _ j₂ (F₃.mono fun x h ↦ Or.inl h)
  refine MemSpec.bind (hX₂ m₃ j₃ st₃ h178₃) ?_
  rintro k₄ m₄ ⟨j₄, st₄, h178₄, l₄, F₄, hk₄⟩
  have acc₄ := acc₃.of_frame F₄ (by omega) fun x l u ↦ off9₂ x l (by omega)
  refine MemSpec.bind (acc36Append_spec st₄ p h178₄ len₂ l₄ acc₄ (by rw [rb₂]; omega)) ?_
  rintro k₅ m₅ ⟨acc₅, -, st₅, h178₅, F₅, hk₅⟩
  rw [rb₂] at acc₅ hk₅
  have j₅ := hJ _ _ j₄ (F₅.mono fun x h ↦ Or.inl h)
  have acc₅' := acc₅.congr fun s hs ↦ accUpd36_two hv p off₁ on₁ off₂ on₂ hs
  refine MemSpec.mono (acc36Export_spec st₅ p h178₅ acc₅' (by omega)) ?_
  rintro k₆ m₆ ⟨list, acc₆, st₆, h178₆, F₆, hk₆⟩
  have gle := acc₆.2.1
  refine ⟨hJ _ _ j₅ (F₆.mono fun x h ↦ Or.inr h), st₆, h178₆,
    by rw [pieceRows74_eq_glRows]; exact list, acc₆, ?_⟩
  omega

end Two

section Ledger

variable {n : ℕ}

public theorem acc36W_type33 (n a : ℕ) (h : acc36W n a) : type33Writes n a := by
  obtain ⟨e8, e9, -, -, -, -, -⟩ := acc36_lay n
  obtain ⟨-, -, -, -, eP, -⟩ := pc_lay n
  have e27 : segBase n 27 = 27 * seg n := rfl
  unfold acc36W acc36W9 acc36W8 acc36Low at h
  unfold type33Writes type31Writes
  left
  omega

public theorem cur36_acc_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (c : Cur36 Ready ctx L raw padS u j m)
    (F : FrameOn (acc36W n) m m') : Cur36 Ready ctx L raw padS u j m' := by
  obtain ⟨e8, e9, -, quad, low, fit, -⟩ := acc36_lay n
  have eP : lay31Pos n = 32 * seg n := rfl
  refine cur36_type33_frame hbfs c (F.mono fun a h ↦ acc36W_type33 n a h)
    (pc_static c.keep.static F fun a h ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at h; omega)
    fun q hq ↦ ?_
  rw [F.read (by omega) (by unfold acc36W acc36W9 acc36W8 acc36Low; omega)]
  exact c.keep.posClean q hq

public theorem rowList_keep_acc {m m' : Mem (wordWidth 96 n)} (F : FrameOn (acc36W n) m m')
    (d : Fin 10) (hd : (d : ℕ) ≤ 7) {rows : List (List (ℕ × ℕ))}
    (h : RowList74 m (slotBase74 n d) rows) (cells : rowListCells rows ≤ seg n) :
    RowList74 m' (slotBase74 n d) rows := by
  obtain ⟨e8, e9, -, -, low, -, -⟩ := acc36_lay n
  have e : slotBase74 n d = (13 + d.val) * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have h1 : (13 + d.val) * seg n = 13 * seg n + d.val * seg n := by ring
  have h2 : d.val * seg n ≤ 7 * seg n := Nat.mul_le_mul_right _ hd
  exact rowList_frame F h fun i l u w ↦ by
    unfold acc36W acc36W9 acc36W8 acc36Low at w; omega

public theorem holds_keep_acc {m m' : Mem (wordWidth 96 n)} (F : FrameOn (acc36W n) m m')
    {a x : ℕ} (h : Holds m a x) (ha : a < 2 ^ wordWidth 96 n) (lo : ¬ (128 ≤ a ∧ a < 150))
    (hi : a < slotBase74 n 8 ∨ slotBase74 n 9 + seg n ≤ a) : Holds m' a x := by
  obtain ⟨e8, e9, -, -, -, -, -⟩ := acc36_lay n
  exact holds_frame F h ha (by unfold acc36W acc36W9 acc36W8 acc36Low; omega)

public theorem acc36Append_le_conv {ctx : Section74Context n} {L : StaticData74 n}
    (hv : L.Valid ctx.point ctx.Δ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) {I : Finset (Fin n)}
    (so ta : Fin n ≃ Fin n) {o : Fin n → List (ℕ × ℕ)} (hI : I ⊆ L.piece p)
    (off : ∀ v ∈ L.piece p, v ∉ I → o v = [])
    (ok : ∀ v ∈ I, RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (o v)) :
    50 * runsBefore (L.pieceRows74 p o) (L.pieceRows74 p o).length + 104 * (L.piece p).card +
      80 ≤ conv33Charge 104 ctx L raw j p f I so ta := by
  rw [runsBefore_pieceRows74 hv]
  have e1 : ∑ v ∈ L.piece p, (o v).length = ∑ v ∈ I, (o v).length :=
    (Finset.sum_subset hI fun v hP hn ↦ by rw [off v hP hn]; rfl).symm
  have e2 : ∑ v ∈ I, (o v).length = ∑ v ∈ I, ch31Runs ctx L j p f ta v :=
    Finset.sum_congr rfl fun v hv' ↦ ch31_length_eq ctx L j p f ta v (ok v hv')
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hle : ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤ legPieceCost33 ctx L raw j p f I so ta := by
    unfold legPieceCost33; omega
  unfold conv33Charge
  set Y := legPieceCost33 ctx L raw j p f I so ta + n + 1
  have : 104 * Y ≤ 104 * (lg31 n + 1) * Y :=
    Nat.mul_le_mul_right Y (Nat.le_mul_of_pos_right 104 (Nat.succ_pos _))
  omega

public theorem acc36Export_le_stitch (G P : ℕ) :
    50 * G + 101 * P + 75 ≤ 100 * G + 406 * P + 150 := by omega

public theorem acc36Init_le_overhead {P : ℕ} (h : P ≤ n) : 30 * P + 78 ≤ 78 * (n + 1) := by
  omega

end Ledger

end BeyondImp036Acc

#print axioms BeyondImp036Acc.AccAt36.of_frame
#print axioms BeyondImp036Acc.pieceRows74_eq_glRows
#print axioms BeyondImp036Acc.acc36_lay
#print axioms BeyondImp036Acc.acc36_cells
#print axioms BeyondImp036Acc.acc36Setup_spec
#print axioms BeyondImp036Acc.acc36Init_spec
#print axioms BeyondImp036Acc.acc36_frame_of
#print axioms BeyondImp036Acc.glTot_accUpd_le
#print axioms BeyondImp036Acc.accPart36_zero
#print axioms BeyondImp036Acc.accPart36_self
#print axioms BeyondImp036Acc.accPart36_succ_self
#print axioms BeyondImp036Acc.accPart36_succ_ne
#print axioms BeyondImp036Acc.accPart36_lt
#print axioms BeyondImp036Acc.accUpd36_of_zero
#print axioms BeyondImp036Acc.accUpd36_of_ne
#print axioms BeyondImp036Acc.acc36Copy_spec
#print axioms BeyondImp036Acc.acc36Append_spec
#print axioms BeyondImp036Acc.acc36Export_spec
#print axioms BeyondImp036Acc.glTot_congr
#print axioms BeyondImp036Acc.glRows_congr
#print axioms BeyondImp036Acc.AccAt36.congr
#print axioms BeyondImp036Acc.glTot_eq_sum
#print axioms BeyondImp036Acc.glTot_posRow36
#print axioms BeyondImp036Acc.runsBefore_pieceRows74
#print axioms BeyondImp036Acc.pieceRows74_getD
#print axioms BeyondImp036Acc.posRow36_member
#print axioms BeyondImp036Acc.accUpd36_congr
#print axioms BeyondImp036Acc.accUpd36_batch
#print axioms BeyondImp036Acc.accUpd36_two
#print axioms BeyondImp036Acc.posRow36_nil
#print axioms BeyondImp036Acc.acc36Empty_spec
#print axioms BeyondImp036Acc.acc36Two_spec
#print axioms BeyondImp036Acc.acc36W_type33
#print axioms BeyondImp036Acc.cur36_acc_frame
#print axioms BeyondImp036Acc.rowList_keep_acc
#print axioms BeyondImp036Acc.holds_keep_acc
#print axioms BeyondImp036Acc.acc36Append_le_conv
#print axioms BeyondImp036Acc.acc36Export_le_stitch
#print axioms BeyondImp036Acc.acc36Init_le_overhead
