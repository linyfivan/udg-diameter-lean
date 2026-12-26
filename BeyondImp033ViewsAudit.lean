module

public import BeyondImp033SelwAudit
public import Imp13ViewsAudit

set_option linter.unusedSectionVars false

namespace BeyondImp033Views

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Expect
  BeyondImp033Ord BeyondImp033Rep BeyondImp033Spec BeyondImp033Selw BeyondImp033Prev

section Par

@[expose] public def parI33 : SymPar33 := ⟨false, 0, 36, true, 0, 0, false⟩

@[expose] public def parS33 (t : ℕ) : SymPar33 := ⟨false, t, t + 1, true, t, t + 1, false⟩

@[expose] public def parC33 (t : ℕ) : SymPar33 := ⟨true, 0, t + 1, true, 0, 0, false⟩

@[expose] public def parH33 (t : ℕ) : SymPar33 := ⟨true, 0, t, true, t, t + 1, true⟩

public theorem symPar33_initial {σ : ℕ} (hσ : σ = 36) :
    symPar33 (.initial : View33 σ) = parI33 := by
  subst hσ; rfl

public theorem symPar33_search {σ : ℕ} (t : Fin σ) : symPar33 (.search t) = parS33 t := rfl
public theorem symPar33_cumulative {σ : ℕ} (t : Fin σ) :
    symPar33 (.cumulative t) = parC33 t := rfl
public theorem symPar33_auxiliary {σ : ℕ} (t : Fin σ) :
    symPar33 (.auxiliary t) = parH33 t := rfl

public theorem bitWord_ofNat (w : ℕ) (b : Bool) :
    BitVec.ofNat w (if b then 1 else 0) = bitWord w b := by
  cases b <;> rfl

end Par

section Setup

@[expose] public def os33Head : Stmt := .seq (bumpCell 147 212 193 3) (storeConstCell 0 148)

@[expose] public def os33Par (p : SymPar33) : Stmt :=
  .seq (storeConstCell (if p.nbrA then 1 else 0) 128) (.seq (storeWordDeref 128 147 0)
  (.seq (storeConstCell p.loA 128) (.seq (storeWordDeref 128 147 1)
  (.seq (storeConstCell p.hiA 128) (.seq (storeWordDeref 128 147 2)
  (.seq (storeConstCell (if p.nbrB then 1 else 0) 128) (.seq (storeWordDeref 128 147 3)
  (.seq (storeConstCell p.loB 128) (.seq (storeWordDeref 128 147 4)
  (.seq (storeConstCell p.hiB 128) (.seq (storeWordDeref 128 147 5)
  (.seq (storeConstCell (if p.gate then 0 else 1) 128) (storeWordDeref 128 147 6)))))))))))))

@[expose] public def os33Dir : Stmt :=
  .seq (order74OpCells .add 128 202 176) (.seq (storeWordDeref 128 147 7)
  (.seq (storeWordDeref 230 147 8)
  (.seq (order74OpCells .add 128 230 193) (.seq (storeWordDeref 128 147 9)
  (.seq (bumpCell 128 212 193 2) (.seq (storeWordDeref 128 147 10)
  (.seq (storeWordDeref 213 147 11)
  (.seq (addConstCell 128 225 1) (.seq (storeWordDeref 128 147 12)
    (storeWordDeref 193 147 13))))))))))

@[expose] public def os33Out (k : ℕ) : Stmt :=
  .seq (storeWordDeref 212 147 14)
  (.seq (order74OpCells .add 128 212 193) (.seq (storeWordDeref 128 147 15)
  (.seq (storeConstCell (2 * k) 129) (.seq (order74OpCells .mul 128 193 129)
  (.seq (order74OpCells .add 129 215 128) (.seq (storeWordDeref 129 147 16)
  (.seq (order74OpCells .add 128 129 193) (.seq (storeWordDeref 128 147 17)
    (storeWordDeref 198 147 18)))))))))

@[expose] public def ordSetup33 (p : SymPar33) (k : ℕ) : Stmt :=
  .seq os33Head (.seq (os33Par p) (.seq os33Dir (os33Out k)))

variable {w : ℕ}

set_option maxHeartbeats 1000000 in
public theorem os33Head_spec {m : Mem w} {O N : ℕ} (hw : 256 ≤ 2 ^ w)
    (c212 : Holds m 212 O) (c193 : Holds m 193 N) :
    MemSpec os33Head m fun k m' ↦ Holds m' 147 (O + 3 * N) ∧ Holds m' 148 0 ∧
      FrameOn (fun a ↦ a = 147 ∨ a = 148) m m' ∧ k ≤ 20 := by
  unfold os33Head
  mstep bumpCell_spec (dst := 147) (mult := 3) c212 c193
  mlast storeConstCell_spec (k := 0) (dst := 148)
  exact ⟨by vr_read, by vr_read, by vr_frame, by omega⟩

set_option maxHeartbeats 2000000 in
public theorem os33Par_spec {m : Mem w} {Pb : ℕ} {p : SymPar33} (hw : 256 ≤ 2 ^ w)
    (lP : 256 ≤ Pb) (fP : Pb + 19 < 2 ^ w)
    (hp : p.loA < 256 ∧ p.hiA < 256 ∧ p.loB < 256 ∧ p.hiB < 256) (c147 : Holds m 147 Pb) :
    MemSpec (os33Par p) m fun k m' ↦
      m' (BitVec.ofNat w (Pb + 0)) = some (.word (bitWord w p.nbrA)) ∧
      Holds m' (Pb + 1) p.loA ∧ Holds m' (Pb + 2) p.hiA ∧
      m' (BitVec.ofNat w (Pb + 3)) = some (.word (bitWord w p.nbrB)) ∧
      Holds m' (Pb + 4) p.loB ∧ Holds m' (Pb + 5) p.hiB ∧
      Holds m' (Pb + 6) (if p.gate then 0 else 1) ∧ Holds m' 147 Pb ∧
      FrameOn (fun a ↦ a = 128 ∨ (Pb ≤ a ∧ a < Pb + 7)) m m' ∧ k ≤ 70 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have b1 : (if p.nbrA then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  have b2 : (if p.nbrB then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  have b3 : (if p.gate then 0 else 1) < 2 ^ w := by split_ifs <;> omega
  unfold os33Par
  mstep storeConstCell_spec (k := if p.nbrA then 1 else 0) (dst := 128) b1
  mstep storeWordDeref_spec (off := 0) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := p.loA) (dst := 128)
  mstep storeWordDeref_spec (off := 1) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := p.hiA) (dst := 128)
  mstep storeWordDeref_spec (off := 2) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := if p.nbrB then 1 else 0) (dst := 128) b2
  mstep storeWordDeref_spec (off := 3) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := p.loB) (dst := 128)
  mstep storeWordDeref_spec (off := 4) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := p.hiB) (dst := 128)
  mstep storeWordDeref_spec (off := 5) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := if p.gate then 0 else 1) (dst := 128) b3
  mlast storeWordDeref_spec (off := 6) (by cell_read) (by cell_read)
  refine ⟨?_, by vr_read, by vr_read, ?_, by vr_read, by vr_read, by vr_read, by vr_read c147,
    by vr_frame, by omega⟩
  · rw [← bitWord_ofNat]; vr_read
  · rw [← bitWord_ofNat]; vr_read

set_option maxHeartbeats 2000000 in
public theorem os33Dir_spec {m : Mem w} {Pb r0 j R N O D I : ℕ} (hw : 256 ≤ 2 ^ w)
    (lP : 256 ≤ Pb) (fP : Pb + 19 < 2 ^ w) (c147 : Holds m 147 Pb) (c202 : Holds m 202 r0)
    (c176 : Holds m 176 j) (c230 : Holds m 230 R) (c193 : Holds m 193 N)
    (c212 : Holds m 212 O) (c213 : Holds m 213 D) (c225 : Holds m 225 I) :
    MemSpec os33Dir m fun k m' ↦
      Holds m' (Pb + 7) (r0 + j) ∧ Holds m' (Pb + 8) R ∧ Holds m' (Pb + 9) (R + N) ∧
      Holds m' (Pb + 10) (O + 2 * N) ∧ Holds m' (Pb + 11) D ∧ Holds m' (Pb + 12) (I + 1) ∧
      Holds m' (Pb + 13) N ∧
      FrameOn (fun a ↦ a = 128 ∨ (Pb + 7 ≤ a ∧ a < Pb + 14)) m m' ∧ k ≤ 90 := by
  unfold os33Dir
  mstep order74AddCells_spec (dst := 128) c202 c176
  mstep storeWordDeref_spec (off := 7) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 8) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := 128) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 9) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 128) (mult := 2) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 10) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 11) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 128) (k := 1) (by cell_read)
  mstep storeWordDeref_spec (off := 12) (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (off := 13) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read,
    by vr_frame, by omega⟩

set_option maxHeartbeats 2000000 in
public theorem os33Out_spec {m : Mem w} {Pb O N Q K k : ℕ} (hw : 256 ≤ 2 ^ w)
    (lP : 256 ≤ Pb) (fP : Pb + 19 < 2 ^ w) (hk : 2 * k < 2 ^ w) (c147 : Holds m 147 Pb)
    (c212 : Holds m 212 O) (c193 : Holds m 193 N) (c215 : Holds m 215 Q) (c198 : Holds m 198 K) :
    MemSpec (os33Out k) m fun c m' ↦
      Holds m' (Pb + 14) O ∧ Holds m' (Pb + 15) (O + N) ∧ Holds m' (Pb + 16) (Q + N * (2 * k)) ∧
      Holds m' (Pb + 17) (Q + N * (2 * k) + N) ∧ Holds m' (Pb + 18) K ∧
      FrameOn (fun a ↦ a = 128 ∨ a = 129 ∨ (Pb + 14 ≤ a ∧ a < Pb + 19)) m m' ∧ c ≤ 80 := by
  unfold os33Out
  mstep storeWordDeref_spec (off := 14) c212 c147
  mstep order74AddCells_spec (dst := 128) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 15) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 2 * k) (dst := 129) hk
  mstep order74MulCells_spec (dst := 128) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := 129) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 16) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := 128) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 17) (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (off := 18) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, by omega⟩

@[expose] public def ordSetup33W (n a : ℕ) : Prop :=
  a = 128 ∨ a = 129 ∨ a = 147 ∨ a = 148 ∨ (lay33OrdCtl n ≤ a ∧ a < lay33OrdCtl n + 19)

public theorem ordSetup33W_build (n k a : ℕ) (h : ordSetup33W n a) : build33Writes n k a := by
  have F := lay33_facts n
  unfold ordSetup33W at h
  unfold build33Writes
  omega

set_option maxHeartbeats 4000000 in

public theorem ordSetup33_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dir : Dir31Extra m n) {j : ℕ}
    (jc : Holds m 176 j) (v : View33 ctx.σ) {p : SymPar33} (hp : symPar33 v = p) {k : ℕ}
    (hk : k ≤ 180) :
    MemSpec (ordSetup33 p k) m fun c m' ↦
      SymCells33 ctx j v 0 m' ∧ OrdCells33 n (ctx.Δ ^ 2) (lay31OrdSlot n k) m' ∧
      FrameOn (ordSetup33W n) m m' ∧ c ≤ 300 := by
  subst hp
  have hσ := st.sigma_eq
  obtain ⟨pA, pB, pC, pD⟩ := symPar33_le hσ v
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have dd := st.dirs.dir
  have c193 : Holds m 193 n := dd.1
  have c230 : Holds m 230 (regionBase n .rows) := dd.2.2.2.2 .rows
  have c225 : Holds m 225 (regionBase n .input) := dd.2.2.2.2 .input
  have c202 : Holds m 202 (ctx.E - 4 * ctx.Δ) := st.dirs.r0
  have c198 : Holds m 198 (ctx.Δ ^ 2) := st.dirs.rho
  have c212 : Holds m 212 (lay31OrdRec n) := dir.2.1
  have c213 : Holds m 213 (lay31Draws n) := dir.2.2.1
  have c215 : Holds m 215 (lay31Ord n) := dir.2.2.2.2.1
  have ePb : lay33OrdCtl n = lay31OrdRec n + 3 * n := rfl
  have eOR : lay31OrdRec n = 28 * seg n := rfl
  unfold ordSetup33
  refine MemSpec.bind (os33Head_spec hW c212 c193) ?_
  rintro k₁ m₁ ⟨h147, h148, f₁, hk₁⟩
  have h147' : Holds m₁ 147 (lay33OrdCtl n) := h147
  have K1 : ∀ a x, Holds m a x → 176 ≤ a → a < 256 → Holds m₁ a x := fun a x h l u ↦
    go31_holds_frame h f₁ (by omega) (by omega)
  refine MemSpec.bind (os33Par_spec (Pb := lay33OrdCtl n) (p := symPar33 v) hW (by omega)
    (by omega) ⟨by omega, by omega, by omega, by omega⟩ h147') ?_
  rintro k₂ m₂ ⟨q0, q1, q2, q3, q4, q5, q6, g147, f₂, hk₂⟩
  have K2 : ∀ a x, Holds m a x → 176 ≤ a → a < 256 → Holds m₂ a x := fun a x h l u ↦
    go31_holds_frame (K1 a x h l u) f₂ (by omega) (by omega)
  refine MemSpec.bind (os33Dir_spec hW (by omega) (by omega) g147 (K2 _ _ c202 (by omega)
    (by omega)) (K2 _ _ jc (by omega) (by omega)) (K2 _ _ c230 (by omega) (by omega))
    (K2 _ _ c193 (by omega) (by omega)) (K2 _ _ c212 (by omega) (by omega))
    (K2 _ _ c213 (by omega) (by omega)) (K2 _ _ c225 (by omega) (by omega))) ?_
  rintro k₃ m₃ ⟨d7, d8, d9, d10, d11, d12, d13, f₃, hk₃⟩
  have K3 : ∀ a x, Holds m a x → 176 ≤ a → a < 256 → Holds m₃ a x := fun a x h l u ↦
    go31_holds_frame (K2 a x h l u) f₃ (by omega) (by omega)
  have g147₃ : Holds m₃ 147 (lay33OrdCtl n) := go31_holds_frame g147 f₃ (by omega) (by omega)
  refine MemSpec.mono (os33Out_spec (k := k) hW (by omega) (by omega) (by omega) g147₃
    (K3 _ _ c212 (by omega) (by omega)) (K3 _ _ c193 (by omega) (by omega))
    (K3 _ _ c215 (by omega) (by omega)) (K3 _ _ c198 (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨o14, o15, o16, o17, o18, f₄, hk₄⟩

  have T3 : ∀ a x, Holds m₃ a x → (a < 128 ∨ (129 < a ∧ a < lay33OrdCtl n + 14)) →
      Holds m₄ a x := fun a x h ha ↦ go31_holds_frame h f₄ (by omega) (by omega)
  have T2 : ∀ a x, Holds m₂ a x → (a < 128 ∨ (129 < a ∧ a < lay33OrdCtl n + 7)) →
      Holds m₄ a x := fun a x h ha ↦
    T3 a x (go31_holds_frame h f₃ (by omega) (by omega)) (by omega)
  have e2 : ∀ a, (a < 128 ∨ (129 < a ∧ a < lay33OrdCtl n + 7)) →
      m₄ (BitVec.ofNat _ a) = m₂ (BitVec.ofNat _ a) := fun a ha ↦
    (f₄.read (by omega) (by omega)).trans (f₃.read (by omega) (by omega))
  have edep : depth33 ctx j = ctx.E - 4 * ctx.Δ + j := radius_sub_one_toNat ctx j
  have e16 : lay31Ord n + n * (2 * k) = lay31OrdSlot n k := by unfold lay31OrdSlot; ring
  refine ⟨⟨?_, ?_, ?_, T2 _ _ q1 (by omega), T2 _ _ q2 (by omega), ?_, T2 _ _ q4 (by omega),
      T2 _ _ q5 (by omega), T2 _ _ q6 (by omega), ?_, T3 _ _ d8 (by omega), T3 _ _ d9 (by omega),
      T3 _ _ d10 (by omega), T3 _ _ d11 (by omega), T3 _ _ d12 (by omega),
      T3 _ _ d13 (by omega)⟩, ⟨o14, o15, ?_, ?_, o18⟩, ?_, by omega⟩
  · exact T2 _ _ g147 (by omega)
  · exact T2 _ _ (go31_holds_frame h148 f₂ (by omega) (by omega)) (by omega)
  · rw [e2 _ (by omega)]; exact q0
  · rw [e2 _ (by omega)]; exact q3
  · rw [edep]; exact T3 _ _ d7 (by omega)
  · rw [← e16]; exact o16
  · rw [← e16]; exact o17
  · refine (((f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_)).trans
      (f₃.mono fun a h ↦ ?_)).trans (f₄.mono fun a h ↦ ?_) <;> unfold ordSetup33W <;> omega

end Setup

section OrdCall

variable {n : ℕ}

public theorem vw33_state_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : RoundState33 Ready ctx L raw u j ans m) (st' : Static74 m' ctx L)
    (ready' : Ready n ctx m') (F : FrameOn W m m')
    (hW : ∀ a, W a → a < 176 ∨ (256 ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
      (segBase n 28 ≤ a ∧ a < segBase n 32 ∧
        ((j : ℕ) = 0 ∨ lay31OrdSlot n 0 + 2 * n ≤ a ∨ a < lay31OrdSlot n 0))) :
    RoundState33 Ready ctx L raw u j ans m' := by
  have hbig := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have e1 : dir74Ans = 208 := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have o0 : lay31OrdSlot n 0 = segBase n 29 := by unfold lay31OrdSlot lay31Ord; ring
  have q := quadratic_le_seg n
  have n2 : 2 * n ≤ seg n := by nlinarith
  refine ⟨st', ready', ⟨h.bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same h.dir (F.same fun a l u hw ↦ by have := hW a hw; omega) le_rfl le_rfl
      (by omega),
    h.draws.of_frame F (fun a l u hw ↦ by have := hW a hw; omega),
    dr_clean_frame h.posClean F (fun a l u hw ↦ by have := hW a hw; omega),
    rd_hold F h.answer (by omega) (fun hw ↦ by have := hW _ hw; omega), fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hb := h.bits.1
    have := x.isLt
    exact (F.read (i := regionBase n .table + (x : ℕ)) (by omega)
      (fun hw ↦ by have := hW _ hw; omega)).trans (h.bits.2 x)
  · exact orderWords31_of_frame (k := 0) (by norm_num) (h.prev hj) F
      (fun a l u hw ↦ by have := hW a hw; omega)
  · have cN := h.static.valid.count_le
    rcases rd_banks n (j : ℕ) with ⟨b1, -, -⟩ | ⟨b1, -, -⟩
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u hw ↦ by have := hW a hw; omega)
        (by omega) cN
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u hw ↦ by have := hW a hw; omega)
        (by omega) cN

public theorem build33_state_shape {j k a : ℕ} (hk : k ≤ 180) (hprev : j = 0 ∨ 1 ≤ k)
    (h : build33Writes n k a) :
    a < 176 ∨ (256 ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
      (segBase n 28 ≤ a ∧ a < segBase n 32 ∧
        (j = 0 ∨ lay31OrdSlot n 0 + 2 * n ≤ a ∨ a < lay31OrdSlot n 0)) := by
  have F := lay33_facts n
  obtain ⟨e, b⟩ := slot33_bounds n hk
  have o0 : lay31OrdSlot n 0 = 29 * seg n := by unfold lay31OrdSlot lay31Ord segBase; ring
  have c2n : 1 ≤ k → 2 * n ≤ k * (2 * n) := fun h1 ↦ Nat.le_mul_of_pos_left _ h1
  unfold build33Writes at h
  rcases hprev with hp | hp
  · omega
  · have := c2n hp
    omega

@[expose] public def ord33Call (bfs : Stmt) (p : SymPar33) (k : ℕ) : Stmt :=
  .seq (ordSetup33 p k) (ord33Program bfs)

set_option maxHeartbeats 4000000 in

public theorem ord33Call_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (rs : RoundState33 Ready ctx L raw u j ans m) (jc : Holds m 176 j)
    (v : View33 ctx.σ) {p : SymPar33} (hp : symPar33 v = p) {k : ℕ} (hk : k ≤ 180)
    (hprev : (j : ℕ) = 0 ∨ 1 ≤ k) :
    MemSpec (ord33Call bfs p k) m fun c m' ↦
      RoundState33 Ready ctx L raw u j ans m' ∧ Holds m' 176 j ∧
      OrderWords31 m' (lay31OrdSlot n k) (order33 ctx j v u) ∧
      FrameOn (build33Writes n k) m m' ∧ c ≤ ordCost33 T n (ctx.Δ ^ 2) + 300 := by
  have F := lay33_facts n
  have hLa : regionBase n .labels = 5 * seg n := rfl
  obtain ⟨eS, bS⟩ := slot33_bounds n hk
  obtain ⟨hk', -⟩ := vw31_hk rs.static rs.bits hn j
  unfold ord33Call
  refine MemSpec.bind (ordSetup33_spec rs.static rs.dir jc v hp hk) ?_
  rintro k₁ m₁ ⟨sc, oc, f₁, c₁⟩
  have W₁ : ∀ a, ordSetup33W n a → a < 192 ∨ regionBase n .labels ≤ a := fun a h ↦ by
    unfold ordSetup33W at h; omega
  have st₁ := go31_static_of_frame rs.static (f₁.mono W₁)
  have ready₁ := go31_ready_of_frame hbfs rs.ready (f₁.mono W₁)
  have dw₁ : DrawsAt33 ctx u m₁ := rs.draws.of_frame f₁ fun a h1 h2 h ↦ by
    unfold ordSetup33W at h; omega
  have hd : depth33 ctx j < 2 ^ wordWidth 96 n := by
    rw [show depth33 ctx j = ctx.E - 4 * ctx.Δ + j from radius_sub_one_toNat ctx j]; exact hk'
  refine MemSpec.mono (buildOrder33Spec_holds hbfs u j v hk st₁ ready₁ dw₁ hd ⟨0, sc⟩ oc) ?_
  rintro k₂ m₂ ⟨ow, st₂, ready₂, dw₂, f₂, c₂⟩
  have fr : FrameOn (build33Writes n k) m m₂ :=
    (f₁.mono fun a h ↦ ordSetup33W_build n k a h).trans f₂
  refine ⟨vw33_state_frame rs st₂ ready₂ fr fun a h ↦ build33_state_shape hk hprev h,
    rd_hold fr jc (by omega) (by unfold build33Writes; omega), ow, fr, by omega⟩

end OrdCall

section OrdLoop

variable {n : ℕ}

@[expose] public def vw33Init (bfs : Stmt) : Stmt :=
  iteCell 176 (ord33Call bfs parI33 0) skipStmt

@[expose] public def vw33Type (bfs : Stmt) (t : ℕ) : Stmt :=
  .seq (ord33Call bfs (parS33 t) (108 + (t + 1)))
    (if t = 0 then ord33Call bfs (parC33 t) (36 + (t + 1))
     else .seq (ord33Call bfs (parC33 t) (36 + (t + 1))) (ord33Call bfs (parH33 t) (144 + (t + 1))))

@[expose] public def vw33Orders (bfs : Stmt) : ℕ → Stmt
  | 0 => skipStmt
  | t + 1 => .seq (vw33Orders bfs t) (vw33Type bfs t)

@[expose] public def vw33Count (t : ℕ) : ℕ := 2 * t + (t - 1)

@[expose] public def vw33LoopW (n a : ℕ) : Prop :=
  a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n) ∨
    (lay33BitA n ≤ a ∧ a < lay33BitA n + 2 * n) ∨ (lay33X n ≤ a ∧ a < lay33Route n) ∨
    (lay31OrdSlot n 37 ≤ a ∧ a < lay31OrdSlot n 181)

public theorem build33_loopW {k a : ℕ} (h37 : 37 ≤ k) (hk : k ≤ 180) (h : build33Writes n k a) :
    vw33LoopW n a := by
  have m1 : lay31OrdSlot n 37 ≤ lay31OrdSlot n k := by
    unfold lay31OrdSlot; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h37) _
  have m2 : lay31OrdSlot n k + 2 * n ≤ lay31OrdSlot n 181 := lay31_ordSlot_le (by omega)
  unfold build33Writes at h
  unfold vw33LoopW
  omega

public theorem ow33_keep_build {m m' : Mem (wordWidth 96 n)} {s k : ℕ} {ord : Fin n ≃ Fin n}
    (hs : GlobalSlot33 s) (hk : k ≤ 180) (hne : k ≠ s)
    (h : OrderWords31 m (lay31OrdSlot n s) ord) (F : FrameOn (build33Writes n k) m m') :
    OrderWords31 m' (lay31OrdSlot n s) ord :=
  orderWords31_of_frame (globalSlot33_facts hs).1 h F fun _ h1 h2 ↦
    (orders33_keep n hs h1 h2).2.2.2.2.2.2.2.1 k hk hne

public theorem ow33_keep_r29 {m m' : Mem (wordWidth 96 n)} {s : ℕ} {ord : Fin n ≃ Fin n}
    {W : ℕ → Prop} (hs : s ≤ 180) (h : OrderWords31 m (lay31OrdSlot n s) ord)
    (F : FrameOn W m m') (hW : ∀ a, segBase n 29 ≤ a → a < segBase n 30 → ¬ W a) :
    OrderWords31 m' (lay31OrdSlot n s) ord := by
  have F' := lay33_facts n
  obtain ⟨e, b⟩ := slot33_bounds n hs
  exact orderWords31_of_frame hs h F fun a h1 h2 ↦ hW a (by omega) (by omega)

@[expose] public def VwOrds33 (ctx : Section74Context n) (u : Draws33 ctx) (j t : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  ∀ t' (hσ' : t' < ctx.σ), t' < t →
    OrderWords31 m (lay31OrdSlot n (108 + (t' + 1))) (order33 ctx j (.search ⟨t', hσ'⟩) u) ∧
    OrderWords31 m (lay31OrdSlot n (36 + (t' + 1))) (order33 ctx j (.cumulative ⟨t', hσ'⟩) u) ∧
    (0 < t' →
      OrderWords31 m (lay31OrdSlot n (144 + (t' + 1))) (order33 ctx j (.auxiliary ⟨t', hσ'⟩) u))

public theorem VwOrds33.keep {ctx : Section74Context n} {u : Draws33 ctx} {j t k : ℕ}
    {m m' : Mem (wordWidth 96 n)} (ht : t ≤ 36) (h : VwOrds33 ctx u j t m) (hk : k ≤ 180)
    (hne : ∀ t', t' < t → k ≠ 108 + (t' + 1) ∧ k ≠ 36 + (t' + 1) ∧ k ≠ 144 + (t' + 1))
    (F : FrameOn (build33Writes n k) m m') : VwOrds33 ctx u j t m' := by
  intro t' hσ' ht'
  obtain ⟨a1, a2, a3⟩ := h t' hσ' ht'
  obtain ⟨n1, n2, n3⟩ := hne t' ht'
  exact ⟨ow33_keep_build (by unfold GlobalSlot33; omega) hk n1 a1 F,
    ow33_keep_build (by unfold GlobalSlot33; omega) hk n2 a2 F,
    fun h0 ↦ ow33_keep_build (by unfold GlobalSlot33; omega) hk n3 (a3 h0) F⟩

set_option maxHeartbeats 8000000 in

public theorem vw33Orders_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} (hn : 0 < n) (hσ : ctx.σ = 36) :
    ∀ (t : ℕ), t ≤ 36 → ∀ (m : Mem (wordWidth 96 n)),
      RoundState33 Ready ctx L raw u j ans m → Holds m 176 j →
      MemSpec (vw33Orders bfs t) m fun k m' ↦
        RoundState33 Ready ctx L raw u j ans m' ∧ Holds m' 176 j ∧ VwOrds33 ctx u j t m' ∧
        FrameOn (vw33LoopW n) m m' ∧
        k ≤ vw33Count t * (ordCost33 T n (ctx.Δ ^ 2) + 300) + 1 := by
  intro t
  induction t with
  | zero =>
    intro _ m rs jc
    unfold vw33Orders
    mlast skipStmt_spec m
    exact ⟨rs, jc, fun t' _ h ↦ absurd h (by omega), FrameOn.refl _ _, by simp [vw33Count]⟩
  | succ t ih =>
    intro ht m rs jc
    have htσ : t < ctx.σ := by omega
    unfold vw33Orders
    refine MemSpec.bind (ih (by omega) m rs jc) ?_
    rintro k₀ m₀ ⟨rs₀, jc₀, ws₀, f₀, cost₀⟩
    unfold vw33Type
    refine MemSpec.bind (ord33Call_spec hbfs hn rs₀ jc₀ (.search ⟨t, htσ⟩) rfl
      (k := 108 + (t + 1)) (by omega) (Or.inr (by omega))) ?_
    rintro k₁ m₁ ⟨rs₁, jc₁, wS, f₁, cost₁⟩
    have ws₁ := ws₀.keep (by omega) (by omega) (fun t' h ↦ ⟨by omega, by omega, by omega⟩) f₁
    have fl₁ := f₀.trans (f₁.mono fun a h ↦ build33_loopW (by omega) (by omega) h)
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_eq_left rfl]
      refine MemSpec.mono (ord33Call_spec hbfs hn rs₁ jc₁ (.cumulative ⟨0, htσ⟩) rfl
        (k := 36 + (0 + 1)) (by omega) (Or.inr (by omega))) ?_
      rintro k₂ m₂ ⟨rs₂, jc₂, wC, f₂, cost₂⟩
      have ws₂ := ws₁.keep (by omega) (by omega) (fun t' h ↦ ⟨by omega, by omega, by omega⟩) f₂
      refine ⟨rs₂, jc₂, fun t' hσ' ht' ↦ ?_,
        fl₁.trans (f₂.mono fun a h ↦ build33_loopW (by omega) (by omega) h), ?_⟩
      · have e : t' = 0 := by omega
        subst e
        exact ⟨ow33_keep_build (by unfold GlobalSlot33; omega) (by omega) (by omega) wS f₂, wC,
          fun h ↦ absurd h (by omega)⟩
      · simp only [vw33Count] at cost₀ ⊢
        omega
    · rw [ite_eq_right ht0]
      refine MemSpec.bind (ord33Call_spec hbfs hn rs₁ jc₁ (.cumulative ⟨t, htσ⟩) rfl
        (k := 36 + (t + 1)) (by omega) (Or.inr (by omega))) ?_
      rintro k₂ m₂ ⟨rs₂, jc₂, wC, f₂, cost₂⟩
      have ws₂ := ws₁.keep (by omega) (by omega) (fun t' h ↦ ⟨by omega, by omega, by omega⟩) f₂
      refine MemSpec.mono (ord33Call_spec hbfs hn rs₂ jc₂ (.auxiliary ⟨t, htσ⟩) rfl
        (k := 144 + (t + 1)) (by omega) (Or.inr (by omega))) ?_
      rintro k₃ m₃ ⟨rs₃, jc₃, wH, f₃, cost₃⟩
      have ws₃ := ws₂.keep (by omega) (by omega) (fun t' h ↦ ⟨by omega, by omega, by omega⟩) f₃
      refine ⟨rs₃, jc₃, fun t' hσ' ht' ↦ ?_,
        (fl₁.trans (f₂.mono fun a h ↦ build33_loopW (by omega) (by omega) h)).trans
          (f₃.mono fun a h ↦ build33_loopW (by omega) (by omega) h), ?_⟩
      · by_cases hlt : t' < t
        · exact ws₃ t' hσ' hlt
        · have e : t' = t := by omega
          subst e
          exact ⟨ow33_keep_build (by unfold GlobalSlot33; omega) (by omega) (by omega)
              (ow33_keep_build (by unfold GlobalSlot33; omega) (by omega) (by omega) wS f₂) f₃,
            ow33_keep_build (by unfold GlobalSlot33; omega) (by omega) (by omega) wC f₃,
            fun _ ↦ wH⟩
      · have e : vw33Count (t + 1) = vw33Count t + 3 := by unfold vw33Count; omega
        rw [e, Nat.add_mul]
        omega

set_option maxHeartbeats 4000000 in

public theorem vw33Init_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (rs : RoundState33 Ready ctx L raw u j ans m) (jc : Holds m 176 j) :
    MemSpec (vw33Init bfs) m fun k m' ↦
      RoundState33 Ready ctx L raw u j ans m' ∧ Holds m' 176 j ∧
      ((j : ℕ) = 0 → OrderWords31 m' (lay31OrdSlot n 0) (prevOrder33 ctx u j)) ∧
      FrameOn (build33Writes n 0) m m' ∧
      k ≤ (if (j : ℕ) = 0 then ordCost33 T n (ctx.Δ ^ 2) + 300 else 0) + 4 := by
  have big := word_big n
  obtain ⟨-, hjw⟩ := vw31_hk rs.static rs.bits hn j
  have hσ := rs.static.sigma_eq
  unfold vw33Init
  by_cases hj0 : (j : ℕ) = 0
  · have jc0 : m (BitVec.ofNat _ 176) = some (.word 0) := by rw [jc, hj0]; rfl
    refine MemSpec.iteCell_zero jc0 ?_
    refine MemSpec.mono (ord33Call_spec hbfs hn rs jc .initial (symPar33_initial hσ) (k := 0)
      (by norm_num) (Or.inl hj0)) ?_
    rintro k m' ⟨rs', jc', w, f, cost⟩
    refine ⟨rs', jc', fun _ ↦ w, f, ?_⟩
    rw [ite_eq_left hj0]
    omega
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ j) jc
      (ofNat_word_ne_zero (by omega) hjw) ?_
    mlast skipStmt_spec m
    exact ⟨rs, jc, fun h ↦ absurd h hj0, FrameOn.refl _ _, by omega⟩

end OrdLoop

section Rep

variable {n : ℕ}

@[expose] public def vw33RepCells : Stmt :=
  .seq (copyWordCell 214 140) (.seq (order74OpCells .add 141 214 195)
  (.seq (order74OpCells .add 146 193 193) (.seq (addConstCell 142 146 1)
    (order74OpCells .mul 144 193 193))))

@[expose] public def vw33Extra37 : Stmt :=
  .seq (bumpCell 150 141 142 37) (.seq (storeWordDeref 150 168 (6 * 72 + 4))
  (.seq (bumpCell 150 140 144 37) (storeWordDeref 150 168 (6 * 72 + 5))))

@[expose] public def vw33Entry37 : Stmt :=
  .seq vwBases (.seq (vwEntry 168 6 72 72) (.seq vw33RepCells vw33Extra37))

@[expose] public def vw33EntryW (FT a : ℕ) : Prop :=
  (128 ≤ a ∧ a < 147) ∨ a = 150 ∨ (FT + 6 * 72 ≤ a ∧ a < FT + 6 * 72 + 6)

set_option maxHeartbeats 1000000 in
public theorem vw33RepCells_spec {m : Mem (wordWidth 96 n)} (dir : Dir31Extra m n)
    (c193 : Holds m 193 n) (c195 : Holds m 195 (seg n)) :
    MemSpec vw33RepCells m fun k m' ↦
      Holds m' 140 (lay31RepTab n) ∧ Holds m' 141 (lay31RepIdArr n) ∧ Holds m' 142 (2 * n + 1) ∧
      Holds m' 144 (n * n) ∧ FrameOn (fun a ↦ 140 ≤ a ∧ a < 147) m m' ∧ k ≤ 40 := by
  have big := word_big n
  have d214 := dir.2.2.2.1
  have eId : lay31RepIdArr n = lay31RepTab n + seg n := by
    show segBase n 31 = segBase n 30 + seg n
    simp only [segBase]; ring
  unfold vw33RepCells
  mstep copyWordCell_spec (dst := 140) (v := BitVec.ofNat _ (lay31RepTab n)) d214
  mstep order74AddCells_spec (dst := 141) (a := lay31RepTab n) (b := seg n) (by cell_read)
    (by cell_read)
  mstep order74AddCells_spec (dst := 146) (a := n) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 142) (k := 1) (a := n + n) (by cell_read)
  mlast order74MulCells_spec (dst := 144) (a := n) (b := n) (by cell_read) (by cell_read)
  refine ⟨by vr_read, ?_, by vr_val, by vr_read, by vr_frame, by omega⟩
  rw [eId]; vr_read

set_option maxHeartbeats 1000000 in
public theorem vw33Extra37_spec {m : Mem (wordWidth 96 n)} {FT : ℕ} (lowFT : 256 ≤ FT)
    (top : FT + 6 * 72 + 6 < 2 ^ wordWidth 96 n)
    (c140 : Holds m 140 (lay31RepTab n)) (c141 : Holds m 141 (lay31RepIdArr n))
    (c142 : Holds m 142 (2 * n + 1)) (c144 : Holds m 144 (n * n)) (c168 : Holds m 168 FT) :
    MemSpec vw33Extra37 m fun k m' ↦
      Holds m' (FT + 6 * 72 + 4) (lay33RepId37 n) ∧ Holds m' (FT + 6 * 72 + 5) (lay33RepTab37 n) ∧
      FrameOn (fun i ↦ i = 150 ∨ (FT + 6 * 72 + 4 ≤ i ∧ i < FT + 6 * 72 + 6)) m m' ∧ k ≤ 120 := by
  have big := word_big n
  unfold vw33Extra37
  mstep bumpCell_spec (dst := 150) (mult := 37) c141 c142
  mstep storeWordDeref_spec (off := 6 * 72 + 4) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 150) (mult := 37) (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (off := 6 * 72 + 5) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds, Nat.add_assoc, lay33RepId37, repIdBase31], by cell_read [Holds,
    Nat.add_assoc, lay33RepTab37, repTabBase31, lay31RepTable], by vr_frame, by omega⟩

set_option maxHeartbeats 4000000 in

public theorem vw33Entry37_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dir : Dir31Extra m n)
    {j : Fin ctx.rounds} (hjw : (j : ℕ) < 2 ^ wordWidth 96 n) (jc : Holds m 176 j) {FT : ℕ}
    (lowFT : 256 ≤ FT) (top : FT + 6 * 72 + 6 < 2 ^ wordWidth 96 n) (c168 : Holds m 168 FT) :
    MemSpec vw33Entry37 m fun k m' ↦
      Rp33Entry ctx j (FT + 6 * (2 * ctx.σ)) m' ∧ Holds m' 168 FT ∧
      FrameOn (vw33EntryW FT) m m' ∧ k ≤ 400 := by
  have hσ := st.sigma_eq
  have big := word_big n
  have dd := st.dirs.dir
  have c193 : Holds m 193 n := dd.1
  have c195 : Holds m 195 (seg n) := dd.2.2.1
  have c226 : Holds m 226 (regionBase n .table) := dd.2.2.2.2 .table
  unfold vw33Entry37
  refine MemSpec.bind (vwBases_spec hjw c193 c226 jc) ?_
  rintro k₁ m₁ ⟨b129, b131, f₁, cost₁⟩
  have R1 : ∀ a x, Holds m a x → a < 256 → (a < 128 ∨ 132 ≤ a) → Holds m₁ a x :=
    fun a x h ha h' ↦ rd_hold f₁ h (by omega) (by omega)
  refine MemSpec.bind (vwEntry_spec (P := 168) (stride := 6) (e := 72) (s := 72) (j := j)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lowFT (by omega)
    b129 b131 (R1 _ _ c193 (by omega) (by omega)) (R1 _ _ c168 (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨E0, f₂, cost₂⟩
  have R2 : ∀ a x, Holds m a x → a < 256 → (a < 128 ∨ 132 ≤ a) → a ≠ 150 → Holds m₂ a x :=
    fun a x h ha h' h2 ↦ rd_hold f₂ (R1 a x h ha h') (by omega) (by omega)
  have f₁₂ : FrameOn (fun a ↦ (128 ≤ a ∧ a < 132) ∨ a = 150 ∨
      (FT + 6 * 72 ≤ a ∧ a < FT + 6 * 72 + 6)) m m₂ :=
    (f₁.mono fun a h ↦ Or.inl h).trans (f₂.mono fun a h ↦ by omega)
  have dir₂ : Dir31Extra m₂ n := Dir31Extra.of_same dir
    (f₁₂.same (lo := 211) (hi := 221) fun a l u h ↦ by omega) le_rfl le_rfl (by omega)
  refine MemSpec.bind (vw33RepCells_spec dir₂ (R2 _ _ c193 (by omega) (by omega) (by omega))
    (R2 _ _ c195 (by omega) (by omega) (by omega))) ?_
  rintro k₃ m₃ ⟨r140, r141, r142, r144, f₃, cost₃⟩
  have c168₃ : Holds m₃ 168 FT :=
    rd_hold f₃ (R2 _ _ c168 (by omega) (by omega) (by omega)) (by omega) (by omega)
  refine MemSpec.mono (vw33Extra37_spec lowFT top r140 r141 r142 r144 c168₃) ?_
  rintro k₄ m₄ ⟨x4, x5, f₄, cost₄⟩
  have E0' : VwEntry n j FT 6 72 72 m₄ :=
    (E0.frame f₃ (fun a l u h ↦ by omega) (by omega)).frame f₄
      (fun a l u h ↦ by rcases h with h | h <;> omega) (by omega)
  obtain ⟨w0, w1, w2, w3⟩ := E0'
  have e72 : 6 * (2 * ctx.σ) = 6 * 72 := by rw [hσ]
  have eS : ((rp33Slot ctx.σ : Fin (2 * ctx.σ + 1)) : ℕ) = 72 := by
    simp only [rp33Slot, Fin.val_last]; omega
  have eF : vwFam 36 72 = .cumulative 36 := by simp [vwFam]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rd_hold f₄ c168₃ (by omega) (by omega), ?_, by omega⟩
  · rw [e72, eS, hσ]; exact w0
  · rw [e72, hσ, ← eF]; exact w1
  · rw [e72, hσ, ← eF]; exact w2
  · rw [e72, hσ, ← eF]; exact w3
  · rw [e72]; exact x4
  · rw [e72]; exact x5
  · refine (((f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_)).trans
      (f₃.mono fun a h ↦ ?_)).trans (f₄.mono fun a h ↦ ?_) <;> unfold vw33EntryW <;> omega

public theorem rp31FamTable_frame {ctx : Section74Context n} {j : Fin ctx.rounds}
    {slots : List (Fin (2 * ctx.σ + 1))} {FT : ℕ} {W : ℕ → Prop} {m m' : Mem (wordWidth 96 n)}
    (h : Rp31FamTable ctx j slots FT m) (fr : FrameOn W m m')
    (top : FT + 6 * slots.length ≤ 2 ^ wordWidth 96 n)
    (off : ∀ a, FT ≤ a → a < FT + 6 * slots.length → ¬ W a) : Rp31FamTable ctx j slots FT m' := by
  intro i hi
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h i hi
  have hb : FT + 6 * i + 6 ≤ FT + 6 * slots.length := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact a0
  · rw [fr.read (by omega) (off _ (by omega) (by omega))]; exact a1
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact a2
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact a3
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact a4
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact a5

@[expose] public def vw33RepPhase (bfs : Stmt) : Stmt :=
  .seq vwRepSetup (.seq vw33Entry37 (rp33Reps bfs))

@[expose] public def vw33RepW (n a : ℕ) : Prop :=
  a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
    (segBase n 30 ≤ a ∧ a < segBase n 32)

public theorem vw33FT_facts (n : ℕ) :
    256 ≤ repIdBase31 n 73 ∧ segBase n 31 ≤ repIdBase31 n 73 ∧
    repIdBase31 n 73 + 6 * 73 ≤ segBase n 32 ∧ segBase n 32 < 2 ^ wordWidth 96 n ∧
    regionBase n .views + seg n ≤ repIdBase31 n 73 := by
  have q := quadratic_le_seg n
  have low := low_le_seg n
  have fit := segments_fit n
  obtain ⟨ftLo, -⟩ := rp31_famTable_tail n
  obtain ⟨top1, -⟩ := repIdTop31 n
  have e73 : repIdBase31 n 73 = 31 * seg n + 73 * (2 * n + 1) := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have : 146 * n + 512 ≤ seg n := by nlinarith
  exact ⟨by omega, top1, by omega, by omega, ftLo⟩

public theorem vw33Low31_rt {a : ℕ}
    (h : a < 176 ∨ (repIdBase31 n 73 ≤ a ∧ a < repIdBase31 n 73 + 6 * 73)) :
    a < 192 ∨ (regionBase n .bfsWork ≤ a ∧ a < bfsDist74 n) ∨
      regionBase n .bfsWork + seg n ≤ a := by
  obtain ⟨-, -, -, -, v⟩ := vw33FT_facts n
  have hVi : regionBase n .views = 8 * seg n := rfl
  have hBW : regionBase n .bfsWork = 4 * seg n := rfl
  omega

public theorem vw33RepW_of (n a : ℕ)
    (h : (128 ≤ a ∧ a < 176) ∨ (repIdBase31 n 73 ≤ a ∧ a < repIdBase31 n 73 + 6 * 73) ∨
      vw33EntryW (repIdBase31 n 73) a ∨ rp31LoopW n a ∨ rep37Writes n a ∨ (148 ≤ a ∧ a < 155)) :
    vw33RepW n a := by
  obtain ⟨-, f31, f32, -, -⟩ := vw33FT_facts n
  have e37 := rep37_in_region n
  have top := repIdTop31 n
  have s30 : segBase n 30 + seg n = segBase n 31 := by simp only [segBase]; ring
  have s3132 : segBase n 31 + seg n = segBase n 32 := by simp only [segBase]; ring
  unfold vw33EntryW rp31LoopW rep37Writes rp31W at h
  unfold vw33RepW
  omega

public theorem vw33RepW_facts {n a : ℕ} (h : vw33RepW n a) :
    (a < 176 ∨ (256 ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
      (segBase n 28 ≤ a ∧ a < segBase n 32 ∧ lay31OrdSlot n 0 + 2 * n ≤ a)) ∧
    views31Writes n a ∧ ¬ (segBase n 29 ≤ a ∧ a < segBase n 30) := by
  have q := quadratic_le_seg n
  have low := low_le_seg n
  have n2 : 2 * n ≤ seg n := by nlinarith
  have o0 : lay31OrdSlot n 0 = segBase n 29 := by unfold lay31OrdSlot lay31Ord; ring
  have s29 : segBase n 29 + seg n = segBase n 30 := by simp only [segBase]; ring
  have s28 : segBase n 28 + seg n = segBase n 29 := by simp only [segBase]; ring
  have hVi : regionBase n .views = 8 * seg n := rfl
  have hBW : regionBase n .bfsWork = 4 * seg n := rfl
  have s28' : segBase n 28 = 28 * seg n := rfl
  unfold vw33RepW cstackBase at h
  unfold views31Writes cstackBase
  omega

public theorem vw33_entry_off_loop (n : ℕ) {r : ℕ} (hr : r ≤ 5) :
    ¬ rp31LoopW n (repIdBase31 n 73 + 6 * 72 + r) := by
  obtain ⟨-, f31, f32, -, v⟩ := vw33FT_facts n
  have hVi : regionBase n .views = 8 * seg n := rfl
  have s30 : segBase n 30 ≤ segBase n 31 := by simp only [segBase]; omega
  unfold rp31LoopW cstackBase
  omega

set_option maxHeartbeats 8000000 in

public theorem vw33RepPhase_spec {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} {cg : ℕ} (hcg : 367 ≤ cg)
    (hn : 0 < n) (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j ans m)
    (jc : Holds m 176 j) :
    MemSpec (vw33RepPhase bfs74) m fun k m' ↦
      RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j ans m' ∧
      RepReady33 ctx raw j m' ∧ FrameOn (vw33RepW n) m m' ∧
      k ≤ 25400 + ((∑ f ∈ roundFams31 ctx,
          repCharge31 (bfsSteps74 bs74CB) cg n (famZ31 ctx raw j f) (repQ31 ctx raw j f)) + 3) +
        repCharge31 (bfsSteps74 bs74CB) cg n (famZ31 ctx raw j (.cumulative ctx.σ))
          (repQ31 ctx raw j (.cumulative ctx.σ)) := by
  have hσ := rs.static.sigma_eq
  obtain ⟨hk, hjw⟩ := vw31_hk rs.static rs.bits hn j
  obtain ⟨ftLo', f31, f32, fw, ftLo⟩ := vw33FT_facts n
  have big := word_big n
  have sf : ∀ a, vw33RepW n a → _ := fun a h ↦ (vw33RepW_facts h).1
  unfold vw33RepPhase

  refine MemSpec.bind (vwRepSetup_spec rs.static rs.dir hjw jc) ?_
  rintro k₁ m₁ ⟨tab₁, c167, c168, c152, f₁, cost₁⟩
  have f₁' : FrameOn (vw33RepW n) m m₁ := f₁.mono fun a h ↦ vw33RepW_of n a (by omega)
  obtain ⟨st₁, ready₁⟩ := rt_keep rs.static rs.ready f₁ fun a h ↦ vw33Low31_rt (by omega)
  have rs₁ := vw33_state_frame rs st₁ ready₁ f₁' fun a h ↦ by have := sf a h; omega
  have jc₁ : Holds m₁ 176 j := rd_hold f₁ jc (by omega) (by omega)

  refine MemSpec.bind (vw33Entry37_spec rs₁.static rs₁.dir hjw jc₁ ftLo' (by omega) c168) ?_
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

  unfold rp33Reps
  refine MemSpec.bind (rp33Loop_spec bfs74_core hcg hn raw j (repIdBase31 n 73) ftLo
    (by omega) (fun a h1 _ ↦ Or.inr h1) hk st₂ ready₂ rs₂.bits tab₂ c167₂ c168₂ c152₂) ?_
  rintro k₃ m₃ ⟨rr₃, st₃, ready₃, bits₃, h168, h152, f₃, cost₃⟩

  have e72 : 6 * (2 * ctx.σ) = 6 * 72 := by rw [hσ]
  rw [e72] at ent₂ h168
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := ent₂
  have ent₃ : Rp33Entry ctx j (repIdBase31 n 73 + 6 * 72) m₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Holds, ← Nat.add_zero (repIdBase31 n 73 + 6 * 72),
        f₃.read (by omega) (vw33_entry_off_loop n (by norm_num))]
      simpa using t0
    · rw [f₃.read (by omega) (vw33_entry_off_loop n (r := 1) (by norm_num))]; exact t1
    · rw [Holds, f₃.read (by omega) (vw33_entry_off_loop n (r := 2) (by norm_num))]; exact t2
    · rw [Holds, f₃.read (by omega) (vw33_entry_off_loop n (r := 3) (by norm_num))]; exact t3
    · rw [Holds, f₃.read (by omega) (vw33_entry_off_loop n (r := 4) (by norm_num))]; exact t4
    · rw [Holds, f₃.read (by omega) (vw33_entry_off_loop n (r := 5) (by norm_num))]; exact t5

  refine MemSpec.mono (rp33Block37_spec bfs74_core (cg := cg) (by omega) hn raw j (by omega)
    (by omega) st₃ ready₃ bits₃ hk ent₃ h168 h152) ?_
  rintro k₄ m₄ ⟨rw₄, st₄, ready₄, bits₄, f₄, -, keep₄, -, cost₄⟩
  have fr : FrameOn (vw33RepW n) m m₄ :=
    ((f₁'.trans f₂').trans (f₃.mono fun a h ↦ vw33RepW_of n a (by tauto))).trans
      (f₄.mono fun a h ↦ vw33RepW_of n a (by tauto))
  refine ⟨vw33_state_frame rs st₄ ready₄ fr (fun a h ↦ by have := sf a h; omega),
    ⟨keep₄ rr₃, ?_⟩, fr, by omega⟩
  rw [show ctx.σ + 1 = 37 by omega]
  exact rw₄

end Rep

section Main

variable {n : ℕ}

@[expose] public def round33Views (bfs : Stmt) : Stmt :=
  .seq (vw33Init bfs) (.seq (vw33Orders bfs 36) (.seq (vw33RepPhase bfs) selw33Fill))

@[expose] public def cgV33 : ℕ := 1000

public theorem vw33Count_views (j : ℕ) :
    (if j = 0 then 1 else 0) + vw33Count 36 = views33OrderCount 36 j := by
  unfold vw33Count views33OrderCount
  split_ifs <;> omega

public theorem vw33_cost_le {O S R cg k₁ k₂ k₃ k₄ n b : ℕ} (hcg : 1000 ≤ cg)
    (h₁ : k₁ ≤ b * (O + 300) + 4) (h₂ : k₂ ≤ vw33Count 36 * (O + 300) + 1)
    (h₃ : k₃ ≤ 25400 + (S + 3) + R) (h₄ : k₄ ≤ 92 * (n + 1)) :
    k₁ + (k₂ + (k₃ + k₄)) ≤
      (b + vw33Count 36) * (O + cg) + S + R + cg * (n + 1) + cg * (36 + 1) := by
  have e : vw33Count 36 = 107 := rfl
  rw [e] at h₂ ⊢
  have a1 : (b + 107) * (O + 300) ≤ (b + 107) * (O + cg) := Nat.mul_le_mul_left _ (by omega)
  have a2 : 92 * (n + 1) ≤ cg * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have a3 : (b + 107) * (O + 300) = b * (O + 300) + 107 * (O + 300) := by ring
  omega

public theorem selw33W_facts {n a : ℕ} (h : selw33Writes n a) :
    (a < 192 ∨ (regionBase n .bfsWork ≤ a ∧ a < bfsDist74 n) ∨
      regionBase n .bfsWork + seg n ≤ a) ∧
    (a < 176 ∨ (segBase n 28 ≤ a ∧ a < segBase n 32 ∧ a < lay31OrdSlot n 0)) ∧
    ¬ (segBase n 29 ≤ a ∧ a < segBase n 30) ∧ ¬ (segBase n 30 ≤ a ∧ a < segBase n 32) ∧
    views31Writes n a := by
  obtain ⟨eKW, eBW, tBW, hseg, -⟩ := selw33_addr n
  have hBW : regionBase n .bfsWork = 4 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have o0 : lay31OrdSlot n 0 = 29 * seg n := by unfold lay31OrdSlot lay31Ord segBase; ring
  refine ⟨?_, ?_, ?_, ?_, (selW33_in_views31 n a h).1⟩ <;> unfold selw33Writes at h <;> omega

public theorem vw33V12_facts (n a : ℕ) :
    (build33Writes n 0 a → views31Writes n a) ∧ (vw33LoopW n a → views31Writes n a) ∧
    (vw33LoopW n a → ¬ (lay31OrdSlot n 0 ≤ a ∧ a < lay31OrdSlot n 0 + 2 * n)) := by
  have F := lay33_facts n
  have o0 : lay31OrdSlot n 0 = 29 * seg n := by unfold lay31OrdSlot lay31Ord segBase; ring
  have o37 : lay31OrdSlot n 37 = 29 * seg n + 37 * (2 * n) := by
    unfold lay31OrdSlot lay31Ord segBase; ring
  have o181 : lay31OrdSlot n 181 = 29 * seg n + 362 * n := by
    unfold lay31OrdSlot lay31Ord segBase; ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · unfold build33Writes at h; unfold views31Writes; omega
  · unfold vw33LoopW at h; unfold views31Writes; omega
  · unfold vw33LoopW at h; omega

set_option maxHeartbeats 8000000 in

public theorem round33Views_spec_of_le {cg : ℕ} (hcg : cgV33 ≤ cg) :
    Round33ViewsSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (round33Views bfs74) cg := by
  intro hbfs n ctx L raw u j ans m hn jc rs
  have hcg' : 1000 ≤ cg := hcg
  have hσ := rs.static.sigma_eq
  have e176 : ctl74Round = 176 := rfl
  rw [e176] at jc
  unfold round33Views

  refine MemSpec.bind (vw33Init_spec hbfs hn rs jc) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, wI, f₁, cost₁⟩

  refine MemSpec.bind (vw33Orders_spec hbfs hn hσ 36 le_rfl m₁ rs₁ jc₁) ?_
  rintro k₂ m₂ ⟨rs₂, jc₂, ws, f₂, cost₂⟩

  refine MemSpec.bind (vw33RepPhase_spec (cg := cg) (by omega) hn rs₂ jc₂) ?_
  rintro k₃ m₃ ⟨rs₃, rr₃, f₃, cost₃⟩

  refine MemSpec.mono (selw33Fill_spec rs₃.static rs₃.dir) ?_
  rintro k₄ m₄ ⟨sel, st₄, -, f₄, cost₄⟩
  obtain ⟨-, ready₄⟩ := rt_keep rs₃.static rs₃.ready f₄ fun a h ↦ (selw33W_facts h).1
  have rs₄ := vw33_state_frame rs₃ st₄ ready₄ f₄ fun a h ↦ by
    have := (selw33W_facts h).2.1; omega

  have rr₄ : RepReady33 ctx raw j m₄ := by
    have top := repIdTop31 n
    have e37 := rep37_in_region n
    refine ⟨RepReady31.of_frame (by omega) rr₃.1 f₄ fun a h1 h2 h ↦ ?_,
      repWords31_block_frame (fi := ctx.σ + 1) (by omega) rr₃.2 f₄ (fun a h1 h2 h ↦ ?_)
        (fun a h1 h2 h ↦ ?_)⟩
    · exact (selw33W_facts h).2.2.2.1 ⟨h1, by omega⟩
    · rw [show ctx.σ + 1 = 37 by omega] at h1 h2
      exact (selw33W_facts h).2.2.2.1 ⟨by unfold lay33RepId37 at e37; omega,
        by unfold lay33RepId37 at e37; omega⟩
    · rw [show ctx.σ + 1 = 37 by omega] at h1 h2
      exact (selw33W_facts h).2.2.2.1 ⟨by unfold lay33RepTab37 at e37; omega,
        by unfold lay33RepTab37 at e37; omega⟩

  have keep : ∀ {s : ℕ} {ord : Fin n ≃ Fin n}, s ≤ 180 →
      OrderWords31 m₂ (lay31OrdSlot n s) ord → OrderWords31 m₄ (lay31OrdSlot n s) ord :=
    fun hs h ↦ ow33_keep_r29 hs (ow33_keep_r29 hs h f₃ fun a h1 h2 h ↦
      (vw33RepW_facts h).2.2 ⟨h1, h2⟩) f₄ fun a h1 h2 h ↦ (selw33W_facts h).2.2.1 ⟨h1, h2⟩
  refine ⟨rs₄, ⟨?_, fun t ↦ ?_⟩, rr₄, sel, ?_, ?_⟩
  · by_cases hj0 : (j : ℕ) = 0
    · have w₂ : OrderWords31 m₂ (lay31OrdSlot n 0) (prevOrder33 ctx u j) :=
        orderWords31_of_frame (by norm_num) (wI hj0) f₂ fun a h1 h2 h ↦
          (vw33V12_facts n a).2.2 h ⟨h1, h2⟩
      show OrderWords31 m₄ (lay31OrdSlot n 0) _
      exact keep (by norm_num) w₂
    · exact rs₄.prev (Nat.pos_of_ne_zero hj0)
  · obtain ⟨a1, a2, a3⟩ := ws t.val t.isLt (by omega)
    have ht := t.isLt
    exact ⟨keep (by simp only [ord33Slot]; omega) a1, keep (by simp only [ord33Slot]; omega) a2,
      fun h ↦ keep (by simp only [ord33Slot]; omega) (a3 h)⟩
  · exact (((f₁.mono fun a h ↦ (vw33V12_facts n a).1 h).trans
      (f₂.mono fun a h ↦ (vw33V12_facts n a).2.1 h)).trans
      (f₃.mono fun a h ↦ (vw33RepW_facts h).2.1)).trans
      (f₄.mono fun a h ↦ (selw33W_facts h).2.2.2.2)
  · have hb : (if (j : ℕ) = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have c₁ : k₁ ≤ (if (j : ℕ) = 0 then 1 else 0) *
        (ordCost33 (bfsSteps74 bs74CB) n (ctx.Δ ^ 2) + 300) + 4 := by
      by_cases hj0 : (j : ℕ) = 0
      · simp only [hj0, ite_true, one_mul] at cost₁ ⊢
        exact cost₁
      · simp only [hj0, ite_false, zero_mul, zero_add] at cost₁ ⊢
        exact cost₁
    have hc := vw33_cost_le (S := ∑ f ∈ roundFams31 ctx, repCharge31 (bfsSteps74 bs74CB) cg n
      (famZ31 ctx raw j f) (repQ31 ctx raw j f)) hcg' c₁ cost₂ cost₃ cost₄
    have e1 : views33OrderCount ctx.σ j = (if (j : ℕ) = 0 then 1 else 0) + vw33Count 36 := by
      rw [hσ, vw33Count_views]
    have e2 : cg * (ctx.σ + 1) = cg * (36 + 1) := by rw [hσ]
    unfold views33Charge
    rw [e1, e2]
    omega

public theorem round33Views_spec :
    Round33ViewsSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (round33Views bfs74) cgV33 :=
  round33Views_spec_of_le le_rfl

end Main

end BeyondImp033Views

#print axioms BeyondImp033Views.symPar33_initial
#print axioms BeyondImp033Views.symPar33_search
#print axioms BeyondImp033Views.symPar33_cumulative
#print axioms BeyondImp033Views.symPar33_auxiliary
#print axioms BeyondImp033Views.bitWord_ofNat
#print axioms BeyondImp033Views.os33Head_spec
#print axioms BeyondImp033Views.os33Par_spec
#print axioms BeyondImp033Views.os33Dir_spec
#print axioms BeyondImp033Views.os33Out_spec
#print axioms BeyondImp033Views.ordSetup33W_build
#print axioms BeyondImp033Views.ordSetup33_spec
#print axioms BeyondImp033Views.vw33_state_frame
#print axioms BeyondImp033Views.build33_state_shape
#print axioms BeyondImp033Views.ord33Call_spec
#print axioms BeyondImp033Views.build33_loopW
#print axioms BeyondImp033Views.ow33_keep_build
#print axioms BeyondImp033Views.ow33_keep_r29
#print axioms BeyondImp033Views.VwOrds33.keep
#print axioms BeyondImp033Views.vw33Orders_spec
#print axioms BeyondImp033Views.vw33Init_spec
#print axioms BeyondImp033Views.vw33RepCells_spec
#print axioms BeyondImp033Views.vw33Extra37_spec
#print axioms BeyondImp033Views.vw33Entry37_spec
#print axioms BeyondImp033Views.rp31FamTable_frame
#print axioms BeyondImp033Views.vw33FT_facts
#print axioms BeyondImp033Views.vw33Low31_rt
#print axioms BeyondImp033Views.vw33RepW_of
#print axioms BeyondImp033Views.vw33RepW_facts
#print axioms BeyondImp033Views.vw33_entry_off_loop
#print axioms BeyondImp033Views.vw33RepPhase_spec
#print axioms BeyondImp033Views.vw33Count_views
#print axioms BeyondImp033Views.vw33_cost_le
#print axioms BeyondImp033Views.selw33W_facts
#print axioms BeyondImp033Views.vw33V12_facts
#print axioms BeyondImp033Views.round33Views_spec_of_le
#print axioms BeyondImp033Views.round33Views_spec
