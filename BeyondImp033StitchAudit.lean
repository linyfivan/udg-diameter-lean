module

public import BeyondImp033SpecAudit
public import BeyondImp033ClassifyAudit
public import Round74PieceAudit

namespace BeyondImp033Stitch

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Route BeyondImp033Sel
  BeyondImp033Sc BeyondImp033Classify BeyondImp033Spec BeyondImp033Expect BeyondImp033Layout

section Prog

@[expose] public def stSrc33 {α : Type*} (c : ℕ) (a b d : α) : α :=
  if c / 2 = 0 then a else if c - 2 = 0 then b else d

@[expose] public def st33Setup : Stmt :=
  .seq (copyWordCell 244 156) mgSetup

@[expose] public def st33Sel : Stmt :=
  .seq (bumpCell 161 191 151 1) (.seq (derefWordCell 161 0 162) (.seq (halveCell 163 162)
    (iteCell 163 (copyWordCell 240 132) (.seq (subConstCell 164 162 2)
      (iteCell 164 (copyWordCell 241 132) (copyWordCell 245 132))))))

@[expose] public def st33Body : Stmt :=
  .seq pcPrologue (.seq st33Sel mgTail)

@[expose] public def stitch33 : Stmt :=
  .seq st33Setup (.seq (rowListInit 128) (whileCell 150 st33Body))

public theorem stitch33_eq : stitch33 = .seq st33Setup (.seq (rowListInit 128)
    (whileCell 150 (.seq pcPrologue (.seq st33Sel mgTail)))) := rfl

end Prog

section Glue

variable {w : ℕ}

private theorem st_frame_of {c C lo hi : ℕ} {m m' : Mem w} {W : ℕ → Prop}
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

private theorem st_hold {a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

public theorem st33Sel_spec {B pos c A3 A4 A8 : ℕ} {m : Mem w} (big : 256 < 2 ^ w)
    (cFit : c < 2 ^ w) (Blo : 256 ≤ B) (addrFit : B + pos < 2 ^ w)
    (c191 : Holds m 191 B) (c151 : Holds m 151 pos) (cw : Holds m (B + pos) c)
    (h240 : Holds m 240 A3) (h241 : Holds m 241 A4) (h245 : Holds m 245 A8) :
    MemSpec st33Sel m fun k m' ↦ Holds m' 132 (stSrc33 c A3 A4 A8) ∧
      FrameOn (fun a ↦ a = 132 ∨ (161 ≤ a ∧ a ≤ 164)) m m' ∧ k ≤ 40 := by
  unfold Holds at c191 c151 cw h240 h241 h245
  unfold st33Sel
  mstep bumpCell_spec (mult := 1) (dst := 161) c191 c151
  mstep derefWordCell_spec (off := 0) (dst := 162) (p := B + pos) (by cell_read)
    (by cell_read)
  mstep halveCell_spec (dst := 163) (a := c) (by cell_read)
  by_cases h0 : c / 2 = 0
  · refine MemSpec.iteCell_zero (by rw [h0]; cell_read) ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec (src := 240) (dst := 132) (by cell_read)) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨by unfold stSrc33; rw [ite_eq_left h0]; vr_read, by vr_frame, by omega⟩
  · refine MemSpec.iteCell_nonzero (by cell_read) (ofNat_word_ne_zero (Nat.pos_of_ne_zero h0)
      (by omega)) ?_ (by omega)
    mstep subConstCell_spec (dst := 164) (k := 2) (a := c) (by cell_read)
    by_cases h2 : c - 2 = 0
    · refine MemSpec.iteCell_zero (by rw [h2]; cell_read) ?_ (by omega)
      refine MemSpec.mono (copyWordCell_spec (src := 241) (dst := 132) (by cell_read)) ?_
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨by unfold stSrc33; rw [ite_eq_right h0, ite_eq_left h2]; vr_read, by vr_frame,
        by omega⟩
    · refine MemSpec.iteCell_nonzero (by cell_read) (ofNat_word_ne_zero (Nat.pos_of_ne_zero h2)
        (by omega)) ?_ (by omega)
      refine MemSpec.mono (copyWordCell_spec (src := 245) (dst := 132) (by cell_read)) ?_
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨by unfold stSrc33; rw [ite_eq_right h0, ite_eq_right h2]; vr_read, by vr_frame,
        by omega⟩

public theorem st33Tail_spec {n P X t r pos lb D Dhi R F : ℕ}
    {rows pre : List (List (ℕ × ℕ))} {out : List (ℕ × ℕ)} {m : Mem w}
    (lbLow : 256 ≤ lb) (layX : lb + 3 * (n + 1) ≤ X) (layD : lb + 3 * (n + 1) ≤ D)
    (DhiFit : Dhi < 2 ^ w) (_posFit : pos + 1 < 2 ^ w)
    (src : RowListBuild74 m X P rows) (hi : t < rows.length) (hrow : rows[t] = out)
    (olen : out.length ≤ n + 1) (oc : CanonicalRuns out) (os : ∀ x ∈ out, x.2 ≤ R)
    (Rfit : R < 2 ^ w)
    (dest : RowListBuild74 m D P pre) (hpre : pre.length = t) (room : t < P)
    (win : D + P + 1 + 3 * (runsBefore pre pre.length + out.length) ≤ Dhi)
    (h132 : Holds m 132 X) (h150 : Holds m 150 (r + 1)) (h151 : Holds m 151 pos)
    (h153 : Holds m 153 P) (h155 : Holds m 155 t) (h156 : Holds m 156 D) (h159 : Holds m 159 F)
    (h175 : Holds m 175 R) (h236 : Holds m 236 lb) :
    MemSpec mgTail m fun k m' ↦
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
        (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m m' ∧
      k ≤ 100 * out.length + 300 := by
  have fitX := src.2.1
  have fitD := dest.2.1
  have pLe := src.1
  have eR := runsBefore_succ hi
  have mR := runsBefore_mono (rows := rows) (show t + 1 ≤ rows.length by omega)
  have oL : (rows[t]'hi).length = out.length := by rw [hrow]
  unfold mgTail
  mstep copyWordCell_spec (src := 153) (dst := 133) h153
  mstep copyWordCell_spec (src := 155) (dst := 134) (by cell_read)
  mstep copyWordCell_spec (src := 236) (dst := 135) (by cell_read)
  refine MemSpec.bind (rowListRead_spec_below (C := 128) (d := lb) (b := X) (k := P) (i := t)
    (by omega) (src.of_same (by rl_same)) hi (by omega) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)) ?_
  rintro k₂ m₂ ⟨words, cnt, -, -, b5, b6, b7, keep₂, same₂, cost₂⟩
  rw [hrow] at words cnt
  rw [oL] at keep₂ cost₂
  have f₂ := st_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (lb ≤ x ∧ x < lb + 3 * (n + 1)))
    keep₂ same₂ fun x h ↦ by omega
  have g : ∀ a x, Holds m a x → a < 2 ^ w → 140 ≤ a → a < lb → a ≠ 133 → a ≠ 134 → a ≠ 135 →
      Holds m₂ a x := fun a x h fa l u n1 n2 n3 ↦
    st_hold f₂ (by vr_read h) fa (by omega)
  have g150 := g _ _ h150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g151 := g _ _ h151 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g153 := g _ _ h153 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g155 := g _ _ h155 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g156 := g _ _ h156 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g159 := g _ _ h159 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g175 := g _ _ h175 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine MemSpec.bind (mgCheck_spec (by omega) oc os Rfit lbLow (by omega) (by omega) words cnt b7
    g175 g159) ?_
  rintro k₃ m₃ ⟨c159, f₃, cost₃⟩
  have h : ∀ a x, Holds m₂ a x → a < 2 ^ w → ¬ ((145 ≤ a ∧ a ≤ 148) ∨ a = 159) → Holds m₃ a x :=
    fun a x h fa wa ↦ st_hold f₃ h fa wa
  mstep copyWordCell_spec (src := 156) (dst := 132) (h _ _ g156 (by omega) (by omega))
  mstep copyWordCell_spec (src := 153) (dst := 133) (by vr_read (h _ _ g153 (by omega) (by omega)))
  mstep copyWordCell_spec (src := 155) (dst := 134) (by vr_read (h _ _ g155 (by omega) (by omega)))
  have words₃ : RunPairWords m₃ lb out :=
    runPairWords_of_same words (f₃.same fun x l r ↦ by omega) (by omega)
  refine MemSpec.bind (rowListAppend_spec_below (C := 128) (s := lb) (b := D) (k := P)
    (rows := pre) (row := out) (by omega) (by omega) (by omega) (by omega)
    (dest.of_same (Same.trans (Same.trans (by rl_same) (f₂.same fun x l r ↦ by omega))
      (Same.trans (f₃.same fun x l r ↦ by omega) (by rl_same))))
    (runPairWords_of_same words₃ (by rl_same) (by omega))
    (by vr_read) (by vr_read)
    (by rw [hpre]; vr_read)
    (by vr_read (h _ _ b7 (by omega) (by omega)))
    (by vr_read (h _ _ cnt (by omega) (by omega)))) ?_
  rintro k₄ m₄ ⟨dest₄, -, -, -, -, -, -, keep₄, same₄, cost₄⟩
  have f₄ := st_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (D ≤ x ∧ x < Dhi)) keep₄ same₄
    fun x h ↦ by omega
  have k151 : Holds m₄ 151 pos := st_hold f₄ (by vr_read (h _ _ g151 (by omega) (by omega)))
    (by omega) (by omega)
  have k150 : Holds m₄ 150 (r + 1) := st_hold f₄ (by vr_read (h _ _ g150 (by omega) (by omega)))
    (by omega) (by omega)
  have k159 : Holds m₄ 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) :=
    st_hold f₄ (by vr_read c159) (by omega) (by omega)
  mstep addConstCell_spec k151
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read k150)
  refine ⟨dest₄.of_same (by rl_same), by vr_val, by vr_val, by vr_read k159, ?_, by omega⟩
  refine FrameOn.update (FrameOn.update ?_ (by omega) (by omega)) (by omega) (by omega)
  have F₀ : FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
      (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m
      (cellUpdate (cellUpdate (cellUpdate m 133 (.word (BitVec.ofNat w P))) 134
        (.word (BitVec.ofNat w t))) 135 (.word (BitVec.ofNat w lb))) := by vr_frame
  refine F₀.trans ((f₂.mono fun x h ↦ by omega).trans ((f₃.mono fun x h ↦ by omega).trans ?_))
  refine FrameOn.trans (m₂ := cellUpdate (cellUpdate (cellUpdate m₃ 132 (.word (BitVec.ofNat w D)))
    133 (.word (BitVec.ofNat w P))) 134 (.word (BitVec.ofNat w t))) (by vr_frame)
    (f₄.mono fun x h ↦ by omega)

@[expose] public def st33W (n lb D Dhi x : ℕ) : Prop :=
  (128 ≤ x ∧ x ≤ 151) ∨ x = 154 ∨ x = 155 ∨ (157 ≤ x ∧ x ≤ 164) ∨
    (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)

public theorem st33Body_spec {n S pos ps t r P B c A3 A4 A8 lb D Dhi R F bdv v : ℕ}
    {rows3 rows4 rows8 pre : List (List (ℕ × ℕ))} {r3 r4 r8 out : List (ℕ × ℕ)} {m : Mem w}
    (big : 256 ≤ S) (Sfit : S + 4 * (n + 1) + 16 < 2 ^ w) (hpos : pos < n) (hv : v < n)
    (hps : ps ≤ pos) (hidx : pos - ps = t)
    (cFit : c < 2 ^ w) (Blo : 256 ≤ B) (Bfit : B + pos < 2 ^ w)
    (lbLow : 256 ≤ lb) (lay3 : lb + 3 * (n + 1) ≤ A3) (lay4 : lb + 3 * (n + 1) ≤ A4)
    (lay8 : lb + 3 * (n + 1) ≤ A8) (layD : lb + 3 * (n + 1) ≤ D) (DhiFit : Dhi < 2 ^ w)
    (src3 : RowListBuild74 m A3 P rows3) (src4 : RowListBuild74 m A4 P rows4)
    (src8 : RowListBuild74 m A8 P rows8)
    (hi3 : t < rows3.length) (hi4 : t < rows4.length) (hi8 : t < rows8.length)
    (hr3 : rows3[t] = r3) (hr4 : rows4[t] = r4) (hr8 : rows8[t] = r8)
    (hout : out = stSrc33 c r3 r4 r8)
    (olen : out.length ≤ n + 1) (oc : CanonicalRuns out) (os : ∀ x ∈ out, x.2 ≤ R)
    (Rfit : R < 2 ^ w)
    (dest : RowListBuild74 m D P pre) (hpre : pre.length = t) (room : t < P)
    (win : D + P + 1 + 3 * (runsBefore pre pre.length + out.length) ≤ Dhi)
    (h150 : Holds m 150 (r + 1)) (h151 : Holds m 151 pos) (h152 : Holds m 152 ps)
    (h153 : Holds m 153 P) (h156 : Holds m 156 D) (h159 : Holds m 159 F) (h175 : Holds m 175 R)
    (h191 : Holds m 191 B) (cn : Holds m 193 n) (cS : Holds m 227 S) (h236 : Holds m 236 lb)
    (h240 : Holds m 240 A3) (h241 : Holds m 241 A4) (h245 : Holds m 245 A8)
    (cw : Holds m (B + pos) c)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v) (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv) :
    MemSpec st33Body m fun k m' ↦
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (st33W n lb D Dhi) m m' ∧ k ≤ 100 * out.length + 402 := by
  have fit3 := src3.2.1
  have fit4 := src4.2.1
  have fit8 := src8.2.1
  have fitD := dest.2.1
  unfold st33Body
  refine MemSpec.bind (pcPrologue_spec big Sfit hpos hv hps cn cS h151 h152 cv cb) ?_
  rintro k₁ m₁ ⟨c160, c154, c155, f₁, rfl⟩
  rw [hidx] at c155
  have up : ∀ a x, Holds m a x → a < 2 ^ w → a ≠ 154 → a ≠ 155 → a ≠ 157 → a ≠ 158 → a ≠ 160 →
      Holds m₁ a x := fun a x h fa n1 n2 n3 n4 n5 ↦ st_hold f₁ h fa (by omega)
  refine MemSpec.bind (st33Sel_spec (A3 := A3) (A4 := A4) (A8 := A8) (by omega) cFit Blo Bfit
    (up _ _ h191 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (up _ _ h151 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (up _ _ cw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (up _ _ h240 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (up _ _ h241 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (up _ _ h245 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨c132, f₂, cost₂⟩
  have up2 : ∀ a x, Holds m a x → a < 2 ^ w → a ≠ 154 → a ≠ 155 → a ≠ 157 → a ≠ 158 → a ≠ 160 →
      a ≠ 132 → (a < 161 ∨ 164 < a) → Holds m₂ a x := fun a x h fa n1 n2 n3 n4 n5 n6 n7 ↦
    st_hold f₂ (up a x h fa n1 n2 n3 n4 n5) fa (by omega)
  have sm : ∀ lo hi, 256 ≤ lo → Same lo hi m m₂ := fun lo hi hlo ↦
    (f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)
  have dest₂ : RowListBuild74 m₂ D P pre := dest.of_same (sm _ _ (by omega))
  have tail : ∀ (X : ℕ) (rows : List (List (ℕ × ℕ))), lb + 3 * (n + 1) ≤ X →
      RowListBuild74 m₂ X P rows → ∀ hi : t < rows.length, rows[t] = out →
      Holds m₂ 132 X →
      MemSpec mgTail m₂ fun k m' ↦
        RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
        Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
          (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m₂ m' ∧
        k ≤ 100 * out.length + 300 := fun X rows lay src hi hrow c ↦
    st33Tail_spec lbLow lay layD DhiFit (by omega) src hi hrow olen oc os Rfit dest₂ hpre room
      win c
      (up2 _ _ h150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (up2 _ _ h151 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (up2 _ _ h153 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (st_hold f₂ c155 (by omega) (by omega))
      (up2 _ _ h156 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (up2 _ _ h159 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (up2 _ _ h175 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (up2 _ _ h236 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
  have post : ∀ k m', (RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧
      Holds m' 151 (pos + 1) ∧ Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
        (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m₂ m' ∧
      k ≤ 100 * out.length + 300) →
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (st33W n lb D Dhi) m m' ∧ 62 + (k₂ + k) ≤ 100 * out.length + 402 := by
    rintro k m' ⟨a1, a2, a3, a4, f, c⟩
    refine ⟨a1, a2, a3, a4, ?_, by omega⟩
    refine (f₁.mono fun x h ↦ ?_).trans ((f₂.mono fun x h ↦ ?_).trans (f.mono fun x h ↦ ?_))
    · unfold st33W; omega
    · unfold st33W; omega
    · unfold st33W; omega
  unfold stSrc33 at c132 hout
  by_cases h0 : c / 2 = 0
  · rw [ite_eq_left h0] at c132 hout
    subst hout
    exact MemSpec.mono (tail A3 rows3 lay3 (src3.of_same (sm _ _ (by omega))) hi3 hr3 c132) post
  · rw [ite_eq_right h0] at c132 hout
    by_cases h2 : c - 2 = 0
    · rw [ite_eq_left h2] at c132 hout
      subst hout
      exact MemSpec.mono (tail A4 rows4 lay4 (src4.of_same (sm _ _ (by omega))) hi4 hr4 c132) post
    · rw [ite_eq_right h2] at c132 hout
      subst hout
      exact MemSpec.mono (tail A8 rows8 lay8 (src8.of_same (sm _ _ (by omega))) hi8 hr8 c132) post

end Glue

section Loop

variable {n : ℕ}

@[expose] public def stRow33 (code : Fin n → ℕ) (rX rY rH : Fin n → List (ℕ × ℕ)) (v : Fin n) :
    List (ℕ × ℕ) :=
  stSrc33 (code v) (rX v) (rY v) (rH v)

public theorem pieceRows74_forall {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (valid : L.Valid point Δ) (p : Fin L.count) (f : Fin n → List (ℕ × ℕ))
    {Q : List (ℕ × ℕ) → Prop} (hnil : Q []) (h : ∀ v ∈ L.piece p, Q (f v)) :
    ∀ r ∈ L.pieceRows74 p f, Q r := by
  intro r hr
  simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
  obtain ⟨t, ht, rfl⟩ := hr
  split_ifs with hh
  · exact h _ ((L.mem_piece).mpr ((valid.member_pieceOf_eq_iff p ⟨L.pieceStart p + t, hh⟩).mpr
      ⟨by show L.pieceStart p ≤ L.pieceStart p + t; omega,
        by show L.pieceStart p + t < L.pieceStart p + (L.piece p).card; omega⟩))
  · exact hnil

public theorem st33Loop_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (code : Fin n → ℕ) (rX rY rH : Fin n → List (ℕ × ℕ)) {R B : ℕ}
    (shape : ∀ v ∈ L.piece p, CanonicalRuns (stRow33 code rX rY rH v) ∧
      ∀ x ∈ stRow33 code rX rY rH v, x.2 ≤ R) (hR : R ≤ n) (codeLe : ∀ v, code v ≤ 3)
    (srcX : RowList74 m (slotBase74 n 3) (L.pieceRows74 p rX))
    (srcY : RowList74 m (slotBase74 n 4) (L.pieceRows74 p rY))
    (srcH : RowList74 m (slotBase74 n 8) (L.pieceRows74 p rH))
    (capX : rowListCells (L.pieceRows74 p rX) ≤ seg n)
    (capY : rowListCells (L.pieceRows74 p rY) ≤ seg n)
    (Blo : slotBase74 n 8 ≤ B) (Bfit : B + n < 2 ^ wordWidth 96 n)
    (words : ∀ i : Fin n, L.member i ∈ L.piece p → Holds m (B + i) (code (L.member i)))
    (c150 : Holds m 150 (L.piece p).card) (c151 : Holds m 151 (L.pieceStart p))
    (c152 : Holds m 152 (L.pieceStart p)) (c153 : Holds m 153 (L.piece p).card)
    (c156 : Holds m 156 (slotBase74 n 7)) (c159 : Holds m 159 0) (c175 : Holds m 175 R)
    (c191 : Holds m 191 B)
    (dest : RowListBuild74 m (slotBase74 n 7) (L.piece p).card []) :
    MemSpec (whileCell 150 st33Body) m fun k m' ↦
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (stRow33 code rX rY rH)) ∧
      Holds m' 159 (nfFlag74 R (L.pieceRows74 p (stRow33 code rX rY rH))) ∧
      FrameOn (st33W n (regionBase n .leg) (slotBase74 n 7) (slotBase74 n 7 + seg n)) m m' ∧
      k ≤ ∑ v ∈ L.piece p, 100 * (stRow33 code rX rY rH v).length +
        406 * (L.piece p).card + 3 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have e3 : slotBase74 n 3 = 16 * seg n := rfl
  have e4 : slotBase74 n 4 = 17 * seg n := rfl
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e8 : slotBase74 n 8 = 21 * seg n := rfl
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have PS := L.pieceStart_add_card_le p
  have valid := st.valid
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c236 : Holds m 236 (regionBase n .leg) := db .leg
  have c240 : Holds m 240 (slotBase74 n 3) := db (.slot 3)
  have c241 : Holds m 241 (slotBase74 n 4) := db (.slot 4)
  have c245 : Holds m 245 (slotBase74 n 8) := db (.slot 8)
  obtain ⟨-, bN, -⟩ := st.sizes
  set P := (L.piece p).card with hP
  set D := slotBase74 n 7 with hD
  set g : Fin n → List (ℕ × ℕ) := stRow33 code rX rY rH with hg
  have lenX : (L.pieceRows74 p rX).length = P := L.pieceRows74_length p rX
  have lenY : (L.pieceRows74 p rY).length = P := L.pieceRows74_length p rY
  have lenH : (L.pieceRows74 p rH).length = P := L.pieceRows74_length p rH
  have lenG : (L.pieceRows74 p g).length = P := L.pieceRows74_length p g
  have lX : RowListBuild74 m (slotBase74 n 3) P (L.pieceRows74 p rX) := by
    have h : RowListBuild74 m (slotBase74 n 3) (L.pieceRows74 p rX).length
      (L.pieceRows74 p rX) := srcX
    rwa [lenX] at h
  have lY : RowListBuild74 m (slotBase74 n 4) P (L.pieceRows74 p rY) := by
    have h : RowListBuild74 m (slotBase74 n 4) (L.pieceRows74 p rY).length
      (L.pieceRows74 p rY) := srcY
    rwa [lenY] at h
  have lH : RowListBuild74 m (slotBase74 n 8) P (L.pieceRows74 p rH) := by
    have h : RowListBuild74 m (slotBase74 n 8) (L.pieceRows74 p rH).length
      (L.pieceRows74 p rH) := srcH
    rwa [lenH] at h
  have fitX := lX.2.1
  have fitY := lY.2.1
  have fitH := lH.2.1
  have cX := capX
  have cY := capY
  unfold rowListCells at cX cY
  have e5 : n * (n + 1) = n * n + n := by ring
  have glen : ∀ r ∈ L.pieceRows74 p g, r.length ≤ (n + 1) / 2 :=
    pieceRows74_forall valid p g (by simp) fun v hv ↦ by
      have h1 : (g v).length ≤ (R + 1) / 2 :=
        canonicalRuns_length_le (shape v hv).1 (shape v hv).2
      have h2 : (R + 1) / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right (by omega)
      omega
  have nhalf : (n + 1) / 2 ≤ n + 1 := Nat.div_le_self _ _
  have nh2 : P * ((n + 1) / 2) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) nhalf
  have offW : ∀ a, 165 ≤ a → a < regionBase n .leg →
      ¬ st33W n (regionBase n .leg) D (D + seg n) a := fun a h1 h2 w ↦ by
    unfold st33W at w; omega
  refine MemSpec.mono (MemSpec.countdown (N := P)
    (cost := fun i ↦ step11Pc L p (fun v ↦ 100 * (g v).length + 402) (P - (i + 1)))
    (fun r m' ↦ r ≤ P ∧ Holds m' 150 r ∧ Holds m' 151 (L.pieceStart p + (P - r)) ∧
      RowListBuild74 m' D P ((L.pieceRows74 p g).take (P - r)) ∧
      Holds m' 159 (nfFlag74 R ((L.pieceRows74 p g).take (P - r))) ∧
      FrameOn (st33W n (regionBase n .leg) D (D + seg n)) m m')
    (by omega) (fun r m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, c150, by simpa using c151, by simpa using dest, by simpa [nfFlag74_nil] using c159,
      FrameOn.refl _ _⟩) ?_
  · rintro r m₁ ⟨hr, h150, h151, dest1, h159, f1⟩
    have hpos : L.pieceStart p + (P - (r + 1)) < n := by omega
    have vPiece : L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ ∈ L.piece p := by
      rw [L.mem_piece]
      exact (valid.member_pieceOf_eq_iff p _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hrowX : (L.pieceRows74 p rX)[P - (r + 1)]'(by omega) =
        rX (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p rX]
    have hrowY : (L.pieceRows74 p rY)[P - (r + 1)]'(by omega) =
        rY (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p rY]
    have hrowH : (L.pieceRows74 p rH)[P - (r + 1)]'(by omega) =
        rH (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p rH]
    have hrowG : (L.pieceRows74 p g)[P - (r + 1)]'(by omega) =
        g (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p g]
    have cv : Holds m (regionBase n .staticData + 3 * (n + 1) + (L.pieceStart p + (P - (r + 1)))
        + 16) (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) :=
      static74_member16 st ⟨L.pieceStart p + (P - (r + 1)), hpos⟩
    have cw : Holds m (B + (L.pieceStart p + (P - (r + 1))))
        (code (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩)) :=
      words ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ vPiece
    obtain ⟨v, hvdef⟩ : ∃ v, L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ = v := ⟨_, rfl⟩
    rw [hvdef] at vPiece hrowX hrowY hrowH hrowG cv cw
    have cb := static74_bdIdx16 st v
    have bdLe := bdIndexSucc_le74 L v
    have vLt := v.isLt
    have cLe := codeLe v
    have preLen : ((L.pieceRows74 p g).take (P - (r + 1))).length = P - (r + 1) := by
      rw [List.length_take, lenG]
      omega
    have lens1 : ∀ x ∈ (L.pieceRows74 p g).take (P - (r + 1)), x.length ≤ (n + 1) / 2 :=
      fun x hx ↦ glen x (List.mem_of_mem_take hx)
    have rbLe : runsBefore ((L.pieceRows74 p g).take (P - (r + 1)))
        ((L.pieceRows74 p g).take (P - (r + 1))).length ≤ (P - (r + 1)) * ((n + 1) / 2) := by
      rw [runsBefore_length]
      have := pc_sum_lengths_le ((n + 1) / 2) _ lens1
      rw [preLen] at this
      exact this
    have gLen : (g v).length ≤ (n + 1) / 2 := by
      rw [← hrowG]; exact glen _ (List.getElem_mem _)
    have mulLe : (P - (r + 1) + 1) * ((n + 1) / 2) ≤ P * ((n + 1) / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    have up : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n →
        ¬ st33W n (regionBase n .leg) D (D + seg n) a → Holds m₁ a x :=
      fun a x h fa wa ↦ st_hold f1 h fa wa
    have offD : ∀ a, 165 ≤ a → a < regionBase n .leg →
        ¬ st33W n (regionBase n .leg) D (D + seg n) a := offW
    refine MemSpec.mono (st33Body_spec (n := n) (t := P - (r + 1)) (r := r) (P := P)
      (A3 := slotBase74 n 3) (A4 := slotBase74 n 4) (A8 := slotBase74 n 8)
      (lb := regionBase n .leg) (D := D) (Dhi := D + seg n) (B := B) (c := code v)
      (R := R) (F := nfFlag74 R ((L.pieceRows74 p g).take (P - (r + 1)))) (v := v)
      (rows3 := L.pieceRows74 p rX) (rows4 := L.pieceRows74 p rY) (rows8 := L.pieceRows74 p rH)
      (pre := (L.pieceRows74 p g).take (P - (r + 1))) (out := g v)
      (by omega) (by omega) hpos vLt (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (lX.of_same (f1.same fun x l r ↦ by unfold st33W; omega))
      (lY.of_same (f1.same fun x l r ↦ by unfold st33W; omega))
      (lH.of_same (f1.same fun x l r ↦ by unfold st33W; omega))
      (by omega) (by omega) (by omega) hrowX hrowY hrowH rfl (by omega)
      (by rw [hg]; exact (shape v vPiece).1)
      (by rw [hg]; exact (shape v vPiece).2) (by omega) dest1 preLen (by omega) (by omega)
      h150 h151 (up _ _ c152 (by omega) (by unfold st33W; omega))
      (up _ _ c153 (by omega) (by unfold st33W; omega))
      (up _ _ c156 (by omega) (by unfold st33W; omega)) h159
      (up _ _ c175 (by omega) (by unfold st33W; omega))
      (up _ _ c191 (by omega) (by unfold st33W; omega))
      (up _ _ cn (by omega) (by unfold st33W; omega))
      (up _ _ cS (by omega) (by unfold st33W; omega))
      (up _ _ c236 (by omega) (by unfold st33W; omega))
      (up _ _ c240 (by omega) (by unfold st33W; omega))
      (up _ _ c241 (by omega) (by unfold st33W; omega))
      (up _ _ c245 (by omega) (by unfold st33W; omega))
      (up _ _ cw (by omega) (by unfold st33W; omega))
      (up _ _ cv (by omega) (by unfold st33W; omega))
      (up _ _ cb (by omega) (by unfold st33W; omega))) ?_
    rintro k m₂ ⟨dest2, c150', c151', c159', f2, cost2⟩
    have takeEq : (L.pieceRows74 p g).take (P - r) =
        (L.pieceRows74 p g).take (P - (r + 1)) ++ [g v] := by
      rw [show P - r = P - (r + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega),
        hrowG]
    refine ⟨⟨by omega, c150', ?_, by rw [takeEq]; exact dest2, ?_, f1.trans f2⟩, ?_⟩
    · rw [show L.pieceStart p + (P - r) = L.pieceStart p + (P - (r + 1)) + 1 by omega]
      exact c151'
    · rw [takeEq, nfFlag74_snoc]
      exact c159'
    · show k ≤ step11Pc L p _ (P - (r + 1))
      simp only [step11Pc, hpos, ↓reduceDIte, hvdef]
      exact cost2
  · rintro k m' ⟨⟨-, -, -, dest', f159, f'⟩, hk⟩
    have e : (L.pieceRows74 p g).take (P - 0) = L.pieceRows74 p g := by
      rw [Nat.sub_zero]
      exact List.take_of_length_le (by rw [lenG])
    rw [e] at dest' f159
    refine ⟨?_, f159, f', ?_⟩
    · show RowListBuild74 m' D (L.pieceRows74 p g).length _
      rw [lenG]
      exact dest'
    · rw [pc_sum valid p, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hk
      show k ≤ ∑ v ∈ L.piece p, 100 * (g v).length + 406 * P + 3
      omega

@[expose] public def stitch33Writes (n a : ℕ) : Prop :=
  (128 ≤ a ∧ a < 165) ∨ (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1)) ∨
    (slotBase74 n 7 ≤ a ∧ a < slotBase74 n 7 + seg n)

public theorem stitch33_run {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (code : Fin n → ℕ) (rX rY rH : Fin n → List (ℕ × ℕ)) {R B : ℕ}
    (shape : ∀ v ∈ L.piece p, CanonicalRuns (stRow33 code rX rY rH v) ∧
      ∀ x ∈ stRow33 code rX rY rH v, x.2 ≤ R) (hR : R ≤ n) (codeLe : ∀ v, code v ≤ 3)
    (srcX : RowList74 m (slotBase74 n 3) (L.pieceRows74 p rX))
    (srcY : RowList74 m (slotBase74 n 4) (L.pieceRows74 p rY))
    (srcH : RowList74 m (slotBase74 n 8) (L.pieceRows74 p rH))
    (capX : rowListCells (L.pieceRows74 p rX) ≤ seg n)
    (capY : rowListCells (L.pieceRows74 p rY) ≤ seg n)
    (Blo : slotBase74 n 8 ≤ B) (Bfit : B + n < 2 ^ wordWidth 96 n)
    (words : ∀ i : Fin n, L.member i ∈ L.piece p → Holds m (B + i) (code (L.member i)))
    (c175 : Holds m 175 R) (c178 : Holds m 178 p) (c191 : Holds m 191 B) :
    MemSpec stitch33 m fun k m' ↦
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (stRow33 code rX rY rH)) ∧
      Static74 m' ctx L ∧ FrameOn (stitch33Writes n) m m' ∧
      k ≤ ∑ v ∈ L.piece p, 100 * (stRow33 code rX rY rH v).length +
        406 * (L.piece p).card + 150 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have e3 : slotBase74 n 3 = 16 * seg n := rfl
  have e4 : slotBase74 n 4 = 17 * seg n := rfl
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have e8 : slotBase74 n 8 = 21 * seg n := rfl
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c244 : Holds m 244 (slotBase74 n 7) := db (.slot 7)
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  set P := (L.piece p).card with hP
  set D := slotBase74 n 7 with hD
  have fX := srcX.2.1
  have fY := srcY.2.1
  have fH := srcH.2.1

  unfold stitch33 st33Setup
  refine MemSpec.bind (Q₁ := fun k₀ m₀ ↦ k₀ ≤ 124 ∧ Holds m₀ 150 P ∧
      Holds m₀ 151 (L.pieceStart p) ∧ Holds m₀ 152 (L.pieceStart p) ∧ Holds m₀ 153 P ∧
      Holds m₀ 156 D ∧ Holds m₀ 159 0 ∧ Holds m₀ 132 D ∧ Holds m₀ 133 P ∧
      FrameOn (fun a ↦ (132 ≤ a ∧ a ≤ 133) ∨ (150 ≤ a ∧ a ≤ 153) ∨ (156 ≤ a ∧ a ≤ 159)) m m₀)
    ?_ ?_
  · mstep copyWordCell_spec (src := 244) (dst := 156) c244
    refine MemSpec.mono (mgSetup_spec (n := n) (S := regionBase n .staticData) (p := p)
      (ps := L.pieceStart p) (P := P) (D := D) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
      (by vr_read cn) (by vr_read cS) (by vr_read c178) (by vr_read) (by vr_read rps)
      (by vr_read rpz)) ?_
    rintro k m' ⟨a150, a151, a152, a153, a156, a159, a132, a133, f, c⟩
    refine ⟨by omega, a150, a151, a152, a153, a156, a159, a132, a133, ?_⟩
    exact FrameOn.trans (m₂ := cellUpdate m 156 (.word (BitVec.ofNat (wordWidth 96 n) D)))
      (by vr_frame) (f.mono fun x h ↦ by omega)
  rintro k₂ m₂ ⟨cost₂, a150, a151, a152, a153, a156, a159, a132, a133, f₂⟩

  refine MemSpec.bind (rowListInit_spec (C := 128) (b := D) (k := P) (by omega) (by omega)
    a132 a133) ?_
  rintro k₃ m₃ ⟨init₃, -, -, -, keep₃, same₃, rfl⟩
  have f₃ := st_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (D ≤ x ∧ x < D + 1)) keep₃
    same₃ fun x h ↦ by omega
  have F : FrameOn (fun x ↦ (128 ≤ x ∧ x < 160) ∨ (D ≤ x ∧ x < D + 1)) m m₃ :=
    (f₂.mono fun x h ↦ by omega).trans (f₃.mono fun x h ↦ by omega)
  have st₃ := pc_static st F fun a h ↦ by omega
  have up3 : ∀ a x, Holds m₂ a x → 140 ≤ a → a < 176 → Holds m₃ a x :=
    fun a x h l r ↦ st_hold f₃ h (by omega) (by omega)
  have g : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → ¬ ((128 ≤ a ∧ a < 160) ∨
      (D ≤ a ∧ a < D + 1)) → Holds m₃ a x := fun a x h fa wa ↦ st_hold F h fa wa

  refine MemSpec.mono (st33Loop_spec st₃ p code rX rY rH shape hR codeLe
    (srcX.of_same (F.same fun x l r ↦ by omega))
    (srcY.of_same (F.same fun x l r ↦ by omega))
    (srcH.of_same (F.same fun x l r ↦ by omega)) capX capY Blo Bfit
    (fun i hi ↦ g _ _ (words i hi) (by have := i.isLt; omega) (by have := i.isLt; omega))
    (up3 _ _ a150 (by omega) (by omega)) (up3 _ _ a151 (by omega) (by omega))
    (up3 _ _ a152 (by omega) (by omega)) (up3 _ _ a153 (by omega) (by omega))
    (up3 _ _ a156 (by omega) (by omega)) (up3 _ _ a159 (by omega) (by omega))
    (g _ _ c175 (by omega) (by omega)) (g _ _ c191 (by omega) (by omega)) init₃) ?_
  rintro k m' ⟨rows, -, f', cost⟩
  refine ⟨rows, pc_static st₃ f' fun a h ↦ by unfold st33W at h; omega,
    (F.mono fun x h ↦ ?_).trans (f'.mono fun x h ↦ ?_), by omega⟩
  · unfold stitch33Writes; omega
  · unfold st33W at h; unfold stitch33Writes; omega

end Loop

section Semantic

variable {n : ℕ}

@[expose] public noncomputable def stitchRow33 (ctx : Section74Context n) (L : StaticData74 n)
    (j t : ℕ) (p : Fin L.count) (rX rY rH : Fin n → List (ℕ × ℕ)) (v : Fin n) :
    List (ℕ × ℕ) :=
  match route33 ctx L j t p v with
  | .zero => []
  | .x => rX v
  | .y => rY v
  | .h => rH v

public theorem stRow33_route (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ)
    (p : Fin L.count) (rX rY rH : Fin n → List (ℕ × ℕ)) {v : Fin n}
    (h0 : route33 ctx L j t p v = .zero → rX v = []) :
    stRow33 (fun v ↦ routeCode33 (route33 ctx L j t p v)) rX rY rH v =
      stitchRow33 ctx L j t p rX rY rH v := by
  unfold stRow33 stitchRow33 stSrc33
  cases hr : route33 ctx L j t p v with
  | zero => simp only [hr, routeCode33]; simp [h0 hr]
  | x => simp only [hr, routeCode33]; simp
  | y => simp only [hr, routeCode33]; simp
  | h => simp only [hr, routeCode33]; simp

public theorem pieceRows74_congr {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (valid : L.Valid point Δ) (p : Fin L.count) {f g : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ L.piece p, f v = g v) : L.pieceRows74 p f = L.pieceRows74 p g := by
  unfold StaticData74.pieceRows74
  refine List.map_congr_left fun i hi ↦ ?_
  rw [List.mem_range] at hi
  split_ifs with hh
  · exact h _ ((L.mem_piece).mpr ((valid.member_pieceOf_eq_iff p ⟨L.pieceStart p + i, hh⟩).mpr
      ⟨by show L.pieceStart p ≤ L.pieceStart p + i; omega,
        by show L.pieceStart p + i < L.pieceStart p + (L.piece p).card; omega⟩))
  · rfl

variable (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ) (p : Fin L.count)

public theorem stitchRow33_ok {ord : Fin n ≃ Fin n} {rX rY rH : Fin n → List (ℕ × ℕ)}
    (hX : ∀ v ∈ routeSet33 ctx L j t p .x, RunsOk31 ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative (t - 1)) v) (rX v))
    (hY : ∀ v ∈ routeSet33 ctx L j t p .y, RunsOk31 ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed t) v) (rY v))
    (hH : ∀ v ∈ routeSet33 ctx L j t p .h, RunsOk31 ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative t) v) (rH v)) :
    (∀ v ∈ L.piece p \ L.bd, RunsOk31 ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative t) v) (stitchRow33 ctx L j t p rX rY rH v)) ∧
    ∀ v ∈ L.piece p ∩ L.bd, stitchRow33 ctx L j t p rX rY rH v = [] := by
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Finset.mem_sdiff] at hv
    obtain ⟨hvP, hvb⟩ := hv
    have mem : ∀ c, route33 ctx L j t p v = c → v ∈ routeSet33 ctx L j t p c := fun c hc ↦
      (mem_routeSet33 ctx L j t p).mpr ⟨hvP, hvb, hc⟩
    unfold stitchRow33
    cases hr : route33 ctx L j t p v with
    | zero =>
      obtain ⟨ha, hb⟩ := ((route33_eq_iff ctx L j t p hvb).1).mp hr
      rw [route33_union_clip_eq ctx L j t p v, ha, hb, Set.union_empty]
      exact BeyondImp033Q5.runsOk33_empty ord _
    | x =>
      rw [← route33_X_clip_eq ctx L j t p hr]
      exact hX v (mem _ hr)
    | y =>
      rw [← route33_Y_clip_eq ctx L j t p hr]
      exact hY v (mem _ hr)
    | h => exact hH v (mem _ hr)
  · rw [Finset.mem_inter] at hv
    have hr : route33 ctx L j t p v = .zero := by
      unfold route33
      rw [ite_eq_left hv.2]
    unfold stitchRow33
    rw [hr]

public theorem stitch33_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {ord : Fin n ≃ Fin n} {rX rY rH : Fin n → List (ℕ × ℕ)} {B : ℕ}
    (hX : ∀ v ∈ routeSet33 ctx L j t p .x, RunsOk31 ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative (t - 1)) v) (rX v))
    (hY : ∀ v ∈ routeSet33 ctx L j t p .y, RunsOk31 ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed t) v) (rY v))
    (hH : ∀ v ∈ routeSet33 ctx L j t p .h, RunsOk31 ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative t) v) (rH v))
    (offX : ∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j t p .x → rX v = [])
    (offY : ∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j t p .y → rY v = [])
    (lX : RowList74 m (slotBase74 n 3) (L.pieceRows74 p rX))
    (lY : RowList74 m (slotBase74 n 4) (L.pieceRows74 p rY))
    (lH : RowList74 m (slotBase74 n 8) (L.pieceRows74 p rH))
    (words : RouteWords33 ctx L j t p B m) (c175 : Holds m 175 (pieceGround74 ctx L p).card)
    (c178 : Holds m ctl74Piece p) (c191 : Holds m ctl33SelBase B) (b1 : segBase n 28 ≤ B)
    (b2 : B + n ≤ segBase n 29) :
    MemSpec stitch33 m fun k m' ↦
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p (stitchRow33 ctx L j t p rX rY rH)) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 ord (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative t) v) (stitchRow33 ctx L j t p rX rY rH v)) ∧
      (∀ v ∈ L.piece p ∩ L.bd, stitchRow33 ctx L j t p rX rY rH v = []) ∧
      Static74 m' ctx L ∧ FrameOn (stitch33Writes n) m m' ∧
      k ≤ 100 * ∑ v ∈ L.piece p \ L.bd, (stitchRow33 ctx L j t p rX rY rH v).length +
        406 * (L.piece p).card + 150 := by
  obtain ⟨s28, s29, sl, big29⟩ := seg28_facts n
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e8 : slotBase74 n 8 = 21 * seg n := rfl
  have sq : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have sq2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have valid := st.valid
  have hR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  obtain ⟨okI, okB⟩ := stitchRow33_ok ctx L j t p hX hY hH
  set code : Fin n → ℕ := fun v ↦ routeCode33 (route33 ctx L j t p v) with hcode
  set S := stitchRow33 ctx L j t p rX rY rH with hS
  have h0 : ∀ v ∈ L.piece p, route33 ctx L j t p v = .zero → rX v = [] := fun v hv hr ↦
    offX v hv fun hm ↦ by
      have := ((mem_routeSet33 ctx L j t p).mp hm).2.2
      rw [hr] at this
      exact absurd this (by decide)
  have eqR : ∀ v ∈ L.piece p, stRow33 code rX rY rH v = S v := fun v hv ↦
    stRow33_route ctx L j t p rX rY rH (h0 v hv)
  have shapeS : ∀ v ∈ L.piece p, CanonicalRuns (S v) ∧
      ∀ x ∈ S v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [okB v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨⟨by simp, by simp⟩, by simp⟩
    · obtain ⟨c, s, -⟩ := okI v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨c, s⟩
  have shape : ∀ v ∈ L.piece p, CanonicalRuns (stRow33 code rX rY rH v) ∧
      ∀ x ∈ stRow33 code rX rY rH v, x.2 ≤ (pieceGround74 ctx L p).card := fun v hv ↦ by
    rw [eqR v hv]; exact shapeS v hv
  have codeLe : ∀ v, code v ≤ 3 := fun v ↦ routeCode33_le _
  have cap : ∀ {f : Fin n → List (ℕ × ℕ)} {c : RouteClass33},
      (∀ v ∈ routeSet33 ctx L j t p c, CanonicalRuns (f v) ∧
        ∀ x ∈ f v, x.2 ≤ (pieceGround74 ctx L p).card) →
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j t p c → f v = []) →
      rowListCells (L.pieceRows74 p f) ≤ seg n := by
    intro f c hc hoff
    have h := rowListCells_le_slot (n := n) (rows := L.pieceRows74 p f)
      (by rw [StaticData74.pieceRows74_length]; exact (Finset.card_le_univ _).trans (by simp))
      (pieceRows74_forall valid p f ⟨⟨by simp, by simp⟩, by simp⟩ fun v hv ↦ by
        by_cases hm : v ∈ routeSet33 ctx L j t p c
        · obtain ⟨c1, c2⟩ := hc v hm
          exact ⟨c1, fun x hx ↦ (c2 x hx).trans hR⟩
        · rw [hoff v hv hm]
          exact ⟨⟨by simp, by simp⟩, by simp⟩)
    omega
  have capX := cap (f := rX) (c := .x) (fun v hv ↦ ⟨(hX v hv).1, (hX v hv).2.1⟩) offX
  have capY := cap (f := rY) (c := .y) (fun v hv ↦ ⟨(hY v hv).1, (hY v hv).2.1⟩) offY
  refine MemSpec.mono (stitch33_run st p code rX rY rH shape hR codeLe lX lY lH capX capY
    (by omega) (by omega) words c175 c178 c191) ?_
  rintro k m' ⟨rows, st', F, cost⟩
  rw [pieceRows74_congr valid p eqR] at rows
  have sumEq : ∑ v ∈ L.piece p, 100 * (stRow33 code rX rY rH v).length =
      100 * ∑ v ∈ L.piece p \ L.bd, (S v).length := by
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun v hv ↦ by rw [eqR v hv]]
    congr 1
    refine (Finset.sum_subset Finset.sdiff_subset fun v hv hn ↦ ?_).symm
    have hb : v ∈ L.bd := by
      by_contra hb
      exact hn (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
    rw [okB v (Finset.mem_inter.mpr ⟨hv, hb⟩), List.length_nil]
  exact ⟨rows, okI, okB, st', F, by omega⟩

public theorem stitch33Writes_type33 {a : ℕ} (h : stitch33Writes n a) : type33Writes n a := by
  obtain ⟨eL, -, -, -, -, -, -, -, -, -, -⟩ := pc_lay n
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have eP : regionBase n .piece = 11 * seg n := rfl
  have e27 : segBase n 27 = 27 * seg n := rfl
  have low := low_le_seg n
  unfold stitch33Writes at h
  refine Or.inl ?_
  unfold type31Writes
  omega

public theorem stitch33_type33 {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (r : Type33Run n) (ht : 0 < (t : ℕ))
    (oX : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
      RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (r.oX v))
    (oY : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
      RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (r.oY v))
    (oHU : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (r.oHU v))
    (route_off : 0 < (t : ℕ) → ∀ v ∈ L.piece p,
      (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .x → r.oX v = []) ∧
      (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .y → r.oY v = []) ∧
      (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → r.oHA v = [] ∧ r.oHB v = [] ∧ r.oHU v = []))
    (lX : RowList74 m (slotBase74 n 3) (L.pieceRows74 p r.oX))
    (lY : RowList74 m (slotBase74 n 4) (L.pieceRows74 p r.oY))
    (lH : RowList74 m (slotBase74 n 8) (L.pieceRows74 p r.oHU))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (c175 : Holds m 175 (pieceGround74 ctx L p).card) (c178 : Holds m ctl74Piece p)
    (c191 : Holds m ctl33SelBase (lay33Route n)) :
    MemSpec stitch33 m fun k m' ↦
      RowList74 m' (slotBase74 n 7)
        (L.pieceRows74 p (stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU)) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v)
        (stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU v)) ∧
      (∀ v ∈ L.piece p ∩ L.bd, stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU v = []) ∧
      Static74 m' ctx L ∧ FrameOn (type33Writes n) m m' ∧
      k ≤ 100 * ∑ v ∈ L.piece p \ L.bd,
          (stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU v).length +
        406 * (L.piece p).card + 150 := by
  have eR : lay33Route n = 28 * seg n + 3 * n + 64 := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  refine MemSpec.mono (stitch33_spec ctx L j ((t : ℕ) + 1) p st (oX ht) (oY ht) (oHU ht)
    (fun v hv h ↦ (route_off ht v hv).1 h) (fun v hv h ↦ (route_off ht v hv).2.1 h) lX lY lH
    words c175 c178 c191 (by omega) (by omega)) ?_
  rintro k m' ⟨rows, okI, okB, st', F, cost⟩
  exact ⟨rows, okI, okB, st', F.mono fun a h ↦ stitch33Writes_type33 h, cost⟩

end Semantic

end BeyondImp033Stitch

#print axioms BeyondImp033Stitch.st33Sel_spec
#print axioms BeyondImp033Stitch.st33Tail_spec
#print axioms BeyondImp033Stitch.st33Body_spec
#print axioms BeyondImp033Stitch.pieceRows74_forall
#print axioms BeyondImp033Stitch.st33Loop_spec
#print axioms BeyondImp033Stitch.stitch33_run
#print axioms BeyondImp033Stitch.stRow33_route
#print axioms BeyondImp033Stitch.pieceRows74_congr
#print axioms BeyondImp033Stitch.stitchRow33_ok
#print axioms BeyondImp033Stitch.stitch33_spec
#print axioms BeyondImp033Stitch.stitch33Writes_type33
#print axioms BeyondImp033Stitch.stitch33_type33
