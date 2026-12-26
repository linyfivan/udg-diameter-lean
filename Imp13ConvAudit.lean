module

public import Imp12ConvDriverAudit
public import Imp13ConvGlueAudit
public import Imp13RoundSpecAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

@[expose] public def cwLay (n s ℓ f N N' M q LA MA : ℕ) : CvLay :=
  let H := Nat.clog 2 M
  let K := (q + 1) * 2 ^ H
  let cap := 3 * (M * (N + 2))
  let L0 := 33 * s
  let HA := L0 + (K + K)
  let LO := HA + (K + 1)
  let ta := LO + (K + 1)
  let tb := ta + (K + 3)
  let tout := tb + (K + 2)
  let LT := tout + (K + K + K)
  let EB := 34 * s
  let a4 := EB + (cap + 1)
  let b4 := a4 + (cap + 3)
  let out4 := b4 + (cap + 2)
  let OB4 := out4 + (cap + cap + cap)
  let X5 := OB4 + (cap + 1)
  let LT' := X5 + cap
  let EB6 := 35 * s
  let a8 := EB6 + (cap + cap + cap + 1)
  let b8 := a8 + (cap + 3)
  let out8 := b8 + (cap + 2)
  let OB8 := out8 + (cap + cap + cap)
  let HD := 36 * s
  let P := 32 * s
  let CBl := P + n
  let Tb := 31 * s + 73 * (2 * n + 1)
  { n := n, N := N, N' := N', M := M, q := q, H := H, R := 8 * ℓ + 8, z := n, cap := cap,
    LA := LA, MA := MA, RB := 31 * s + f * (2 * n + 1), Tb := Tb, SD := Tb + q * M, P := P,
    CBl := CBl, CBm := CBl + (n + 1), L0 := L0, HA := HA, LO := LO, ta := ta, tb := tb,
    tout := tout, LT := LT, SB := LT + (H + 1), EB := EB, a4 := a4, b4 := b4, out4 := out4,
    OB4 := OB4, X5 := X5, LT' := LT', SB' := LT' + (H + 1), EB6 := EB6, a8 := a8, b8 := b8,
    out8 := out8, OB8 := OB8, HD := HD, OR := HD + (M + M) }

private theorem cw_eval_add {w a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

private theorem cw_eval_eq0 {w a : ℕ} (ha : a < 2 ^ w) (one : 1 < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w 0)) =
      some (.word (BitVec.ofNat w (if a = 0 then 1 else 0))) := by
  rw [evalWordBinary_eq_ofNat ha (by omega)]
  by_cases h : a = 0
  · subst h; simp [bitWord]
  · simp [bitWord, h]

private theorem cw_clogCell {w dst src N v : ℕ} {m : Mem w} (width : 1 < w) (pos : 0 < N)
    (fit : N < 2 ^ w) (cell : m (BitVec.ofNat w src) = some (.word (BitVec.ofNat w N)))
    (e : Nat.clog 2 N = v) (srcFits : src < 2 ^ w) (dstFits : dst < 2 ^ w) :
    MemSpec (clogCell dst src) m
      (Writes (4 * v + 8) (cellUpdate m dst (.word (BitVec.ofNat w v)))) := by
  subst e
  exact clogCell_spec width pos fit cell srcFits dstFits

private theorem cw_clog_flag (M : ℕ) : Nat.clog 2 (M + if M = 0 then 1 else 0) = Nat.clog 2 M := by
  by_cases h : M = 0
  · subst h; simp
  · simp [h]

local macro "cw_read" : tactic => `(tactic| first
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero,
        one_mul]) <;>
      first | rfl | assumption)
  | assumption)

public theorem cwHolds {w a v : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a v) (ha : ¬ W a) (fa : a < 2 ^ w) : Holds m' a v :=
  (f a fa ha).trans h

@[expose] public def cwBlock1 (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 1))
  (.seq (wordOpCells .eq (C + 2) C (C + 1))
  (.seq (wordOpCells .add (C + 3) C (C + 2))
  (.seq (clogCell (C + 64) (C + 3))
  (.seq (copyWordCell (C + 64) (C + 81))
  (.seq (copyWordCell (C + 64) (C + 147))
  (.seq (addConstCell (C + 86) (C + 64) 1)
  (.seq (copyWordCell (C + 86) (C + 152))
  (.seq (storeConstCell 1 (C + 1))
  (.seq (wordOpCells .shiftLeft (C + 58) (C + 1) (C + 64))
  (.seq (addConstCell (C + 2) (C + 20) 1)
  (.seq (mulCells (C + 52) (C + 2) (C + 58))
  (.seq (copyWordCell (C + 52) (C + 89))
  (.seq (copyWordCell (C + 52) (C + 155))
  (.seq (addConstCell (C + 31) (C + 52) 2)
  (.seq (mulCells (C + 55) (C + 20) C)
  (.seq (copyWordCell C (C + 57))
  (.seq (copyWordCell C (C + 90))
  (.seq (copyWordCell C (C + 195))
  (.seq (copyWordCell (C + 8) (C + 21))
  (.seq (copyWordCell (C + 8) (C + 162))
  (.seq (copyWordCell (C + 8) (C + 207))
  (.seq (copyWordCell (C + 9) (C + 22))
  (.seq (copyWordCell (C + 9) (C + 208))
  (.seq (copyWordCell (C + 20) (C + 27))
  (.seq (copyWordCell (C + 20) (C + 82))
  (copyWordCell (C + 20) (C + 148)))))))))))))))))))))))))))

@[expose] public def cwW1 (C i : ℕ) : Prop :=
  i = C + 1 ∨ i = C + 2 ∨ i = C + 3 ∨ i = C + 64 ∨ i = C + 81 ∨ i = C + 147 ∨ i = C + 86 ∨
    i = C + 152 ∨ i = C + 58 ∨ i = C + 52 ∨ i = C + 89 ∨ i = C + 155 ∨ i = C + 31 ∨
    i = C + 55 ∨ i = C + 57 ∨ i = C + 90 ∨ i = C + 195 ∨ i = C + 21 ∨ i = C + 162 ∨
    i = C + 207 ∨ i = C + 22 ∨ i = C + 208 ∨ i = C + 27 ∨ i = C + 82 ∨ i = C + 148

public theorem cwBlock1_spec {w C M N' MA q : ℕ} {m : Mem w} (hC : 196 ≤ C)
    (fit : C + 213 < 2 ^ w) (width : 1 < w) (Mfit : M + 1 < 2 ^ w) (Hw : Nat.clog 2 M < w)
    (Hp : 2 ^ Nat.clog 2 M < 2 ^ w)
    (cM : Holds m C M) (cN' : Holds m (C + 8) N') (cMA : Holds m (C + 9) MA)
    (cq : Holds m (C + 20) q) :
    MemSpec (cwBlock1 C) m fun k m' ↦
      (Holds m' (C + 64) (Nat.clog 2 M) ∧ Holds m' (C + 81) (Nat.clog 2 M) ∧
        Holds m' (C + 147) (Nat.clog 2 M) ∧ Holds m' (C + 86) (Nat.clog 2 M + 1) ∧
        Holds m' (C + 152) (Nat.clog 2 M + 1) ∧ Holds m' (C + 58) (2 ^ Nat.clog 2 M) ∧
        Holds m' (C + 52) ((q + 1) * 2 ^ Nat.clog 2 M) ∧
        Holds m' (C + 89) ((q + 1) * 2 ^ Nat.clog 2 M) ∧
        Holds m' (C + 155) ((q + 1) * 2 ^ Nat.clog 2 M) ∧
        Holds m' (C + 31) ((q + 1) * 2 ^ Nat.clog 2 M + 2) ∧ Holds m' (C + 55) (q * M) ∧
        Holds m' (C + 57) M ∧ Holds m' (C + 90) M ∧ Holds m' (C + 195) M ∧
        Holds m' (C + 21) N' ∧ Holds m' (C + 162) N' ∧ Holds m' (C + 207) N' ∧
        Holds m' (C + 22) MA ∧ Holds m' (C + 208) MA ∧ Holds m' (C + 27) q ∧
        Holds m' (C + 82) q ∧ Holds m' (C + 148) q) ∧
      FrameOn (cwW1 C) m m' ∧ k = 4 * Nat.clog 2 M + 131 := by
  have posM : 0 < M + if M = 0 then 1 else 0 := by split_ifs <;> omega
  have fitM : (M + if M = 0 then 1 else 0) < 2 ^ w := by split_ifs <;> omega
  simp only [Holds] at cM cN' cMA cq
  unfold cwBlock1
  mstep storeConstCell_spec
  mstep wordOpCells_spec (by cw_read) (by cw_read) (cw_eval_eq0 (by omega) (by omega))
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep cw_clogCell width posM fitM (by cw_read) (cw_clog_flag M) (by omega) (by omega)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep storeConstCell_spec
  mstep wordOpCells_spec (by cw_read) (by cw_read) (eval_shiftLeft_one Hw Hp (by omega))
  mstep addConstCell_spec (by cw_read)
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mlast copyWordCell_spec (by cw_read)
  refine ⟨⟨by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read⟩, ?_, by omega⟩
  intro i hi hW
  unfold cwW1 at hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def cwBlock2 (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 10))
  (.seq (storeConstCell 0 (C + 54))
  (.seq (storeConstCell 0 (C + 69))
  (.seq (storeConstCell 0 (C + 100))
  (.seq (storeConstCell 0 (C + 135))
  (.seq (storeConstCell 0 (C + 170))
  (.seq (addConstCell (C + 84) (C + 14) 1)
  (.seq (addConstCell (C + 68) (C + 14) 2)
  (.seq (copyWordCell (C + 68) (C + 92))
  (.seq (copyWordCell (C + 68) (C + 158))
  (.seq (addConstCell (C + 150) (C + 8) 1)
  (.seq (addConstCell (C + 134) (C + 8) 2)
  (.seq (copyWordCell (C + 134) (C + 159))
  (.seq (copyWordCell (C + 134) (C + 198))
  (.seq (storeConstCell 8 (C + 3))
  (.seq (mulCells (C + 4) (C + 3) 194)
  (.seq (addConstCell (C + 32) (C + 4) 8)
  (.seq (copyWordCell (C + 32) (C + 103))
  (.seq (copyWordCell (C + 32) (C + 173))
  (.seq (copyWordCell 193 (C + 209))
  (copyWordCell (C + 15) (C + 160)))))))))))))))))))))

@[expose] public def cwW2 (C i : ℕ) : Prop :=
  i = C + 10 ∨ i = C + 54 ∨ i = C + 69 ∨ i = C + 100 ∨ i = C + 135 ∨ i = C + 170 ∨ i = C + 84 ∨
    i = C + 68 ∨ i = C + 92 ∨ i = C + 158 ∨ i = C + 150 ∨ i = C + 134 ∨ i = C + 159 ∨
    i = C + 198 ∨ i = C + 3 ∨ i = C + 4 ∨ i = C + 32 ∨ i = C + 103 ∨ i = C + 173 ∨
    i = C + 209 ∨ i = C + 160

public theorem cwBlock2_spec {w C n ℓ N N' LA : ℕ} {m : Mem w} (hC : 196 ≤ C)
    (fit : C + 213 < 2 ^ w) (cN : Holds m (C + 14) N) (cN' : Holds m (C + 8) N')
    (cLA : Holds m (C + 15) LA) (cn : Holds m 193 n) (cℓ : Holds m 194 ℓ) :
    MemSpec (cwBlock2 C) m fun k m' ↦
      (Holds m' (C + 10) 0 ∧ Holds m' (C + 54) 0 ∧ Holds m' (C + 69) 0 ∧ Holds m' (C + 100) 0 ∧
        Holds m' (C + 135) 0 ∧ Holds m' (C + 170) 0 ∧ Holds m' (C + 84) (N + 1) ∧
        Holds m' (C + 68) (N + 2) ∧ Holds m' (C + 92) (N + 2) ∧ Holds m' (C + 158) (N + 2) ∧
        Holds m' (C + 150) (N' + 1) ∧ Holds m' (C + 134) (N' + 2) ∧
        Holds m' (C + 159) (N' + 2) ∧ Holds m' (C + 198) (N' + 2) ∧
        Holds m' (C + 32) (8 * ℓ + 8) ∧ Holds m' (C + 103) (8 * ℓ + 8) ∧
        Holds m' (C + 173) (8 * ℓ + 8) ∧ Holds m' (C + 209) n ∧ Holds m' (C + 160) LA) ∧
      FrameOn (cwW2 C) m m' ∧ k = 90 := by
  simp only [Holds] at cN cN' cLA cn cℓ
  unfold cwBlock2
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep addConstCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mlast copyWordCell_spec (by cw_read)
  refine ⟨⟨by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read, by cw_read, by cw_read⟩, ?_, by omega⟩
  intro i hi hW
  unfold cwW2 at hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def cwBlock3 (C : ℕ) : Stmt :=
  .seq (storeConstCell 2 (C + 3))
  (.seq (mulCells (C + 4) (C + 3) 193)
  (.seq (addConstCell (C + 4) (C + 4) 1)
  (.seq (mulCells (C + 5) 189 (C + 4))
  (.seq (storeConstCell 31 (C + 3))
  (.seq (mulCells (C + 6) (C + 3) 195)
  (.seq (wordOpCells .add (C + 17) (C + 6) (C + 5))
  (.seq (copyWordCell (C + 17) (C + 24))
  (.seq (storeConstCell 73 (C + 3))
  (.seq (mulCells (C + 5) (C + 3) (C + 4))
  (.seq (wordOpCells .add (C + 56) (C + 6) (C + 5))
  (.seq (wordOpCells .add (C + 91) (C + 56) (C + 55))
  (.seq (storeConstCell 32 (C + 3))
  (.seq (mulCells (C + 13) (C + 3) 195)
  (.seq (copyWordCell (C + 13) (C + 161))
  (.seq (copyWordCell (C + 13) (C + 212))
  (.seq (wordOpCells .add (C + 16) (C + 13) 193)
  (.seq (copyWordCell (C + 16) (C + 85))
  (.seq (addConstCell (C + 5) 193 1)
  (.seq (wordOpCells .add (C + 23) (C + 16) (C + 5))
  (.seq (copyWordCell (C + 23) (C + 151))
  (.seq (storeConstCell 33 (C + 3))
  (.seq (mulCells (C + 53) (C + 3) 195)
  (.seq (copyWordCell (C + 53) (C + 59))
  (.seq (copyWordCell (C + 53) (C + 88))
  (copyWordCell (C + 53) (C + 154))))))))))))))))))))))))))

@[expose] public def cwW3 (C i : ℕ) : Prop :=
  i = C + 3 ∨ i = C + 4 ∨ i = C + 5 ∨ i = C + 6 ∨ i = C + 17 ∨ i = C + 24 ∨ i = C + 56 ∨
    i = C + 91 ∨ i = C + 13 ∨ i = C + 161 ∨ i = C + 212 ∨ i = C + 16 ∨ i = C + 85 ∨
    i = C + 23 ∨ i = C + 151 ∨ i = C + 53 ∨ i = C + 59 ∨ i = C + 88 ∨ i = C + 154

public theorem cwBlock3_spec {w C n s f qM : ℕ} {m : Mem w} (hC : 196 ≤ C)
    (fit : C + 213 < 2 ^ w) (cf : Holds m 189 f) (cn : Holds m 193 n) (cs : Holds m 195 s)
    (cqM : Holds m (C + 55) qM) :
    MemSpec (cwBlock3 C) m fun k m' ↦
      (Holds m' (C + 17) (31 * s + f * (2 * n + 1)) ∧
        Holds m' (C + 24) (31 * s + f * (2 * n + 1)) ∧
        Holds m' (C + 56) (31 * s + 73 * (2 * n + 1)) ∧
        Holds m' (C + 91) (31 * s + 73 * (2 * n + 1) + qM) ∧
        Holds m' (C + 13) (32 * s) ∧ Holds m' (C + 161) (32 * s) ∧ Holds m' (C + 212) (32 * s) ∧
        Holds m' (C + 16) (32 * s + n) ∧ Holds m' (C + 85) (32 * s + n) ∧
        Holds m' (C + 23) (32 * s + n + (n + 1)) ∧ Holds m' (C + 151) (32 * s + n + (n + 1)) ∧
        Holds m' (C + 53) (33 * s) ∧ Holds m' (C + 59) (33 * s) ∧ Holds m' (C + 88) (33 * s) ∧
        Holds m' (C + 154) (33 * s)) ∧
      FrameOn (cwW3 C) m m' ∧ k = 136 := by
  simp only [Holds] at cf cn cs cqM
  unfold cwBlock3
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mlast copyWordCell_spec (by cw_read)
  refine ⟨⟨by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read⟩, ?_, by omega⟩
  intro i hi hW
  unfold cwW3 at hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def cwBlock4 (C : ℕ) : Stmt :=
  .seq (wordOpCells .add (C + 4) (C + 52) (C + 52))
  (.seq (wordOpCells .add (C + 33) (C + 53) (C + 4))
  (.seq (addConstCell (C + 5) (C + 52) 1)
  (.seq (wordOpCells .add (C + 34) (C + 33) (C + 5))
  (.seq (wordOpCells .add (C + 35) (C + 34) (C + 5))
  (.seq (addConstCell (C + 6) (C + 52) 3)
  (.seq (wordOpCells .add (C + 36) (C + 35) (C + 6))
  (.seq (wordOpCells .add (C + 37) (C + 36) (C + 31))
  (.seq (wordOpCells .add (C + 7) (C + 4) (C + 52))
  (.seq (wordOpCells .add (C + 67) (C + 37) (C + 7))
  (.seq (copyWordCell (C + 67) (C + 87))
  (.seq (wordOpCells .add (C + 66) (C + 67) (C + 86))
  (.seq (storeConstCell 34 (C + 3))
  (.seq (mulCells (C + 70) (C + 3) 195)
  (.seq (copyWordCell (C + 70) (C + 101))
  (copyWordCell (C + 70) (C + 102))))))))))))))))

@[expose] public def cwW4 (C i : ℕ) : Prop :=
  i = C + 4 ∨ i = C + 33 ∨ i = C + 5 ∨ i = C + 34 ∨ i = C + 35 ∨ i = C + 6 ∨ i = C + 36 ∨
    i = C + 37 ∨ i = C + 7 ∨ i = C + 67 ∨ i = C + 87 ∨ i = C + 66 ∨ i = C + 3 ∨ i = C + 70 ∨
    i = C + 101 ∨ i = C + 102

public theorem cwBlock4_spec {w C s K L0 H1 : ℕ} {m : Mem w} (hC : 196 ≤ C)
    (fit : C + 213 < 2 ^ w) (cs : Holds m 195 s) (cK : Holds m (C + 52) K)
    (cK2 : Holds m (C + 31) (K + 2)) (cL0 : Holds m (C + 53) L0) (cH1 : Holds m (C + 86) H1) :
    MemSpec (cwBlock4 C) m fun k m' ↦
      (Holds m' (C + 33) (L0 + (K + K)) ∧ Holds m' (C + 34) (L0 + (K + K) + (K + 1)) ∧
        Holds m' (C + 35) (L0 + (K + K) + (K + 1) + (K + 1)) ∧
        Holds m' (C + 36) (L0 + (K + K) + (K + 1) + (K + 1) + (K + 3)) ∧
        Holds m' (C + 37) (L0 + (K + K) + (K + 1) + (K + 1) + (K + 3) + (K + 2)) ∧
        Holds m' (C + 67) (L0 + (K + K) + (K + 1) + (K + 1) + (K + 3) + (K + 2) + (K + K + K)) ∧
        Holds m' (C + 87) (L0 + (K + K) + (K + 1) + (K + 1) + (K + 3) + (K + 2) + (K + K + K)) ∧
        Holds m' (C + 66)
          (L0 + (K + K) + (K + 1) + (K + 1) + (K + 3) + (K + 2) + (K + K + K) + H1) ∧
        Holds m' (C + 70) (34 * s) ∧ Holds m' (C + 101) (34 * s) ∧
        Holds m' (C + 102) (34 * s)) ∧
      FrameOn (cwW4 C) m m' ∧ k = 97 := by
  simp only [Holds] at cs cK cK2 cL0 cH1
  unfold cwBlock4
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep addConstCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep addConstCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mlast copyWordCell_spec (by cw_read)
  refine ⟨⟨by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read, by cw_read⟩, ?_, by omega⟩
  intro i hi hW
  unfold cwW4 at hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def cwBlock5 (C : ℕ) : Stmt :=
  .seq (mulCells (C + 4) C (C + 68))
  (.seq (storeConstCell 3 (C + 3))
  (.seq (mulCells (C + 5) (C + 3) (C + 4))
  (.seq (addConstCell (C + 6) (C + 5) 1)
  (.seq (wordOpCells .add (C + 7) (C + 5) (C + 5))
  (.seq (wordOpCells .add (C + 7) (C + 7) (C + 5))
  (.seq (addConstCell (C + 11) (C + 5) 3)
  (.seq (addConstCell (C + 12) (C + 5) 2)
  (.seq (wordOpCells .add (C + 104) (C + 70) (C + 6))
  (.seq (wordOpCells .add (C + 105) (C + 104) (C + 11))
  (.seq (wordOpCells .add (C + 106) (C + 105) (C + 12))
  (.seq (wordOpCells .add (C + 115) (C + 106) (C + 7))
  (.seq (copyWordCell (C + 115) (C + 126))
  (.seq (wordOpCells .add (C + 127) (C + 115) (C + 6))
  (.seq (copyWordCell (C + 127) (C + 157))
  (.seq (wordOpCells .add (C + 133) (C + 127) (C + 5))
  (.seq (copyWordCell (C + 133) (C + 153))
  (wordOpCells .add (C + 132) (C + 133) (C + 86))))))))))))))))))

@[expose] public def cwW5 (C i : ℕ) : Prop :=
  i = C + 4 ∨ i = C + 3 ∨ i = C + 5 ∨ i = C + 6 ∨ i = C + 7 ∨ i = C + 11 ∨ i = C + 12 ∨
    i = C + 104 ∨ i = C + 105 ∨ i = C + 106 ∨ i = C + 115 ∨ i = C + 126 ∨ i = C + 127 ∨
    i = C + 157 ∨ i = C + 133 ∨ i = C + 153 ∨ i = C + 132

public theorem cwBlock5_spec {w C M N2 EB H1 : ℕ} {m : Mem w} (hC : 196 ≤ C)
    (fit : C + 213 < 2 ^ w) (cM : Holds m C M) (cN2 : Holds m (C + 68) N2)
    (cEB : Holds m (C + 70) EB) (cH1 : Holds m (C + 86) H1) :
    MemSpec (cwBlock5 C) m fun k m' ↦
      (Holds m' (C + 5) (3 * (M * N2)) ∧ Holds m' (C + 6) (3 * (M * N2) + 1) ∧
        Holds m' (C + 7) (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2)) ∧
        Holds m' (C + 11) (3 * (M * N2) + 3) ∧ Holds m' (C + 12) (3 * (M * N2) + 2) ∧
        Holds m' (C + 104) (EB + (3 * (M * N2) + 1)) ∧
        Holds m' (C + 105) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3)) ∧
        Holds m' (C + 106) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2)) ∧
        Holds m' (C + 115) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2) +
          (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2))) ∧
        Holds m' (C + 126) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2) +
          (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2))) ∧
        Holds m' (C + 127) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2) +
          (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2)) + (3 * (M * N2) + 1)) ∧
        Holds m' (C + 157) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2) +
          (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2)) + (3 * (M * N2) + 1)) ∧
        Holds m' (C + 133) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2) +
          (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2)) + (3 * (M * N2) + 1) + 3 * (M * N2)) ∧
        Holds m' (C + 153) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2) +
          (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2)) + (3 * (M * N2) + 1) + 3 * (M * N2)) ∧
        Holds m' (C + 132) (EB + (3 * (M * N2) + 1) + (3 * (M * N2) + 3) + (3 * (M * N2) + 2) +
          (3 * (M * N2) + 3 * (M * N2) + 3 * (M * N2)) + (3 * (M * N2) + 1) + 3 * (M * N2) +
          H1)) ∧
      FrameOn (cwW5 C) m m' ∧ k = 110 := by
  simp only [Holds] at cM cN2 cEB cH1
  unfold cwBlock5
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep addConstCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mlast wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  refine ⟨⟨by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read⟩, ?_, by omega⟩
  intro i hi hW
  unfold cwW5 at hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def cwBlock6 (C : ℕ) : Stmt :=
  .seq (storeConstCell 35 (C + 3))
  (.seq (mulCells (C + 136) (C + 3) 195)
  (.seq (copyWordCell (C + 136) (C + 171))
  (.seq (copyWordCell (C + 136) (C + 172))
  (.seq (addConstCell (C + 18) (C + 7) 1)
  (.seq (wordOpCells .add (C + 174) (C + 136) (C + 18))
  (.seq (wordOpCells .add (C + 175) (C + 174) (C + 11))
  (.seq (wordOpCells .add (C + 176) (C + 175) (C + 12))
  (.seq (wordOpCells .add (C + 185) (C + 176) (C + 7))
  (.seq (copyWordCell (C + 185) (C + 197))
  (.seq (storeConstCell 36 (C + 3))
  (.seq (mulCells (C + 199) (C + 3) 195)
  (.seq (wordOpCells .add (C + 4) C C)
  (wordOpCells .add (C + 200) (C + 199) (C + 4))))))))))))))

@[expose] public def cwW6 (C i : ℕ) : Prop :=
  i = C + 3 ∨ i = C + 136 ∨ i = C + 171 ∨ i = C + 172 ∨ i = C + 18 ∨ i = C + 174 ∨
    i = C + 175 ∨ i = C + 176 ∨ i = C + 185 ∨ i = C + 197 ∨ i = C + 199 ∨ i = C + 4 ∨
    i = C + 200

public theorem cwBlock6_spec {w C M s T3 X3 X2 : ℕ} {m : Mem w} (hC : 196 ≤ C)
    (fit : C + 213 < 2 ^ w) (cM : Holds m C M) (cs : Holds m 195 s) (cT3 : Holds m (C + 7) T3)
    (cX3 : Holds m (C + 11) X3) (cX2 : Holds m (C + 12) X2) :
    MemSpec (cwBlock6 C) m fun k m' ↦
      (Holds m' (C + 136) (35 * s) ∧ Holds m' (C + 171) (35 * s) ∧
        Holds m' (C + 172) (35 * s) ∧ Holds m' (C + 174) (35 * s + (T3 + 1)) ∧
        Holds m' (C + 175) (35 * s + (T3 + 1) + X3) ∧
        Holds m' (C + 176) (35 * s + (T3 + 1) + X3 + X2) ∧
        Holds m' (C + 185) (35 * s + (T3 + 1) + X3 + X2 + T3) ∧
        Holds m' (C + 197) (35 * s + (T3 + 1) + X3 + X2 + T3) ∧
        Holds m' (C + 199) (36 * s) ∧ Holds m' (C + 200) (36 * s + (M + M))) ∧
      FrameOn (cwW6 C) m m' ∧ k = 80 := by
  simp only [Holds] at cM cs cT3 cX3 cX2
  unfold cwBlock6
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep addConstCell_spec (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mstep storeConstCell_spec
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mlast wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  refine ⟨⟨by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read,
    by cw_read, by cw_read, by cw_read⟩, ?_, by omega⟩
  intro i hi hW
  unfold cwW6 at hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def cwSetupProgram (C : ℕ) : Stmt :=
  .seq (cwBlock1 C) (.seq (cwBlock2 C) (.seq (cwBlock3 C)
    (.seq (cwBlock4 C) (.seq (cwBlock5 C) (cwBlock6 C)))))

public theorem cwSeq {w : ℕ} {W V : ℕ → Prop} {m₁ m₂ m₃ : Mem w} (f : FrameOn W m₁ m₂)
    (g : FrameOn V m₂ m₃) : FrameOn (fun i ↦ W i ∨ V i) m₁ m₃ :=
  fun i hi h ↦ (g i hi (fun h' ↦ h (Or.inr h'))).trans (f i hi (fun h' ↦ h (Or.inl h')))

public theorem cwSetup_spec {w C n s ℓ f N N' M q LA MA : ℕ} {m : Mem w} (hC : 196 ≤ C)
    (fit : C + 213 < 2 ^ w) (width : 1 < w) (Mfit : M + 1 < 2 ^ w) (Hw : Nat.clog 2 M < w)
    (cM : Holds m C M) (cN' : Holds m (C + 8) N') (cMA : Holds m (C + 9) MA)
    (cN : Holds m (C + 14) N) (cLA : Holds m (C + 15) LA) (cq : Holds m (C + 20) q)
    (cf : Holds m 189 f) (cn : Holds m 193 n) (cℓ : Holds m 194 ℓ) (cs : Holds m 195 s) :
    MemSpec (cwSetupProgram C) m fun k m' ↦
      CvCtrl C (cwLay n s ℓ f N N' M q LA MA) m' ∧
      FrameOn (fun i ↦ C ≤ i ∧ i < C + 213) m m' ∧ k ≤ 4 * Nat.clog 2 M + 644 := by
  have Hp : 2 ^ Nat.clog 2 M < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) Hw
  unfold cwSetupProgram
  refine MemSpec.bind (cwBlock1_spec hC fit width Mfit Hw Hp cM cN' cMA cq) ?_
  rintro k₁ m₁ ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, a20, a21, a22⟩, f1, rfl⟩
  refine MemSpec.bind (cwBlock2_spec (n := n) (ℓ := ℓ) hC fit
    (cwHolds f1 cN (by unfold cwW1; omega) (by omega))
    (cwHolds f1 cN' (by unfold cwW1; omega) (by omega))
    (cwHolds f1 cLA (by unfold cwW1; omega) (by omega))
    (cwHolds f1 cn (by unfold cwW1; omega) (by omega))
    (cwHolds f1 cℓ (by unfold cwW1; omega) (by omega))) ?_
  rintro k₂ m₂ ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    b18, b19⟩, f2, rfl⟩
  refine MemSpec.bind (cwBlock3_spec (n := n) (s := s) (f := f) hC fit
    (cwHolds (cwSeq f1 f2) cf (by unfold cwW1 cwW2; omega) (by omega))
    (cwHolds (cwSeq f1 f2) cn (by unfold cwW1 cwW2; omega) (by omega))
    (cwHolds (cwSeq f1 f2) cs (by unfold cwW1 cwW2; omega) (by omega))
    (cwHolds f2 a11 (by unfold cwW2; omega) (by omega))) ?_
  rintro k₃ m₃ ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩, f3, rfl⟩
  refine MemSpec.bind (cwBlock4_spec hC fit
    (cwHolds (cwSeq (cwSeq f1 f2) f3) cs (by unfold cwW1 cwW2 cwW3; omega) (by omega))
    (cwHolds (cwSeq f2 f3) a7 (by unfold cwW2 cwW3; omega) (by omega))
    (cwHolds (cwSeq f2 f3) a10 (by unfold cwW2 cwW3; omega) (by omega)) c12
    (cwHolds (cwSeq f2 f3) a4 (by unfold cwW2 cwW3; omega) (by omega))) ?_
  rintro k₄ m₄ ⟨⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩, f4, rfl⟩
  refine MemSpec.bind (cwBlock5_spec hC fit
    (cwHolds (cwSeq (cwSeq (cwSeq f1 f2) f3) f4) cM (by unfold cwW1 cwW2 cwW3 cwW4; omega)
      (by omega))
    (cwHolds (cwSeq f3 f4) b8 (by unfold cwW3 cwW4; omega) (by omega)) d9
    (cwHolds (cwSeq (cwSeq f2 f3) f4) a4 (by unfold cwW2 cwW3 cwW4; omega) (by omega))) ?_
  rintro k₅ m₅ ⟨⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩, f5, rfl⟩
  have F0 := cwSeq (cwSeq (cwSeq (cwSeq f1 f2) f3) f4) f5
  refine MemSpec.mono (cwBlock6_spec hC fit
    (cwHolds F0 cM (by unfold cwW1 cwW2 cwW3 cwW4 cwW5; omega) (by omega))
    (cwHolds F0 cs (by unfold cwW1 cwW2 cwW3 cwW4 cwW5; omega) (by omega)) e3 e4 e5) ?_
  rintro k₆ m₆ ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩, f6, rfl⟩
  have G5 := f6
  have G4 := cwSeq f5 f6
  have G3 := cwSeq (cwSeq f4 f5) f6
  have G2 := cwSeq (cwSeq (cwSeq f3 f4) f5) f6
  have G1 := cwSeq (cwSeq (cwSeq (cwSeq f2 f3) f4) f5) f6
  have G0 := cwSeq F0 f6
  refine ⟨?_, ?_, by omega⟩
  · intro j v hj
    unfold cvStatic at hj
    split at hj <;> cases hj <;> first
      | assumption
      | exact cwHolds G5 (by assumption) (by unfold cwW6; omega) (by omega)
      | exact cwHolds G4 (by assumption) (by unfold cwW5 cwW6; omega) (by omega)
      | exact cwHolds G3 (by assumption) (by unfold cwW4 cwW5 cwW6; omega) (by omega)
      | exact cwHolds G2 (by assumption) (by unfold cwW3 cwW4 cwW5 cwW6; omega) (by omega)
      | exact cwHolds G1 (by assumption) (by unfold cwW2 cwW3 cwW4 cwW5 cwW6; omega) (by omega)
      | exact cwHolds G0 (by assumption) (by unfold cwW1 cwW2 cwW3 cwW4 cwW5 cwW6; omega)
          (by omega)
  · intro i hi hW
    exact G0 i hi (by unfold cwW1 cwW2 cwW3 cwW4 cwW5 cwW6; omega)

public theorem cw_caps {n N M q : ℕ} (hN : N ≤ n) (hM : M ≤ n) (hq : q ≤ n) :
    (q + 1) * 2 ^ Nat.clog 2 M ≤ 2 * (n + 2) ^ 2 ∧ 3 * (M * (N + 2)) ≤ 3 * (n + 2) ^ 2 ∧
    q * M ≤ (n + 2) ^ 2 ∧ Nat.clog 2 M ≤ n ∧ n + 2 ≤ (n + 2) ^ 2 ∧
    512 * (n + 2) ^ 2 ≤ seg n := by
  have hp := two_pow_clog_le_succ M
  have hH : Nat.clog 2 M ≤ M := lay31_clog_le M
  refine ⟨?_, ?_, ?_, by omega, by nlinarith, quadratic_le_seg n⟩
  · calc (q + 1) * 2 ^ Nat.clog 2 M ≤ (n + 2) * (2 * (n + 2)) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (n + 2) ^ 2 := by ring
  · have : M * (N + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · have : q * M ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

public theorem cw_chain {n f N N' M q LA MA : ℕ} (hn : 0 < n) (hN : N ≤ n) (hN' : N' ≤ N)
    (hM : M ≤ n) (hq : q ≤ n) (hf : f < 73) (hLA : 256 + 213 ≤ LA) (hLM : LA + N ≤ MA)
    (hMA : MA + N' ≤ segBase n 31) :
    CvChain (wordWidth 96 n) 256
      (cwLay n (seg n) (Nat.clog 2 (n + 2)) f N N' M q LA MA) := by
  obtain ⟨hK, hcap, hqM, hH, hn2, hs⟩ := cw_caps (N := N) (q := q) hN hM hq
  have hfn : f * (2 * n + 1) ≤ 72 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  have h31 : segBase n 31 = 31 * seg n := rfl
  have hR := cv_keyRoom (n := n) (N := N) (M := max M 1) (q := q) (H := Nat.clog 2 M)
    (R := 8 * Nat.clog 2 (n + 2) + 8) rfl hN (by omega) hq
    (by rcases Nat.eq_zero_or_pos M with h | h
        · subst h; simp
        · rw [Nat.max_eq_left h]) (by omega)
  have h35 : (M * (N + 2) + 1) * (3 * (M * (N + 2))) ≤ 2 ^ (8 * Nat.clog 2 (n + 2) + 8) := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp
    · have := hR.2.1
      rwa [Nat.max_eq_left h] at this
  have hOR : segBase n 36 + (M + M + 3 * (3 * (M * (N + 2)))) < 2 ^ wordWidth 96 n :=
    segBase_lt (by norm_num) (by nlinarith)
  have h36 : segBase n 36 = 36 * seg n := rfl
  have hn2' : n < 2 ^ wordWidth 96 n := lay31_n_lt n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [cwLay, CvLay.K] <;> omega

public theorem cvStatic_lt {L : CvLay} {j v : ℕ} (h : cvStatic L j = some v) : j < 213 := by
  unfold cvStatic at h
  split at h <;> first | omega | cases h

public theorem cvCtrl_frame {w C : ℕ} {W : ℕ → Prop} {L : CvLay} {m m' : Mem w}
    (h : CvCtrl C L m) (f : FrameOn W m m') (hW : ∀ j, j < 213 → ¬ W (C + j))
    (fit : C + 213 ≤ 2 ^ w) : CvCtrl C L m' := fun j v hj ↦
  have lt := cvStatic_lt hj
  (f (C + j) (by omega) (hW j lt)).trans (h j v hj)

public theorem cw_frame_of_keeps {w c lo hi c0 : ℕ} {m m' : Mem w} (k : Keeps c lo hi m m')
    (s : Same 0 c0 m m') :
    FrameOn (fun i ↦ (c0 ≤ i ∧ i < c) ∨ (lo ≤ i ∧ i < hi)) m m' := by
  intro i hi hW
  by_cases h : i < c0
  · exact s i hi (Nat.zero_le _) h
  · exact k i hi (by omega) (by omega)

public theorem cw_frame_mono {w : ℕ} {W V : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : ∀ i, W i → V i) : FrameOn V m m' :=
  fun i hi hV ↦ f i hi (fun hW ↦ hV (h i hW))

public theorem cw_rpw_frame {w : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m') :
    ∀ {p : ℕ} {runs : List (ℕ × ℕ)}, RunPairWords m p runs →
      (∀ i, p ≤ i → i < p + 3 * runs.length → ¬ W i) → p + 3 * runs.length ≤ 2 ^ w →
      RunPairWords m' p runs
  | _, [], _, _, _ => trivial
  | p, (lo, hi) :: tail, ⟨l, h, c0, c1, rest⟩, hW, fit => by
    simp only [List.length_cons] at hW fit
    refine ⟨l, h, ?_, ?_, cw_rpw_frame f rest (fun i a b ↦ hW i (by omega) (by omega))
      (by omega)⟩
    · rw [f p (by omega) (hW p le_rfl (by omega))]; exact c0
    · rw [f (p + 1) (by omega) (hW (p + 1) (by omega) (by omega))]; exact c1

public theorem cw_clean_frame {w P n z : ℕ} {W : ℕ → Prop} {m m' : Mem w} (h : CleanWords P n z m)
    (f : FrameOn W m m') (hW : ∀ i, P ≤ i → i < P + n → ¬ W i) (fit : P + n ≤ 2 ^ w) :
    CleanWords P n z m' := fun p hp ↦
  (f (P + p) (by omega) (hW _ (by omega) (by omega))).trans (h p hp)

@[expose] public noncomputable def cwRow (D : CvData) (N' s : ℕ) : List (ℕ × ℕ) :=
  (starts (exactPos D.mu N' (D.F s))).sort.map
    (fun p ↦ (p, gapAfter (exactPos D.mu N' (D.F s)) p))

public theorem cwRow_length (D : CvData) (N' s : ℕ) :
    (cwRow D N' s).length = (starts (exactPos D.mu N' (D.F s))).card := by
  unfold cwRow
  rw [List.length_map, Finset.length_sort]

public theorem cw_glTot_eq (L : CvLay) (D : CvData) :
    glTot (cwRow D L.N') L.M = cvLtgt L D := by
  unfold cvLtgt
  induction L.M with
  | zero => simp [glTot]
  | succ d ih => rw [glTot_succ, ih, Finset.sum_range_succ, cwRow_length]

@[expose] public def cwGatherParams : Stmt :=
  .seq (copyWordCell (256 + 20) 8)
  (.seq (copyWordCell 256 9)
  (.seq (copyWordCell 193 10)
  (.seq (mulCells 11 189 193)
  (.seq (mulCells 11 11 193)
  (.seq (wordOpCells .add 11 214 11)
  (.seq (copyWordCell 31 12) (copyWordCell (256 + 56) 13)))))))

public theorem cwGatherParams_spec {w q M n f TB0 CA Tb : ℕ} {m : Mem w} (fit : 256 + 213 < 2 ^ w)
    (cq : Holds m (256 + 20) q) (cM : Holds m 256 M) (cn : Holds m 193 n) (cf : Holds m 189 f)
    (cTB : Holds m 214 TB0) (cCA : Holds m 31 CA) (cTb : Holds m (256 + 56) Tb) :
    MemSpec cwGatherParams m fun k m' ↦
      (Holds m' 8 q ∧ Holds m' 9 M ∧ Holds m' 10 n ∧ Holds m' 11 (TB0 + f * n * n) ∧
        Holds m' 12 CA ∧ Holds m' 13 Tb) ∧
      FrameOn (fun i ↦ 8 ≤ i ∧ i < 14) m m' ∧ k = 41 := by
  simp only [Holds] at cq cM cn cf cTB cCA cTb
  unfold cwGatherParams
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep mulCells_spec (by cw_read) (by cw_read)
  mstep wordOpCells_spec (by cw_read) (by cw_read) cw_eval_add
  mstep copyWordCell_spec (by cw_read)
  mlast copyWordCell_spec (by cw_read)
  refine ⟨⟨by cw_read, by cw_read, by cw_read, by cw_read, by cw_read, by cw_read⟩, ?_, rfl⟩
  intro i hi hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def cwCopyParams : Stmt :=
  .seq (copyWordCell 188 20) (.seq (copyWordCell 256 21) (copyWordCell (256 + 199) 29))

public theorem cwCopyParams_spec {w Dst M HD : ℕ} {m : Mem w} (fit : 256 + 213 < 2 ^ w)
    (cD : Holds m 188 Dst) (cM : Holds m 256 M) (cH : Holds m (256 + 199) HD) :
    MemSpec cwCopyParams m fun k m' ↦
      (Holds m' 20 Dst ∧ Holds m' 21 M ∧ Holds m' 29 HD) ∧
      FrameOn (fun i ↦ i = 20 ∨ i = 21 ∨ i = 29) m m' ∧ k = 12 := by
  simp only [Holds] at cD cM cH
  unfold cwCopyParams
  mstep copyWordCell_spec (by cw_read)
  mstep copyWordCell_spec (by cw_read)
  mlast copyWordCell_spec (by cw_read)
  refine ⟨⟨by cw_read, by cw_read, by cw_read⟩, ?_, rfl⟩
  intro i hi hW
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def conv31Program : Stmt :=
  .seq (cwSetupProgram 256) (.seq cwGatherParams (.seq cwCopyParams
    (.seq (glTableGatherProgram 0) (.seq (convProgram 256) (glCopyRowsProgram 16)))))

@[expose] public def cw31W (L : CvLay) (Dst : ℕ) (rows : List (List (ℕ × ℕ))) (i : ℕ) : Prop :=
  i < 30 ∨ (256 ≤ i ∧ i < 256 + 213) ∨ (L.Tb ≤ i ∧ i < L.Tb + L.q * L.M) ∨
    (L.P ≤ i ∧ i < L.OR + 3 * L.cap) ∨ (Dst ≤ i ∧ i < Dst + rowListCells rows)

@[expose] public def cw31Cost (L : CvLay) (D : CvData) : ℕ :=
  10000 * (L.R + L.H + 1) * cvSize L D + 79 * (L.q * L.M) + 50 * cvLtgt L D + 101 * L.M +
    4 * L.H + 750

public theorem cw_H_lt {w C : ℕ} {L : CvLay} (hc : CvChain w C L) : L.H < w ∧ L.q < 2 ^ w := by
  have hK : 2 ^ L.H ≤ L.K := by
    unfold CvLay.K; exact Nat.le_mul_of_pos_left _ (by omega)
  have hq : L.q + 1 ≤ L.K := by
    unfold CvLay.K; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h1 : L.K < (L.K + 2) * (L.K + 2) * L.K := by
    have : 1 ≤ (L.K + 2) * (L.K + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := Nat.mul_le_mul_right L.K (show 4 ≤ (L.K + 2) * (L.K + 2) by nlinarith)
    omega
  have h2 := hc.c36
  have hR : 2 ^ L.R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hc.c34
  have hH : 2 ^ L.H < 2 ^ L.R := by omega
  exact ⟨lt_of_lt_of_le ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hH) hc.c34, by omega⟩

public theorem conv31Program_raw_spec {w n s ℓ f N N' M q LA MA TB0 CA Dst : ℕ} {L : CvLay}
    {D : CvData} {bit : Fin q → Fin n → Bool} {cen : ℕ → ℕ} {m : Mem w}
    (hL : L = cwLay n s ℓ f N N' M q LA MA) (hc : CvChain w 256 L) (S : CvSem L D)
    (hT : D.T = glGatherT M (glBitN bit) cen) (width : 1 < w)
    (cM : Holds m 256 M) (cN' : Holds m (256 + 8) N') (cMA : Holds m (256 + 9) MA)
    (cN : Holds m (256 + 14) N) (cLA : Holds m (256 + 15) LA) (cq : Holds m (256 + 20) q)
    (cCA : Holds m 31 CA) (cDst : Holds m 188 Dst) (cf : Holds m 189 f) (cn : Holds m 193 n)
    (cℓ : Holds m 194 ℓ) (cs : Holds m 195 s) (cTB : Holds m 214 TB0)
    (lam : ∀ i, i < N → Holds m (LA + i) (D.lam i))
    (mu : ∀ j, j < N' → Holds m (MA + j) (D.mu j))
    (rid : ∀ v, v < n → Holds m (L.RB + v) (D.rid v))
    (dir : ∀ t, t < M →
      Holds m (L.SD + 2 * t) (D.ptr t) ∧ Holds m (L.SD + 2 * t + 1) (D.runs t).length)
    (data : ∀ t, t < M → RunPairWords m (D.ptr t) (D.runs t))
    (runsAt : ∀ t, t < M → 256 + 213 ≤ D.ptr t ∧ D.ptr t + 3 * (D.runs t).length ≤ L.Tb)
    (clean : CleanWords L.P n n m)
    (src : ∀ (a : Fin q) (c : Fin n), Holds m (TB0 + f * n * n + a * n + c) (bit a c).toNat)
    (srcAt : 256 + 213 ≤ TB0 + f * n * n ∧ TB0 + f * n * n + q * n ≤ L.Tb)
    (cens : ∀ t, t < M → Holds m (CA + t) (cen t)) (cenLt : ∀ t, t < M → cen t < n)
    (cenAt : 256 + 213 ≤ CA ∧ CA + M ≤ L.Tb)
    (dstAt : 256 + 213 ≤ Dst ∧ Dst + M + 1 + 3 * cvLtgt L D ≤ L.P) :
    MemSpec conv31Program m fun k m' ↦
      RowList74 m' Dst (glRows (cwRow D N') M) ∧
      (∀ t, t < M → CanonicalRuns (cwRow D N' t) ∧
        runSet (cwRow D N' t) = (exactPos D.mu N' (D.F t) : Set ℕ)) ∧
      CleanWords L.P n n m' ∧ FrameOn (cw31W L Dst (glRows (cwRow D N') M)) m m' ∧
      k ≤ cw31Cost L D := by
  have eN : L.N = N := by subst hL; rfl
  have eN' : L.N' = N' := by subst hL; rfl
  have eM : L.M = M := by subst hL; rfl
  have eq : L.q = q := by subst hL; rfl
  have en : L.n = n := by subst hL; rfl
  have ez : L.z = n := by subst hL; rfl
  have eLA : L.LA = LA := by subst hL; rfl
  have eMA : L.MA = MA := by subst hL; rfl
  have eH : L.H = Nat.clog 2 M := by subst hL; rfl
  have hc' := hc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ :=
    hc'
  obtain ⟨Hw, qw⟩ := cw_H_lt hc
  rw [eH] at Hw
  rw [eq] at qw
  have fit213 : 256 + 213 < 2 ^ w := by omega
  have Mfit : M + 1 < 2 ^ w := by omega
  unfold conv31Program

  refine MemSpec.bind (cwSetup_spec (C := 256) (by norm_num) fit213 width Mfit Hw cM cN' cMA cN
    cLA cq cf cn cℓ cs) ?_
  rintro k₁ m₁ ⟨ctrl₁, f₁, hk₁⟩
  rw [← hL] at ctrl₁
  have r1 : ∀ {a v : ℕ}, Holds m a v → (a < 256 ∨ 256 + 213 ≤ a) → a < 2 ^ w → Holds m₁ a v :=
    fun h ha fa ↦ cwHolds f₁ h (by omega) fa
  have cc : ∀ {mm : Mem w} (j : ℕ) {v : ℕ}, CvCtrl 256 L mm → cvStatic L j = some v →
      Holds mm (256 + j) v := fun j _ h hj ↦ h j _ hj

  refine MemSpec.bind (cwGatherParams_spec (q := q) (M := M) (Tb := L.Tb) (by omega)
    (by have := cc 20 ctrl₁ rfl; rwa [eq] at this) (by have := cc 0 ctrl₁ rfl; rwa [eM] at this)
    (r1 cn (by omega) (by omega)) (r1 cf (by omega) (by omega)) (r1 cTB (by omega) (by omega))
    (r1 cCA (by omega) (by omega)) (cc 56 ctrl₁ rfl)) ?_
  rintro k₂ m₂ ⟨⟨g8, g9, g10, g11, g12, g13⟩, f₂, hk₂⟩
  have ctrl₂ : CvCtrl 256 L m₂ := cvCtrl_frame ctrl₁ f₂ (fun j _ ↦ by omega) (by omega)

  refine MemSpec.bind (cwCopyParams_spec (Dst := Dst) (M := M) (HD := L.HD) (by omega)
    (cwHolds f₂ (r1 cDst (by omega) (by omega)) (by omega) (by omega))
    (by have := cc 0 ctrl₂ rfl; rwa [eM] at this) (cc 199 ctrl₂ rfl)) ?_
  rintro k₃ m₃ ⟨⟨p20, p21, p29⟩, f₃, hk₃⟩
  have ctrl₃ : CvCtrl 256 L m₃ := cvCtrl_frame ctrl₂ f₃ (fun j _ ↦ by omega) (by omega)
  have F₃ := cwSeq (cwSeq f₁ f₂) f₃
  have r3 : ∀ {a v : ℕ}, Holds m a v → 256 + 213 ≤ a → a < 2 ^ w → Holds m₃ a v :=
    fun h ha fa ↦ cwHolds F₃ h (by omega) fa
  rw [eN, eLA, eMA] at c1
  rw [eN', eMA] at c2
  rw [en] at c3
  rw [eq, eM] at c4
  rw [eM] at c5 c30
  rw [en] at c6
  rw [eN] at c7
  rw [eN'] at c8
  rw [eLA] at c0
  have T0 : 256 + 213 ≤ L.Tb := by omega
  have FT : L.Tb + q * M ≤ L.P := by omega
  have F₃' : FrameOn (fun i ↦ i < 30 ∨ (256 ≤ i ∧ i < 256 + 213)) m m₃ :=
    cw_frame_mono F₃ (fun i h ↦ by rcases h with ((h | h) | h) <;> omega)

  have srcLt : ∀ (a : Fin q) (c : Fin n), (a : ℕ) * n + c < q * n := by
    intro a c
    have h1 := Nat.mul_le_mul_right n (show (a : ℕ) + 1 ≤ q from a.isLt)
    have h2 := c.isLt
    rw [Nat.add_mul, one_mul] at h1
    omega
  refine MemSpec.bind (glTableGather_bits_spec (C := 0) (P := TB0 + f * n * n) (CA := CA)
    (Tb := L.Tb) (n := n) (M := M) (q := q) (bit := bit) (cen := cen) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (Or.inr srcAt.2) (Or.inr cenAt.2) qw cenLt
    (fun a c ↦ cwHolds F₃' (src a c) (by have := srcLt a c; omega) (by have := srcLt a c; omega))
    (fun t ht ↦ cwHolds F₃' (cens t ht) (by omega) (by omega))
    (cwHolds f₃ g8 (by omega) (by omega)) (cwHolds f₃ g9 (by omega) (by omega))
    (cwHolds f₃ g10 (by omega) (by omega)) (cwHolds f₃ g11 (by omega) (by omega))
    (cwHolds f₃ g12 (by omega) (by omega)) (cwHolds f₃ g13 (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨tab, K₄, S₄, hk₄⟩
  have f₄ := cw_frame_of_keeps K₄ S₄
  have F₄ : FrameOn (fun i ↦ i < 30 ∨ (256 ≤ i ∧ i < 256 + 213) ∨ (L.Tb ≤ i ∧ i < L.Tb + q * M))
      m m₄ :=
    cw_frame_mono (cwSeq F₃' f₄) (fun i h ↦ by rcases h with ((h | h) | (h | h)) <;> omega)
  have r4 : ∀ {a v : ℕ}, Holds m a v → 256 + 213 ≤ a → a < L.Tb ∨ L.Tb + q * M ≤ a →
      a < 2 ^ w → Holds m₄ a v :=
    fun h ha hb fa ↦ cwHolds F₄ h (by omega) fa
  have ctrl₄ : CvCtrl 256 L m₄ := cvCtrl_frame ctrl₃ f₄ (fun j _ ↦ by omega) (by omega)

  have hm : CvMem w 256 L D m₄ := by
    refine ⟨ctrl₄, fun i hi ↦ ?_, fun j hj ↦ ?_, fun v hv ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · rw [eN] at hi; rw [eLA]
      exact r4 (lam i hi) (by omega) (Or.inl (by omega)) (by omega)
    · rw [eN'] at hj; rw [eMA]
      exact r4 (mu j hj) (by omega) (Or.inl (by omega)) (by omega)
    · rw [en] at hv
      exact r4 (rid v hv) (by omega) (Or.inl (by omega)) (by omega)
    · rw [eq, eM] at ht
      rw [hT]
      exact tab t ht
    · rw [eM] at ht
      exact ⟨r4 (dir t ht).1 (by omega) (Or.inr (by omega)) (by omega),
        r4 (dir t ht).2 (by omega) (Or.inr (by omega)) (by omega)⟩
    · rw [eM] at ht
      have ra := runsAt t ht
      exact cw_rpw_frame F₄ (data t ht) (fun i a b ↦ by omega) (by omega)
    · rw [eM] at ht
      have ra := runsAt t ht
      exact ⟨ra.1, by omega⟩
    · rw [en, ez]
      exact cw_clean_frame clean F₄ (fun i a b ↦ by omega) (by omega)
  refine MemSpec.bind (convProgram_spec hc S hm) ?_
  rintro k₅ m₅ ⟨K₅, S₅, cl₅, out₅, hk₅⟩
  have f₅ := cw_frame_of_keeps K₅ S₅

  choose! ptr hptr using out₅
  have hg : glTot (cwRow D N') M = cvLtgt L D := by
    have := cw_glTot_eq L D; rwa [eN', eM] at this
  have low5 : ∀ {a v : ℕ}, Holds m₃ a v → 14 ≤ a → a < 256 → Holds m₅ a v := fun h a b ↦
    cwHolds f₅ (cwHolds f₄ h (by omega) (by omega)) (by omega) (by omega)
  refine MemSpec.mono (glCopyRows_spec (C := 16) (D := Dst) (HD := L.HD) (M := M) (ptr := ptr)
    (row := cwRow D N') (by omega) (by omega) (by rw [hg]; omega) (by omega)
    (Or.inl (by rw [hg]; omega)) ?_ ?_ ?_ (low5 p20 (by omega) (by omega))
    (low5 p21 (by omega) (by omega)) (low5 p29 (by omega) (by omega))) ?_
  · intro t ht
    rw [← eM] at ht
    obtain ⟨-, -, -, -, -, h1, h2⟩ := hptr t ht
    rw [eN'] at h2
    rw [cwRow_length]
    refine ⟨by omega, Or.inl (by rw [hg]; omega), by omega⟩
  · intro t ht
    rw [← eM] at ht
    obtain ⟨h1, h2, -⟩ := hptr t ht
    rw [eN'] at h2
    rw [cwRow_length]
    exact ⟨h1, h2⟩
  · intro t ht
    rw [← eM] at ht
    obtain ⟨-, -, h3, -⟩ := hptr t ht
    rw [eN'] at h3
    exact h3
  rintro k₆ m₆ ⟨rows, K₆, S₆, hk₆⟩
  have f₆ := cw_frame_of_keeps K₆ S₆
  rw [glRows_cells, hg] at f₆
  refine ⟨rows, fun t ht ↦ ?_, ?_, ?_, ?_⟩
  · rw [← eM] at ht
    obtain ⟨-, -, -, h4, h5, -⟩ := hptr t ht
    rw [eN'] at h4 h5
    exact ⟨h4, h5⟩
  · rw [en, ez] at cl₅
    exact cw_clean_frame cl₅ f₆ (fun i a b ↦ by omega) (by omega)
  · intro i hi hW
    unfold cw31W at hW
    rw [glRows_cells, hg, eq, eM] at hW
    rw [f₆ i hi (by omega), f₅ i hi (by omega), F₄ i hi (by omega)]
  · unfold cw31Cost
    rw [eq, eM, eH] at *
    rw [hg] at hk₆
    omega

@[expose] public def cwTb (n : ℕ) : ℕ := segBase n 31 + 73 * (2 * n + 1)

@[expose] public def cwSD (n q M : ℕ) : ℕ := cwTb n + q * M

public theorem cw31Cost_le {n f N N' M q LA MA : ℕ} (D : CvData) (hM : M ≤ n) :
    cw31Cost (cwLay n (seg n) (lg31 n) f N N' M q LA MA) D ≤
      91000 * (lg31 n + 1) * cvSize (cwLay n (seg n) (lg31 n) f N N' M q LA MA) D := by
  set L := cwLay n (seg n) (lg31 n) f N N' M q LA MA with hL
  have eR : L.R = 8 * lg31 n + 8 := rfl
  have eH : L.H = Nat.clog 2 M := rfl
  have hH : Nat.clog 2 M ≤ lg31 n := Nat.clog_mono_right 2 (by omega)
  have hP : 1 + L.N + L.M + L.M * L.q + cvLsrc L D + cvLtgt L D + cvE L D = cvSize L D := rfl
  have hqm : L.q * L.M = L.M * L.q := Nat.mul_comm _ _
  unfold cw31Cost
  generalize cvSize L D = P at hP ⊢
  generalize lg31 n = X at eR hH ⊢
  have hP1 : 1 ≤ P := by omega
  have t1 : 10000 * (L.R + L.H + 1) * P ≤ 90000 * (X + 1) * P := by
    apply Nat.mul_le_mul_right; omega
  have t2 : P ≤ (X + 1) * P := Nat.le_mul_of_pos_left _ (by omega)
  have t3 : X + 1 ≤ (X + 1) * P := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : 90000 * (X + 1) * P = 90000 * ((X + 1) * P) := by ring
  have e2 : 91000 * (X + 1) * P = 91000 * ((X + 1) * P) := by ring
  rw [e1] at t1
  rw [e2]
  omega

public theorem conv31Program_lay31_spec {n f N N' M q LA MA CA Dst : ℕ} {D : CvData}
    {bit : Fin q → Fin n → Bool} {cen : ℕ → ℕ} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (hN : N ≤ n) (hN' : N' ≤ N) (hM : M ≤ n) (hq : q ≤ n) (hf : f < 73)
    (hLA : 256 + 213 ≤ LA) (hLM : LA + N ≤ MA) (hMA : MA + N' ≤ segBase n 31)
    (S : CvSem (cwLay n (seg n) (lg31 n) f N N' M q LA MA) D)
    (hT : D.T = glGatherT M (glBitN bit) cen) (dir31 : Dir31Extra m n)
    (cM : Holds m 256 M) (cN' : Holds m (256 + 8) N') (cMA : Holds m (256 + 9) MA)
    (cN : Holds m (256 + 14) N) (cLA : Holds m (256 + 15) LA) (cq : Holds m (256 + 20) q)
    (cCA : Holds m 31 CA) (cDst : Holds m 188 Dst) (cf : Holds m 189 f) (cn : Holds m 193 n)
    (cℓ : Holds m 194 (lg31 n)) (cs : Holds m 195 (seg n))
    (lam : ∀ i, i < N → Holds m (LA + i) (D.lam i))
    (mu : ∀ j, j < N' → Holds m (MA + j) (D.mu j))
    (rid : ∀ v, v < n → Holds m (repIdBase31 n f + v) (D.rid v))
    (dir : ∀ t, t < M →
      Holds m (cwSD n q M + 2 * t) (D.ptr t) ∧ Holds m (cwSD n q M + 2 * t + 1) (D.runs t).length)
    (data : ∀ t, t < M → RunPairWords m (D.ptr t) (D.runs t))
    (runsAt : ∀ t, t < M → 256 + 213 ≤ D.ptr t ∧ D.ptr t + 3 * (D.runs t).length ≤ cwTb n)
    (clean : CleanWords (lay31Pos n) n n m)
    (src : ∀ (a : Fin q) (c : Fin n), Holds m (repTabBase31 n f + a * n + c) (bit a c).toNat)
    (cens : ∀ t, t < M → Holds m (CA + t) (cen t)) (cenLt : ∀ t, t < M → cen t < n)
    (cenAt : 256 + 213 ≤ CA ∧ CA + M ≤ cwTb n)
    (dstAt : 256 + 213 ≤ Dst ∧
      Dst + M + 1 + 3 * cvLtgt (cwLay n (seg n) (lg31 n) f N N' M q LA MA) D ≤ lay31Pos n) :
    MemSpec conv31Program m fun k m' ↦
      RowList74 m' Dst (glRows (cwRow D N') M) ∧
      (∀ t, t < M → CanonicalRuns (cwRow D N' t) ∧
        runSet (cwRow D N' t) = (exactPos D.mu N' (D.F t) : Set ℕ)) ∧
      CleanWords (lay31Pos n) n n m' ∧
      FrameOn (cw31W (cwLay n (seg n) (lg31 n) f N N' M q LA MA) Dst (glRows (cwRow D N') M))
        m m' ∧
      k ≤ 91000 * (lg31 n + 1) * cvSize (cwLay n (seg n) (lg31 n) f N N' M q LA MA) D := by
  have hc := cw_chain (f := f) (N := N) (N' := N') (M := M) (q := q) (LA := LA) (MA := MA) hn hN
    hN' hM hq hf hLA hLM hMA
  have width : 1 < wordWidth 96 n := by
    have h34 := hc.c34
    have eR : (cwLay n (seg n) (Nat.clog 2 (n + 2)) f N N' M q LA MA).R =
        8 * Nat.clog 2 (n + 2) + 8 := rfl
    omega
  have eTb : (cwLay n (seg n) (lg31 n) f N N' M q LA MA).Tb = 31 * seg n + 73 * (2 * n + 1) :=
    rfl
  have s469 : 469 ≤ seg n := by have := quadratic_le_seg n; nlinarith
  have eTab : repTabBase31 n f = lay31RepTab n + f * n * n := by
    unfold repTabBase31 lay31RepTable; ring
  have tabFit := repTabBase31_fits n hf
  have qn : q * n ≤ n * n := Nat.mul_le_mul_right _ hq
  have lowS := low_le_seg n
  have hTab : seg n ≤ lay31RepTab n := lay31_above_low n .repTab
  have h31 : cwTb n = 31 * seg n + 73 * (2 * n + 1) := rfl
  have tb : segBase n 31 = 31 * seg n := rfl
  rw [eTab] at tabFit src
  refine MemSpec.mono (conv31Program_raw_spec (TB0 := lay31RepTab n) (L := cwLay n (seg n)
    (lg31 n) f N N' M q LA MA) rfl hc S hT width cM cN' cMA cN cLA cq cCA cDst cf cn cℓ cs
    dir31.2.2.2.1 lam mu rid dir data runsAt clean src ⟨by omega, by omega⟩ cens cenLt cenAt
    dstAt) ?_
  rintro k m' ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4, h5.trans (cw31Cost_le D hM)⟩

#print axioms cwHolds
#print axioms cwBlock1_spec
#print axioms cwBlock2_spec
#print axioms cwBlock3_spec
#print axioms cwBlock4_spec
#print axioms cwBlock5_spec
#print axioms cwBlock6_spec
#print axioms cwSeq
#print axioms cwSetup_spec
#print axioms cw_caps
#print axioms cw_chain
#print axioms cvStatic_lt
#print axioms cvCtrl_frame
#print axioms cw_frame_of_keeps
#print axioms cw_frame_mono
#print axioms cw_rpw_frame
#print axioms cw_clean_frame
#print axioms cwRow_length
#print axioms cw_glTot_eq
#print axioms cwGatherParams_spec
#print axioms cwCopyParams_spec
#print axioms cw_H_lt
#print axioms conv31Program_raw_spec
#print axioms cw31Cost_le
#print axioms conv31Program_lay31_spec

end ImproveAudit
