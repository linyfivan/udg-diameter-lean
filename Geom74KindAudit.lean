module

public import Geom74KeysAudit
public import GridTypeRamAudit
public import TypeIndexAudit
public import Static74Audit

namespace BaselineAudit
open UDG.Ram

public theorem kindReal_eq_typeIndex (cell : ℤ × ℤ) :
    ((6 : ℚ) : ℝ) * (((halfUnitCellType cell).1 : ℤ) : ℝ) + (((halfUnitCellType cell).2 : ℤ) : ℝ) =
      ((typeIndex (halfUnitCellType cell) : ℕ) : ℝ) := by
  have h : ((typeIndex (halfUnitCellType cell) : ℕ) : ℤ) =
      6 * (halfUnitCellType cell).1 + (halfUnitCellType cell).2 := by
    simp only [typeIndex, halfUnitCellType]
    omega
  rw [← Int.cast_natCast (R := ℝ), h]
  push_cast
  ring

public theorem pointKind_eq_cell {n : ℕ} (point : Fin n → ℝ × ℝ) (v : Fin n) :
    pointKind point v = typeIndex (halfUnitCellType (halfUnitCell (point v))) := rfl

@[expose] public def kindCell74 (dst xS yS : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 xS)) (.seq (.prim (.load .real 0 7))
  (.seq (.prim (.wordConst 7 yS)) (.seq (.prim (.load .real 1 7))
  (.seq computeCellResidues
  (.seq (.prim (.realConst 3 6)) (.seq (.prim (.realBinary .mul 4 3 4))
  (.seq (.prim (.realBinary .add 4 4 5)) (.seq (.prim (.realToWord 4 4))
  (.seq (.prim (.wordConst 7 dst)) (.prim (.store 7 4)))))))))))

public theorem kindCell74_exec {w dst xS yS : ℕ} {cell : ℤ × ℤ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (dstFits : dst < 2 ^ w) (xFits : xS < 2 ^ w) (yFits : yS < 2 ^ w)
    (wide : 36 ≤ 2 ^ w)
    (xCell : σ.memory (BitVec.ofNat w xS) = some (.real ((cell.1 : ℤ) : ℝ)))
    (yCell : σ.memory (BitVec.ofNat w yS) = some (.real ((cell.2 : ℤ) : ℝ))) :
    ∃ out : Store w, Exec tape (kindCell74 dst xS yS) σ cursor 19 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst
        (.word (BitVec.ofNat w (typeIndex (halfUnitCellType cell)))) := by
  let d : ℕ := typeIndex (halfUnitCellType cell)
  have dFits : d < 2 ^ w := lt_of_lt_of_le (typeIndex_lt _) wide
  let a : ℝ := (((halfUnitCellType cell).1 : ℤ) : ℝ)
  let b : ℝ := (((halfUnitCellType cell).2 : ℤ) : ℝ)
  let s1 := σ.writeWord 7 (BitVec.ofNat w xS)
  have e1 : Exec tape (.prim (.wordConst 7 xS)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 xFits
  let s2 := s1.writeRegisterValue 0 (.real ((cell.1 : ℤ) : ℝ))
  have e2 : Exec tape (.prim (.load .real 0 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 0 7 (addr := BitVec.ofNat w xS) (by simp [s1])
      (by simpa [s1] using xCell)
  let s3 := s2.writeWord 7 (BitVec.ofNat w yS)
  have e3 : Exec tape (.prim (.wordConst 7 yS)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 7 yFits
  let s4 := s3.writeRegisterValue 1 (.real ((cell.2 : ℤ) : ℝ))
  have e4 : Exec tape (.prim (.load .real 1 7)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.loadRealValue 1 7 (addr := BitVec.ofNat w yS) (by simp [s3])
      (by simpa [s3, s2, s1] using yCell)
  obtain ⟨s5, e5, -, r4, r5, -, -, m5⟩ := computeCellResidues_steps (σ := s4) (tape := tape)
    (cursor := cursor) cell
    (by simp [s4, s3, s2, Store.writeWord, Store.writeRegisterValue]) (by simp [s4])
  let s6 := s5.writeRegisterValue 3 (.real ((6 : ℚ) : ℝ))
  have e6 : Exec tape (.prim (.realConst 3 6)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.realConstant 3 6
  let s7 := s6.writeRegisterValue 4 (.real (((6 : ℚ) : ℝ) * a))
  have e7 : Exec tape (.prim (.realBinary .mul 4 3 4)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.realBinaryValue .mul 4 3 4 (a := ((6 : ℚ) : ℝ)) (b := a) (by simp [s6])
      (by simpa [s6, Store.writeRegisterValue] using r4) rfl
  let s8 := s7.writeRegisterValue 4 (.real (((6 : ℚ) : ℝ) * a + b))
  have e8 : Exec tape (.prim (.realBinary .add 4 4 5)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.realBinaryValue .add 4 4 5 (a := ((6 : ℚ) : ℝ) * a) (b := b) (by simp [s7])
      (by simpa [s7, s6, Store.writeRegisterValue] using r5) rfl
  let s9 := s8.writeRegisterValue 4 (.word (BitVec.ofNat w d))
  have e9 : Exec tape (.prim (.realToWord 4 4)) s8 cursor 1 (.normal s9 cursor) := by
    refine geom74_realToWord_exec 4 4 (x := ((6 : ℚ) : ℝ) * a + b) (by simp [s8]) ?_
    rw [kindReal_eq_typeIndex cell]
    exact evalRealToWord_natCast dFits
  let s10 := s9.writeWord 7 (BitVec.ofNat w dst)
  have e10 : Exec tape (.prim (.wordConst 7 dst)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.wordConst 7 dstFits
  have e11 := Exec.storeWord (σ := s10) (tape := tape) (cursor := cursor) 7 4
    (addr := BitVec.ofNat w dst) (v := BitVec.ofNat w d) (by simp [s10])
    (by simp [s10, s9, Store.writeWord])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
    (Exec.seqNormal e9 (Exec.seqNormal e10 e11))))))))), ?_⟩
  funext i
  simp [Store.writeCellWord, cellUpdate, s10, s9, s8, s7, s6, m5, s4, s3, s2, s1, d]

public theorem kindCell74_spec {w dst xS yS : ℕ} {cell : ℤ × ℤ} {m : Mem w}
    (xCell : m (BitVec.ofNat w xS) = some (.real ((cell.1 : ℤ) : ℝ)))
    (yCell : m (BitVec.ofNat w yS) = some (.real ((cell.2 : ℤ) : ℝ)))
    (dstFits : dst < 2 ^ w := by omega) (xFits : xS < 2 ^ w := by omega)
    (yFits : yS < 2 ^ w := by omega) (wide : 36 ≤ 2 ^ w := by omega) :
    MemSpec (kindCell74 dst xS yS) m
      (Writes 19 (cellUpdate m dst (.word (BitVec.ofNat w (typeIndex (halfUnitCellType cell)))))) :=
  .of_exec fun _ _ _ hσ ↦ by
    subst hσ
    exact kindCell74_exec dstFits xFits yFits wide xCell yCell

@[expose] public def GeomKind74Frame {w : ℕ} (C KA n : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 6 ≤ i) → (i < KA ∨ KA + n ≤ i) →
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

namespace GeomKind74Frame

variable {w C KA n : ℕ}

public theorem refl (m : Mem w) : GeomKind74Frame C KA n m m := fun _ _ _ _ ↦ rfl

public theorem trans {m₁ m₂ m₃ : Mem w} (h₁ : GeomKind74Frame C KA n m₁ m₂)
    (h₂ : GeomKind74Frame C KA n m₂ m₃) : GeomKind74Frame C KA n m₁ m₃ :=
  fun i fi a b ↦ (h₂ i fi a b).trans (h₁ i fi a b)

public theorem update {m m' : Mem w} {a : ℕ} {v : Value w} (h : GeomKind74Frame C KA n m m')
    (fa : a < 2 ^ w) (ha : (C ≤ a ∧ a < C + 6) ∨ (KA ≤ a ∧ a < KA + n)) :
    GeomKind74Frame C KA n m (cellUpdate m' a v) := by
  intro i fi hc hk
  rw [cellUpdate_other m' v fi fa (by omega)]
  exact h i fi hc hk

public theorem same {m m' : Mem w} (h : GeomKind74Frame C KA n m m') {lo hi : ℕ}
    (hc : hi ≤ C ∨ C + 6 ≤ lo) (hk : hi ≤ KA ∨ KA + n ≤ lo) : Same lo hi m m' :=
  fun i fi li ui ↦ h i fi (by omega) (by omega)

end GeomKind74Frame

@[expose] public def geomKindBody74 (C : ℕ) : Stmt :=
  .seq (pointCell74 (C + 1) (C + 3) (C + 4))
  (.seq (kindCell74 (C + 5) (C + 3) (C + 4))
  (.seq (storeWordDeref (C + 5) (C + 2) 0)
  (.seq (addConstCell (C + 2) (C + 2) 1)
  (.seq (addConstCell (C + 1) (C + 1) 2) (subConstCell C C 1)))))

@[expose] public def geomKind74 (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 1) (dir74Base .input) 1)
  (.seq (copyWordCell (dir74Base .staticData) (C + 2))
  (.seq (addConstCell (C + 2) (C + 2) 16)
  (.seq (copyWordCell dir74N C) (whileCell C (geomKindBody74 C)))))

local macro "kframe" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact GeomKind74Frame.refl _
  | refine GeomKind74Frame.update ?_ (by omega) (by omega))))

@[expose] public def GeomKindInv74 {w : ℕ} (C n I KA : ℕ) (point : Fin n → ℝ × ℝ) (m0 : Mem w)
    (i : ℕ) (m : Mem w) : Prop :=
  i ≤ n ∧ GeomKind74Frame C KA n m0 m ∧ Holds m C i ∧ Holds m (C + 1) (I + 1 + 2 * (n - i)) ∧
  Holds m (C + 2) (KA + (n - i)) ∧
  ∀ v : Fin n, (v : ℕ) < n - i → Holds m (KA + v) (pointKind point v)

public theorem geomKindBody74_step {w C n I KA : ℕ} {point : Fin n → ℝ × ℝ} {m0 : Mem w}
    (ctrl : C + 6 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KA) (top : KA + n ≤ 2 ^ w)
    (input : InputAt m0 I point) (i : ℕ) (m : Mem w)
    (inv : GeomKindInv74 C n I KA point m0 (i + 1) m) :
    MemSpec (geomKindBody74 C) m fun k m' ↦ GeomKindInv74 C n I KA point m0 i m' ∧ k ≤ 59 := by
  obtain ⟨hi, fr, cC, cP, cQ, kinds⟩ := inv
  have hj : n - (i + 1) < n := by omega
  have xC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) =
      some (.real (point ⟨n - (i + 1), hj⟩).1) := by
    rw [fr (I + 1 + 2 * (n - (i + 1))) (by omega) (by omega) (by omega)]
    exact inputAt_point_fst input ⟨n - (i + 1), hj⟩
  have yC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
      some (.real (point ⟨n - (i + 1), hj⟩).2) := by
    rw [fr (I + 1 + 2 * (n - (i + 1)) + 1) (by omega) (by omega) (by omega)]
    exact inputAt_point_snd input ⟨n - (i + 1), hj⟩
  unfold geomKindBody74
  mstep pointCell74_spec (q := point ⟨n - (i + 1), hj⟩) cP xC yC
  mstep kindCell74_spec (cell := halfUnitCell (point ⟨n - (i + 1), hj⟩)) (by cell_read [Holds])
    (by cell_read [Holds])
  mstep storeWordDeref_spec (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mlast subConstCell_spec (by cell_read [Holds])
  have e1 : I + 1 + 2 * (n - (i + 1)) + 2 = I + 1 + 2 * (n - i) := by omega
  have e2 : KA + (n - (i + 1)) + 1 = KA + (n - i) := by omega
  refine ⟨⟨by omega, by kframe, by cell_read [Holds, Nat.add_sub_cancel],
    by cell_read [Holds, e1], by cell_read [Holds, e2], ?_⟩, by omega⟩
  intro v hv
  rcases Nat.lt_or_ge (v : ℕ) (n - (i + 1)) with lt | ge
  · have old := kinds v lt
    cell_read [Holds]
  · have hv' : v = ⟨n - (i + 1), hj⟩ := Fin.ext (by simp only; omega)
    subst hv'
    show Holds _ (KA + (n - (i + 1))) _
    cell_read [Holds, pointKind_eq_cell]

public theorem geomKindLoop74 {w C n I KA : ℕ} {point : Fin n → ℝ × ℝ} {m0 m : Mem w}
    (ctrl : C + 6 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KA) (top : KA + n ≤ 2 ^ w)
    (input : InputAt m0 I point) (start : GeomKindInv74 C n I KA point m0 n m) :
    MemSpec (whileCell C (geomKindBody74 C)) m fun k m' ↦
      GeomKindInv74 C n I KA point m0 0 m' ∧ k ≤ 63 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 59) (GeomKindInv74 C n I KA point m0)
    (by omega) (fun i m h ↦ ⟨by have := h.1; omega, h.2.2.1⟩)
    (fun i m h ↦ geomKindBody74_step ctrl lowI hiI top input i m h) start) ?_
  rintro k m' ⟨h, hk⟩
  exact ⟨h, by omega⟩

public theorem geomKind74_spec {w C n I S : ℕ} {point : Fin n → ℝ × ℝ} {m : Mem w}
    (ctrl : C + 6 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ S + stVec n 0)
    (top : S + stVec n 0 + n ≤ 2 ^ w)
    (nCell : Holds m dir74N n) (iCell : Holds m (dir74Base .input) I)
    (sCell : Holds m (dir74Base .staticData) S) (input : InputAt m I point) :
    MemSpec (geomKind74 C) m fun k m' ↦
      (∀ v : Fin n, Holds m' (S + stVec n 0 + v) (pointKind point v)) ∧
      GeomKind74Frame C (S + stVec n 0) n m m' ∧ k ≤ 63 * (n + 1) := by
  have hN : dir74N = 193 := rfl
  have hI : dir74Base .input = 225 := rfl
  have hS : dir74Base .staticData = 227 := rfl
  have h16 : stVec n 0 = 16 := by unfold stVec; omega
  generalize hK : S + stVec n 0 = KA at hiI top ⊢
  unfold geomKind74
  mstep addConstCell_spec iCell
  mstep copyWordCell_spec (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep copyWordCell_spec (by cell_read [Holds])
  have e0 : I + 1 + 2 * (n - n) = I + 1 := by omega
  have eQ : S + 16 = KA + (n - n) := by omega
  refine MemSpec.mono (geomKindLoop74 (m0 := m) ctrl lowI hiI top input
    ⟨le_rfl, by kframe, by cell_read [Holds], by cell_read [Holds, e0],
      by cell_read [Holds, eQ], fun v hv ↦ absurd hv (by omega)⟩) ?_
  rintro k m' ⟨⟨-, fr, -, -, -, kinds⟩, hk⟩
  exact ⟨fun v ↦ kinds v (by omega), fr, by omega⟩

public theorem geomKind74_spec_word {n C Δ : ℕ} {point : Fin n → ℝ × ℝ}
    {m : Mem (wordWidth 96 n)} (ctrl : C + 6 ≤ 192) (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) point) :
    MemSpec (geomKind74 C) m fun k m' ↦
      (∀ v : Fin n, Holds m' (regionBase n .staticData + stVec n 0 + v) (pointKind point v)) ∧
      GeomKind74Frame C (regionBase n .staticData + stVec n 0) n m m' ∧
      k ≤ 63 * (n + 1) := by
  obtain ⟨dn, -, -, -, db⟩ := dir
  have low := low_le_seg n
  have sfit := static74_fits n
  obtain ⟨hin, -, hst, hbw, -⟩ := static74_bases n
  have cell := static74_cell_lt (stVec_lt (n := n) (k := 0) (i := n) (by omega) le_rfl)
  have h16 : stVec n 0 = 16 := by unfold stVec; omega
  refine geomKind74_spec ctrl ?_ ?_ ?_ dn (db .input) (db .staticData) input
  · omega
  · omega
  · omega

public theorem geomKind74_spec_ctx {n C : ℕ} {ctx : Section74Context n}
    {m : Mem (wordWidth 96 n)} (ctrl : C + 6 ≤ 192) (dir : Dir74 m n ctx.Δ)
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ)
    (input : InputAt m (regionBase n .input) ctx.point) :
    MemSpec (geomKind74 C) m fun k m' ↦
      (∀ v : Fin n, Holds m' (regionBase n .staticData + stVec n 0 + v) (ctx.kind v)) ∧
      GeomKind74Frame C (regionBase n .staticData + stVec n 0) n m m' ∧
      k ≤ 63 * (n + 1) := by
  have hk : ctx.kind = pointKind ctx.point := congrArg Section74Context.kind paper
  rw [hk]
  exact geomKind74_spec_word ctrl dir input

public theorem GeomKind74Frame.same_dir {w C KA n : ℕ} {m m' : Mem w}
    (h : GeomKind74Frame C KA n m m') (ctrl : C + 6 ≤ 192) (hKA : cstackBase ≤ KA) :
    Same low74Dir cstackBase m m' := by
  unfold low74Dir cstackBase at *
  exact h.same (by omega) (by omega)

public theorem GeomKind74Frame.dir74 {w C KA n n' Δ : ℕ} {m m' : Mem w}
    (h : GeomKind74Frame C KA n m m') (ctrl : C + 6 ≤ 192) (hKA : cstackBase ≤ KA)
    (fits : cstackBase ≤ 2 ^ w) (d : Dir74 m n' Δ) : Dir74 m' n' Δ :=
  d.of_same (h.same_dir ctrl hKA) fits

public theorem GeomKind74Frame.same_regions {n C : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : GeomKind74Frame C (regionBase n .staticData + stVec n 0) n m m') (ctrl : C + 6 ≤ 192) :
    Same (regionBase n .input) (regionBase n .staticData + stVec n 0) m m' ∧
      Same (regionBase n .staticData + stVec n 0 + n) (2 ^ wordWidth 96 n) m m' := by
  have low := low_le_seg n
  obtain ⟨hin, -, hst, -, -⟩ := static74_bases n
  exact ⟨h.same (by omega) (by omega), h.same (by omega) (by omega)⟩

#print axioms kindReal_eq_typeIndex
#print axioms pointKind_eq_cell
#print axioms kindCell74_exec
#print axioms kindCell74_spec
#print axioms GeomKind74Frame.refl
#print axioms GeomKind74Frame.trans
#print axioms GeomKind74Frame.update
#print axioms GeomKind74Frame.same
#print axioms geomKindBody74_step
#print axioms geomKindLoop74
#print axioms geomKind74_spec
#print axioms geomKind74_spec_word
#print axioms geomKind74_spec_ctx
#print axioms GeomKind74Frame.same_dir
#print axioms GeomKind74Frame.dir74
#print axioms GeomKind74Frame.same_regions

end BaselineAudit
