module

public import BeyondImp035PartitionAudit
public import Small74LoopAudit
public import Global74RoundDriverAudit
public import BeyondImp033NPSafeAudit

namespace BeyondImp035Flags

open BaselineAudit UDG.Ram BeyondImp035Partition

@[expose] public def smTest35 : Stmt :=
  .seq smTest
  (.seq (addConstCell 184 193 1)
  (.seq (bumpCell 184 183 184 2)
  (.seq (bumpCell 184 184 180 1)
  (.seq (derefWordCell 184 0 185)
  (.seq (wordOpCell .lt 185 185 196)
        (order74OpCells .mul 187 187 185))))))

@[expose] public def rdFlag35 : Stmt :=
  .seq (addConstCell 157 193 1)
  (.seq (bumpCell 158 227 157 12)
  (.seq (bumpCell 158 158 178 1)
  (.seq (derefWordCell 158 16 159)
  (.seq (bumpCell 158 158 157 2)
  (.seq (derefWordCell 158 16 158)
  (.seq (order74OpCells .le 158 196 158)
  (.seq (storeConstCell 3 157)
  (.seq (subCells 157 157 158)
        (order74OpCells .le 150 157 159)))))))))

section specs

variable {w : ℕ}

public theorem bitWord_eq_ofNat (b : Bool) : bitWord w b = BitVec.ofNat w (if b then 1 else 0) := by
  cases b <;> rfl

public theorem smTest35_spec_gen {FB N j f b D : ℕ} {m : Mem w} (fits : 256 ≤ 2 ^ w)
    (addr : FB + 2 * (N + 1) + j < 2 ^ w) (lo : 188 ≤ FB + j) (hf : f ≤ 3)
    (hb : b < 2 ^ w) (hD : D < 2 ^ w)
    (c183 : Holds m 183 FB) (c180 : Holds m 180 j) (c193 : Holds m 193 N)
    (c196 : Holds m 196 D) (cf : Holds m (FB + j) f) (cb : Holds m (FB + 2 * (N + 1) + j) b) :
    MemSpec smTest35 m fun k m' ↦
      Holds m' 187 (if f % 2 = 0 ∧ b < D then 1 else 0) ∧
      FrameOn (fun x ↦ 184 ≤ x ∧ x < 188) m m' ∧ k = 80 := by
  unfold smTest35
  refine MemSpec.bind (smTest_spec fits (by omega) lo hf c183 c180 cf) ?_
  rintro k1 m1 ⟨⟨bb, c187, hbb⟩, f1, rfl⟩
  have r193 : Holds m1 193 N := c193.frameOn f1 (by omega) (by omega)
  have r183 : Holds m1 183 FB := c183.frameOn f1 (by omega) (by omega)
  have r180 : Holds m1 180 j := c180.frameOn f1 (by omega) (by omega)
  have r196 : Holds m1 196 D := c196.frameOn f1 (by omega) (by omega)
  have rb : Holds m1 (FB + 2 * (N + 1) + j) b := cb.frameOn f1 (by omega) (by omega)
  have r187 : Holds m1 187 (if bb then 1 else 0) := by
    rw [Holds, c187, bitWord_eq_ofNat]
  mstep addConstCell_spec (dst := 184) (k := 1) r193
  mstep bumpCell_spec (dst := 184) (mult := 2) (a := FB) (b := N + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 184) (mult := 1) (a := FB + 2 * (N + 1)) (b := j) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (dst := 185) (off := 0) (p := FB + 2 * (N + 1) + 1 * j)
    (by cell_read) (by vr_read rb)
  mstep wordOpCell_spec (op := .lt) (dst := 185) (by cell_read) (by cell_read)
    (evalWordBinary_lt_ofNat (w := w) (a := b) (b := D) hb hD)
  mlast order74MulCells_spec (dst := 187) (a := if bb then 1 else 0)
    (b := if decide (b < D) then 1 else 0) (by cell_read) (by cell_read [bitWord_eq_ofNat])
  refine ⟨?_, by vr_frame, by omega⟩
  simp only [Holds, cellUpdate_same]
  refine holds_word_congr ?_
  by_cases h1 : f % 2 = 0 <;> by_cases h2 : b < D <;> cases bb <;> simp_all

public theorem smTest35_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (hΔ : ctx.Δ ≤ n) (p : Fin L.count)
    (c183 : Holds m 183 (regionBase n .staticData + 12 * (n + 1) + 16))
    (c180 : Holds m 180 p) :
    MemSpec smTest35 m fun k m' ↦
      Holds m' 187 (if Small35 L ctx.Δ p then 1 else 0) ∧
      FrameOn (fun x ↦ 184 ≤ x ∧ x < 188) m m' ∧ k = 80 := by
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  have big : 16 * n + 64 ≤ seg n := by nlinarith
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  have cn := h.valid.count_le
  have bn := h.valid.B_le
  have pl := p.isLt
  obtain ⟨dN, -, -, dD, -⟩ := h.dirs.dir
  have hflag : Holds m (regionBase n .staticData + 12 * (n + 1) + 16 + p)
      (L.pieceFlags ctx p) := by
    have := h.pFlags p
    rwa [show regionBase n .staticData + stVec n 12 + (p : ℕ) =
      regionBase n .staticData + 12 * (n + 1) + 16 + p by unfold stVec; omega] at this
  have hbd : Holds m (regionBase n .staticData + 12 * (n + 1) + 16 + 2 * (n + 1) + p)
      (L.pieceBdCount p) := by
    have := h.pBdCount p
    rwa [show regionBase n .staticData + stVec n 14 + (p : ℕ) =
      regionBase n .staticData + 12 * (n + 1) + 16 + 2 * (n + 1) + p by
        unfold stVec; omega] at this
  have bdle : L.pieceBdCount p ≤ n := by
    rw [L.pieceBdCount_eq]
    exact ((Finset.card_le_univ _).trans (by simp)).trans bn
  refine MemSpec.mono (smTest35_spec_gen (N := n) (by omega) (by omega) (by omega)
    (pieceFlags_le_three ctx L p) (by omega) (by omega) c183 c180 dN dD hflag hbd) ?_
  rintro k m' ⟨h187, F, hk⟩
  refine ⟨?_, F, hk⟩
  have e := small35_iff_flag ctx L p
  by_cases hs : Small35 L ctx.Δ p
  · rw [ite_eq_left hs]
    rw [ite_eq_left (e.mp hs)] at h187
    exact h187
  · rw [ite_eq_right hs]
    rw [ite_eq_right (fun hh ↦ hs (e.mpr hh))] at h187
    exact h187

public theorem rdFlag35_spec_gen {m : Mem w} {n S p f b D : ℕ} (big : 256 < 2 ^ w)
    (hS : 256 ≤ S) (fit : S + 14 * (n + 1) + p + 16 < 2 ^ w) (ff : f < 2 ^ w)
    (fb : b < 2 ^ w) (fD : D < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cp : Holds m 178 p) (cD : Holds m 196 D)
    (cf : Holds m (S + 12 * (n + 1) + p + 16) f) (cb : Holds m (S + 14 * (n + 1) + p + 16) b) :
    MemSpec rdFlag35 m fun k m' ↦
      Holds m' 150 (if 3 - (if D ≤ b then 1 else 0) ≤ f then 1 else 0) ∧
      FrameOn (fun a ↦ a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) m m' ∧ k = 80 := by
  have cb' : Holds m (S + 12 * (n + 1) + p + 2 * (n + 1) + 16) b := by
    rwa [show S + 12 * (n + 1) + p + 2 * (n + 1) + 16 = S + 14 * (n + 1) + p + 16 by ring]
  have xle : (if D ≤ b then 1 else 0) ≤ 1 := by split_ifs <;> omega
  unfold rdFlag35
  mstep addConstCell_spec (dst := 157) (k := 1) (a := n) cn
  mstep bumpCell_spec (dst := 158) (mult := 12) (a := S) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 158) (mult := 1) (a := S + 12 * (n + 1)) (b := p) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (dst := 159) (off := 16) (p := S + 12 * (n + 1) + p) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 158) (mult := 2) (a := S + 12 * (n + 1) + p) (b := n + 1)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (dst := 158) (off := 16) (p := S + 12 * (n + 1) + p + 2 * (n + 1))
    (by cell_read) (by vr_read cb')
  mstep piece74LeCells_spec (dst := 158) (aSlot := 196) (bSlot := 158) (a := D) (b := b)
    (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 3) (dst := 157)
  mstep subCells_spec (dst := 157) (aSlot := 157) (bSlot := 158) (a := 3)
    (b := if D ≤ b then 1 else 0) (by cell_read) (by cell_read) (bLt := by omega)
    (le := by omega)
  mlast piece74LeCells_spec (dst := 150) (aSlot := 157) (bSlot := 159)
    (a := 3 - (if D ≤ b then 1 else 0)) (b := f) (by cell_read) (by cell_read) (aLt := by omega)
  exact ⟨by vr_read, by vr_frame, by omega⟩

public theorem rdFlag35_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (hΔ : ctx.Δ ≤ n) (p : Fin L.count)
    (c178 : Holds m 178 p) :
    MemSpec rdFlag35 m fun k m' ↦
      Holds m' 150 (if p ∈ selected35 ctx L then 1 else 0) ∧
      FrameOn (fun a ↦ a = 150 ∨ a = 157 ∨ a = 158 ∨ a = 159) m m' ∧ k = 80 := by
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  have big : 16 * n + 64 ≤ seg n := by nlinarith
  have low := low_le_seg n
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have cn := h.valid.count_le
  have bn := h.valid.B_le
  have pl := p.isLt
  obtain ⟨dN, -, -, dD, dB⟩ := h.dirs.dir
  have d227 : Holds m 227 (regionBase n .staticData) := dB .staticData
  have hflag : Holds m (regionBase n .staticData + 12 * (n + 1) + p + 16)
      (L.pieceFlags ctx p) := by
    have := h.pFlags p
    rwa [show regionBase n .staticData + stVec n 12 + (p : ℕ) =
      regionBase n .staticData + 12 * (n + 1) + p + 16 by unfold stVec; omega] at this
  have hbd : Holds m (regionBase n .staticData + 14 * (n + 1) + p + 16)
      (L.pieceBdCount p) := by
    have := h.pBdCount p
    rwa [show regionBase n .staticData + stVec n 14 + (p : ℕ) =
      regionBase n .staticData + 14 * (n + 1) + p + 16 by unfold stVec; omega] at this
  have bdle : L.pieceBdCount p ≤ n := by
    rw [L.pieceBdCount_eq]
    exact ((Finset.card_le_univ _).trans (by simp)).trans bn
  have fle := pieceFlags_le_three ctx L p
  refine MemSpec.mono (rdFlag35_spec_gen (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) dN d227 c178 dD hflag hbd) ?_
  rintro k m' ⟨h150, F, hk⟩
  refine ⟨?_, F, hk⟩
  have e := mem_selected35_iff_flag ctx L p
  by_cases hs : p ∈ selected35 ctx L
  · rw [ite_eq_left hs]
    rw [ite_eq_left (e.mp hs)] at h150
    exact h150
  · rw [ite_eq_right hs]
    rw [ite_eq_right (fun hh ↦ hs (e.mpr hh))] at h150
    exact h150

end specs

public theorem smTest35_realFree : smTest35.RealFree = true := rfl

public theorem rdFlag35_realFree : rdFlag35.RealFree = true := rfl

public theorem smTest35_gCheck : smTest35.gCheck (fun _ ↦ false, fun _ ↦ false) = true := by
  decide

public theorem rdFlag35_gCheck : rdFlag35.gCheck (fun _ ↦ false, fun _ ↦ false) = true := by
  decide

public theorem smTest35_safe {w : ℕ} {U : Catalogue w} {m : Mem w} : SafeAtG U smTest35 m :=
  SafeAtG.of_realFree_check smTest35_realFree smTest35_gCheck

public theorem rdFlag35_safe {w : ℕ} {U : Catalogue w} {m : Mem w} : SafeAtG U rdFlag35 m :=
  SafeAtG.of_realFree_check rdFlag35_realFree rdFlag35_gCheck

end BeyondImp035Flags

#print axioms BeyondImp035Flags.bitWord_eq_ofNat
#print axioms BeyondImp035Flags.smTest35_spec_gen
#print axioms BeyondImp035Flags.smTest35_spec
#print axioms BeyondImp035Flags.rdFlag35_spec_gen
#print axioms BeyondImp035Flags.rdFlag35_spec
#print axioms BeyondImp035Flags.smTest35_realFree
#print axioms BeyondImp035Flags.rdFlag35_realFree
#print axioms BeyondImp035Flags.smTest35_gCheck
#print axioms BeyondImp035Flags.rdFlag35_gCheck
#print axioms BeyondImp035Flags.smTest35_safe
#print axioms BeyondImp035Flags.rdFlag35_safe
