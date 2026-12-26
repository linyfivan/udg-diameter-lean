module

public import BeyondImp036OrdBuildAudit
public import BeyondImp033NPOrdSafeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Sparse

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild

section Pre

variable {n : ℕ} (L : StaticData74 n) (D : ℕ)

@[expose] public def sparsePre36 {K : ℕ} (u : Fin K → Fin n) (i : ℕ) : List (Fin n) :=
  ((List.ofFn u).take i).filter fun s => decide (SparseCentre L D s)

public theorem sparsePre36_zero {K : ℕ} (u : Fin K → Fin n) : sparsePre36 L D u 0 = [] := by
  simp [sparsePre36]

public theorem sparsePre36_full {K : ℕ} (u : Fin K → Fin n) :
    sparsePre36 L D u K = sparseSample36 L D u := by
  unfold sparsePre36 sparseSample36
  rw [List.take_of_length_le (by simp)]

public theorem sparsePre36_succ {K : ℕ} (u : Fin K → Fin n) {i : ℕ} (hi : i < K) :
    sparsePre36 L D u (i + 1) = sparsePre36 L D u i ++
      (if SparseCentre L D (u ⟨i, hi⟩) then [u ⟨i, hi⟩] else []) := by
  unfold sparsePre36
  rw [List.take_add_one, List.filter_append]
  congr 1
  rw [List.getElem?_ofFn]
  simp only [hi, ↓reduceDIte, Option.toList_some]
  by_cases h : SparseCentre L D (u ⟨i, hi⟩) <;> simp [h]

public theorem sparsePre36_length_le {K : ℕ} (u : Fin K → Fin n) (i : ℕ) :
    (sparsePre36 L D u i).length ≤ i := by
  unfold sparsePre36
  exact (List.length_filter_le _ _).trans (by simp)

public theorem sparsePre36_length_succ {K : ℕ} (u : Fin K → Fin n) {i : ℕ} (hi : i < K) :
    (sparsePre36 L D u (i + 1)).length = (sparsePre36 L D u i).length +
      (if SparseCentre L D (u ⟨i, hi⟩) then 1 else 0) := by
  rw [sparsePre36_succ L D u hi]
  by_cases h : SparseCentre L D (u ⟨i, hi⟩) <;> simp [h]

public theorem sparsePre36_getElem_lt {K : ℕ} (u : Fin K → Fin n) {i k : ℕ} (hi : i < K)
    (hk : k < (sparsePre36 L D u i).length) (hk' : k < (sparsePre36 L D u (i + 1)).length) :
    (sparsePre36 L D u (i + 1))[k] = (sparsePre36 L D u i)[k] := by
  simp only [sparsePre36_succ L D u hi]
  exact List.getElem_append_left hk

public theorem sparsePre36_getElem_new {K : ℕ} (u : Fin K → Fin n) {i : ℕ} (hi : i < K)
    (hs : SparseCentre L D (u ⟨i, hi⟩))
    (hk : (sparsePre36 L D u i).length < (sparsePre36 L D u (i + 1)).length) :
    (sparsePre36 L D u (i + 1))[(sparsePre36 L D u i).length] = u ⟨i, hi⟩ := by
  simp only [sparsePre36_succ L D u hi, hs, ↓reduceIte]
  simp

public theorem bdIndexSucc_le (v : Fin n) : L.bdIndexSucc v ≤ L.B := by
  unfold StaticData74.bdIndexSucc
  split_ifs with h
  · have := (Classical.choose h).isLt
    omega
  · omega

public theorem groupSize_le (g : Fin L.G) : L.groupSize g ≤ n := by
  unfold StaticData74.groupSize
  exact (Finset.card_filter_le _ _).trans (by simp)

public theorem sparseFlag36_iff (v : Fin n) :
    L.bdIndexSucc v + (if n < L.groupSize (L.grpOf v) * D ^ 2 then 1 else 0) < 1 ↔
      SparseCentre L D v := by
  unfold SparseCentre DenseGrp
  rw [← L.bdIndexSucc_pos_iff]
  split_ifs <;> omega

end Pre

section Prog

@[expose] public def sf36Init : Stmt :=
  .seq (copyWordCell 198 40) (.seq (copyWordCell 213 41)
  (.seq (bumpCell 42 212 193 6) (.seq (addConstCell 42 42 64)
  (.seq (bumpCell 43 227 193 2) (.seq (addConstCell 43 43 18)
  (.seq (bumpCell 44 227 193 5) (.seq (addConstCell 44 44 21)
  (.seq (bumpCell 45 227 193 18) (.seq (addConstCell 45 45 34)
  (.seq (storeConstCell 1 55) (copyWordCell 42 189)))))))))))

@[expose] public def sf36Body : Stmt :=
  .seq (derefWordCell 41 0 46) (.seq (bumpCell 47 43 46 1) (.seq (derefWordCell 47 0 48)
  (.seq (bumpCell 47 44 46 1) (.seq (derefWordCell 47 0 49)
  (.seq (bumpCell 47 45 49 1) (.seq (derefWordCell 47 0 50)
  (.seq (mulCells 51 50 198) (.seq (wordOpCells .lt 52 193 51)
  (.seq (bumpCell 53 48 52 1) (.seq (wordOpCells .lt 54 53 55)
  (.seq (storeWordDeref 46 42 0) (.seq (bumpCell 42 42 54 1)
  (.seq (addConstCell 41 41 1) (subConstCell 40 40 1))))))))))))))

@[expose] public def sparseFilter36 : Stmt :=
  .seq sf36Init (.seq (whileCell 40 sf36Body) (subCells 190 42 189))

end Prog

section Loop

variable {n : ℕ}

@[expose] public def SfInv36 (L : StaticData74 n) (D : ℕ) (u : Fin (D ^ 2) → Fin n)
    (DR B SB : ℕ) (m₀ : Mem (wordWidth 96 n)) (r : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ D ^ 2 ∧ Holds m 40 r ∧ Holds m 41 (DR + (D ^ 2 - r)) ∧
    Holds m 42 (B + (sparsePre36 L D u (D ^ 2 - r)).length) ∧
    Holds m 43 (SB + stVec n 2) ∧ Holds m 44 (SB + stVec n 5) ∧ Holds m 45 (SB + stVec n 18) ∧
    Holds m 55 1 ∧
    (∀ k (hk : k < (sparsePre36 L D u (D ^ 2 - r)).length),
      Holds m (B + k) ((sparsePre36 L D u (D ^ 2 - r))[k]).val) ∧
    FrameOn (fun a ↦ (40 ≤ a ∧ a < 60) ∨ (B ≤ a ∧ a < B + n)) m₀ m

set_option maxHeartbeats 8000000 in

public theorem sf36Body_spec {L : StaticData74 n} {D : ℕ} {u : Fin (D ^ 2) → Fin n}
    {DR B SB : ℕ} {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (hSB : 256 ≤ SB) (hstat : SB + stVec n 44 ≤ DR) (hdr : DR + D ^ 2 ≤ B)
    (fit : B + n < 2 ^ wordWidth 96 n) (hDn : D ^ 2 ≤ n) (hsq : n * n < 2 ^ wordWidth 96 n)
    (hB : L.B ≤ n) (hG : L.G ≤ n)
    (draws : ∀ i : Fin (D ^ 2), Holds m₀ (DR + i) (u i))
    (bd : ∀ v : Fin n, Holds m₀ (SB + stVec n 2 + v) (L.bdIndexSucc v))
    (gr : ∀ v : Fin n, Holds m₀ (SB + stVec n 5 + v) (L.grpOf v))
    (gs : ∀ g : Fin L.G, Holds m₀ (SB + stVec n 18 + g) (L.groupSize g))
    (c193 : Holds m₀ 193 n) (c198 : Holds m₀ 198 (D ^ 2))
    (inv : SfInv36 L D u DR B SB m₀ (r + 1) m) :
    MemSpec sf36Body m fun k m' ↦ SfInv36 L D u DR B SB m₀ r m' ∧ k ≤ 108 := by
  obtain ⟨hr, c40, c41, c42, c43, c44, c45, c55, words, F⟩ := inv
  have hb := word_big n
  have e2 : stVec n 2 = 2 * n + 18 := by unfold stVec; ring
  have e5 : stVec n 5 = 5 * n + 21 := by unfold stVec; ring
  have e18 : stVec n 18 = 18 * n + 34 := by unfold stVec; ring
  have e44 : stVec n 44 = 44 * n + 60 := by unfold stVec; ring
  have hi : D ^ 2 - (r + 1) < D ^ 2 := by omega
  have ei : D ^ 2 - r = D ^ 2 - (r + 1) + 1 := by omega
  have hv := (u ⟨_, hi⟩).isLt
  have hg := (L.grpOf (u ⟨_, hi⟩)).isLt
  have hlen_le := sparsePre36_length_le L D u (D ^ 2 - (r + 1))
  have Wd : ∀ a, 60 ≤ a → a < B → ¬ ((40 ≤ a ∧ a < 60) ∨ (B ≤ a ∧ a < B + n)) := by
    intro a h1 h2; omega
  have dv : Holds m (DR + (D ^ 2 - (r + 1))) (u ⟨_, hi⟩) :=
    holds_frame F (draws ⟨_, hi⟩) (by omega) (Wd _ (by omega) (by omega))
  have bv : Holds m (SB + stVec n 2 + (u ⟨_, hi⟩ : ℕ)) (L.bdIndexSucc (u ⟨_, hi⟩)) :=
    holds_frame F (bd _) (by omega) (Wd _ (by omega) (by omega))
  have gv : Holds m (SB + stVec n 5 + (u ⟨_, hi⟩ : ℕ)) (L.grpOf (u ⟨_, hi⟩)) :=
    holds_frame F (gr _) (by omega) (Wd _ (by omega) (by omega))
  have sv : Holds m (SB + stVec n 18 + (L.grpOf (u ⟨_, hi⟩) : ℕ))
      (L.groupSize (L.grpOf (u ⟨_, hi⟩))) :=
    holds_frame F (gs _) (by omega) (Wd _ (by omega) (by omega))
  have n193 : Holds m 193 n := holds_frame F c193 (by omega) (by omega)
  have n198 : Holds m 198 (D ^ 2) := holds_frame F c198 (by omega) (by omega)
  have hbdle : L.bdIndexSucc (u ⟨_, hi⟩) ≤ n := (bdIndexSucc_le L _).trans hB
  have hgs : L.groupSize (L.grpOf (u ⟨_, hi⟩)) ≤ n := groupSize_le L _
  have hprod : L.groupSize (L.grpOf (u ⟨_, hi⟩)) * D ^ 2 ≤ n * n := Nat.mul_le_mul hgs hDn
  have fn : n < 2 ^ wordWidth 96 n := by omega
  have fp : L.groupSize (L.grpOf (u ⟨_, hi⟩)) * D ^ 2 < 2 ^ wordWidth 96 n := by omega
  have hdn1 : (if n < L.groupSize (L.grpOf (u ⟨_, hi⟩)) * D ^ 2 then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have ff : L.bdIndexSucc (u ⟨_, hi⟩) +
      1 * (if n < L.groupSize (L.grpOf (u ⟨_, hi⟩)) * D ^ 2 then 1 else 0) <
      2 ^ wordWidth 96 n := by omega
  have f1 : (1 : ℕ) < 2 ^ wordWidth 96 n := by omega
  have hflag : (if L.bdIndexSucc (u ⟨_, hi⟩) +
      (if n < L.groupSize (L.grpOf (u ⟨_, hi⟩)) * D ^ 2 then 1 else 0) < 1 then 1 else 0) =
      (if SparseCentre L D (u ⟨_, hi⟩) then 1 else 0) :=
    if_congr (sparseFlag36_iff L D _) rfl rfl
  have hlen := sparsePre36_length_succ L D u hi
  unfold Holds at c40 c41 c42 c43 c44 c45 c55 dv bv gv sv n193 n198
  unfold sf36Body
  mstep derefWordCell_spec (off := 0) (dst := 46) (p := DR + (D ^ 2 - (r + 1))) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 47) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 48) (p := SB + stVec n 2 + (u ⟨_, hi⟩ : ℕ))
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 47) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 49) (p := SB + stVec n 5 + (u ⟨_, hi⟩ : ℕ))
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 47) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 50)
    (p := SB + stVec n 18 + (L.grpOf (u ⟨_, hi⟩) : ℕ)) (by cell_read) (by cell_read)
  mstep mulCells_spec (dst := 51) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 52) (by cell_read) (by cell_read) (eval_lt_ofNat fn fp)
  mstep bumpCell_spec (mult := 1) (dst := 53) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 54) (by cell_read) (by cell_read) (eval_lt_ofNat ff f1)
  mstep storeWordDeref_spec (off := 0)
    (p := B + (sparsePre36 L D u (D ^ 2 - (r + 1))).length) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 42) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 41) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 40) (k := 1) (by cell_read)) ?_
  intro c m' h
  obtain ⟨hc, hm⟩ := h
  subst hc
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [hm]; unfold Holds
    simp (disch := omega) only [cellUpdate_same]
    exact holds_word_congr (by omega)
  · rw [hm]; unfold Holds
    simp (disch := omega) only [cellUpdate_other, cellUpdate_same]
    exact holds_word_congr (by omega)
  · rw [hm, ei]; unfold Holds
    simp (disch := omega) only [cellUpdate_other, cellUpdate_same]
    exact holds_word_congr (by rw [hflag, hlen]; split_ifs <;> omega)
  · rw [hm]; unfold Holds
    simp (disch := omega) only [cellUpdate_other]
    exact c43
  · rw [hm]; unfold Holds
    simp (disch := omega) only [cellUpdate_other]
    exact c44
  · rw [hm]; unfold Holds
    simp (disch := omega) only [cellUpdate_other]
    exact c45
  · rw [hm]; unfold Holds
    simp (disch := omega) only [cellUpdate_other]
    exact c55
  · rw [ei]
    intro k hk
    by_cases hlt : k < (sparsePre36 L D u (D ^ 2 - (r + 1))).length
    · rw [sparsePre36_getElem_lt L D u hi hlt hk, hm]
      have w := words k hlt
      unfold Holds at w ⊢
      simp (disch := omega) only [cellUpdate_other]
      exact w
    · have hs : SparseCentre L D (u ⟨_, hi⟩) := by
        by_contra hs
        rw [hlen] at hk
        simp only [hs, ↓reduceIte] at hk
        omega
      have ek : k = (sparsePre36 L D u (D ^ 2 - (r + 1))).length := by
        rw [hlen] at hk
        simp only [hs, ↓reduceIte] at hk
        omega
      subst ek
      rw [sparsePre36_getElem_new L D u hi hs hk, hm]
      unfold Holds
      simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero]
  · rw [hm]
    vr_frame

public theorem sf36Loop_spec {L : StaticData74 n} {D : ℕ} {u : Fin (D ^ 2) → Fin n}
    {DR B SB : ℕ} {m₀ : Mem (wordWidth 96 n)}
    (hSB : 256 ≤ SB) (hstat : SB + stVec n 44 ≤ DR) (hdr : DR + D ^ 2 ≤ B)
    (fit : B + n < 2 ^ wordWidth 96 n) (hDn : D ^ 2 ≤ n) (hsq : n * n < 2 ^ wordWidth 96 n)
    (hB : L.B ≤ n) (hG : L.G ≤ n)
    (draws : ∀ i : Fin (D ^ 2), Holds m₀ (DR + i) (u i))
    (bd : ∀ v : Fin n, Holds m₀ (SB + stVec n 2 + v) (L.bdIndexSucc v))
    (gr : ∀ v : Fin n, Holds m₀ (SB + stVec n 5 + v) (L.grpOf v))
    (gs : ∀ g : Fin L.G, Holds m₀ (SB + stVec n 18 + g) (L.groupSize g))
    (c193 : Holds m₀ 193 n) (c198 : Holds m₀ 198 (D ^ 2))
    (c40 : Holds m₀ 40 (D ^ 2)) (c41 : Holds m₀ 41 DR) (c42 : Holds m₀ 42 B)
    (c43 : Holds m₀ 43 (SB + stVec n 2)) (c44 : Holds m₀ 44 (SB + stVec n 5))
    (c45 : Holds m₀ 45 (SB + stVec n 18)) (c55 : Holds m₀ 55 1) :
    MemSpec (whileCell 40 sf36Body) m₀ fun k m' ↦
      Holds m' 42 (B + (sparseSample36 L D u).length) ∧
      (∀ k (hk : k < (sparseSample36 L D u).length),
        Holds m' (B + k) ((sparseSample36 L D u)[k]).val) ∧
      FrameOn (fun a ↦ (40 ≤ a ∧ a < 60) ∨ (B ≤ a ∧ a < B + n)) m₀ m' ∧
      k ≤ 112 * D ^ 2 + 3 := by
  have hb := word_big n
  refine MemSpec.mono (MemSpec.countdown_const (c := 108)
    (SfInv36 L D u DR B SB m₀) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ sf36Body_spec hSB hstat hdr fit hDn hsq hB hG draws bd gr gs c193 c198 h)
    (N := D ^ 2) ?_) ?_
  · refine ⟨le_rfl, c40, ?_, ?_, c43, c44, c45, c55, ?_, fun _ _ _ ↦ rfl⟩
    · rw [Nat.sub_self, Nat.add_zero]; exact c41
    · rw [Nat.sub_self, sparsePre36_zero]; simpa using c42
    · intro k hk
      rw [Nat.sub_self, sparsePre36_zero] at hk
      simp at hk
  · rintro k m' ⟨⟨-, -, -, w42, -, -, -, -, words, F⟩, hk⟩
    rw [Nat.sub_zero, sparsePre36_full] at w42 words
    exact ⟨w42, words, F, by omega⟩

end Loop

section Filter

variable {n : ℕ}

set_option maxHeartbeats 4000000 in

public theorem sf36Init_spec {m : Mem (wordWidth 96 n)} {K DR R SB : ℕ}
    (c198 : Holds m 198 K) (c213 : Holds m 213 DR) (c212 : Holds m 212 R) (c193 : Holds m 193 n)
    (c227 : Holds m 227 SB) (fR : R + 6 * n + 64 < 2 ^ wordWidth 96 n) :
    MemSpec sf36Init m fun k m' ↦
      Holds m' 40 K ∧ Holds m' 41 DR ∧ Holds m' 42 (R + 6 * n + 64) ∧
      Holds m' 43 (SB + stVec n 2) ∧ Holds m' 44 (SB + stVec n 5) ∧
      Holds m' 45 (SB + stVec n 18) ∧ Holds m' 55 1 ∧ Holds m' 189 (R + 6 * n + 64) ∧
      FrameOn (fun a ↦ (40 ≤ a ∧ a < 60) ∨ a = 189) m m' ∧ k ≤ 98 := by
  have hb := word_big n
  have e2 : stVec n 2 = 2 * n + 18 := by unfold stVec; ring
  have e5 : stVec n 5 = 5 * n + 21 := by unfold stVec; ring
  have e18 : stVec n 18 = 18 * n + 34 := by unfold stVec; ring
  unfold Holds at c198 c213 c212 c193 c227
  unfold sf36Init
  mstep copyWordCell_spec (dst := 40) (by cell_read)
  mstep copyWordCell_spec (dst := 41) (by cell_read)
  mstep bumpCell_spec (mult := 6) (dst := 42) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 42) (k := 64) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 43) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 43) (k := 18) (by cell_read)
  mstep bumpCell_spec (mult := 5) (dst := 44) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 44) (k := 21) (by cell_read)
  mstep bumpCell_spec (mult := 18) (dst := 45) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 45) (k := 34) (by cell_read)
  mstep storeConstCell_spec (k := 1) (dst := 55)
  mlast copyWordCell_spec (dst := 189) (by cell_read)
  refine ⟨by vr_read, by vr_read, by vr_val, by vr_val, by vr_val, by vr_val, by vr_read,
    by vr_val, by vr_frame, by omega⟩

@[expose] public def sf36Writes (n a : ℕ) : Prop :=
  (40 ≤ a ∧ a < 60) ∨ a = 189 ∨ a = 190 ∨ sample36Writes n a

set_option maxHeartbeats 4000000 in

public theorem sparseFilter36_spec {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (dw : DrawsAt33 ctx u m) (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec sparseFilter36 m fun k m' ↦
      SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
        (sparseSample36 L ctx.Δ u).get m' ∧
      Holds m' 189 (lay36Sample n) ∧ Holds m' 190 (sparseSample36 L ctx.Δ u).length ∧
      FrameOn (sf36Writes n) m m' ∧ k ≤ 112 * ctx.Δ ^ 2 + 110 := by
  have Fa := lay33_facts n
  have hb := word_big n
  have sF := lay36Sample_facts n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have e2 : stVec n 2 = 2 * n + 18 := by unfold stVec; ring
  have e5 : stVec n 5 = 5 * n + 21 := by unfold stVec; ring
  have e18 : stVec n 18 = 18 * n + 34 := by unfold stVec; ring
  have e44 : stVec n 44 = 44 * n + 60 := by unfold stVec; ring
  obtain ⟨hcount, hB, hG⟩ := st.sizes
  have c193 : Holds m 193 n := st.dirs.dir.1
  have c198 : Holds m 198 (ctx.Δ ^ 2) := st.dirs.rho
  have c227 : Holds m 227 (regionBase n .staticData) := st.dirs.dir.2.2.2.2 .staticData
  have c212 : Holds m 212 (lay31OrdRec n) := dx.2.1
  have c213 : Holds m 213 (lay31Draws n) := dx.2.2.1
  have hlenS := sparseSample36_length_le L ctx.Δ u
  have hsq : n * n < 2 ^ wordWidth 96 n := by omega
  unfold sparseFilter36
  refine MemSpec.bind (sf36Init_spec c198 c213 c212 c193 c227 (by omega)) ?_
  rintro k₁ m₁ ⟨a40, a41, a42, a43, a44, a45, a55, a189, F₁, hk₁⟩
  have W₁ : ∀ a, 60 ≤ a → a ≠ 189 → ¬ ((40 ≤ a ∧ a < 60) ∨ a = 189) := fun a h1 h2 h ↦ by omega
  have R₁ : ∀ a v, Holds m a v → 60 ≤ a → a ≠ 189 → a < 2 ^ wordWidth 96 n → Holds m₁ a v :=
    fun a v h h1 h2 h3 ↦ holds_frame F₁ h h3 (W₁ a h1 h2)
  have dr₁ : ∀ i : Fin (ctx.Δ ^ 2), Holds m₁ (lay31Draws n + i) (u i) := fun i ↦
    R₁ _ _ (dw.2 i) (by omega) (by omega) (by omega)
  have bd₁ : ∀ v : Fin n, Holds m₁ (regionBase n .staticData + stVec n 2 + v) (L.bdIndexSucc v) :=
    fun v ↦ R₁ _ _ (st.bdIdx v) (by omega) (by omega) (by omega)
  have gr₁ : ∀ v : Fin n, Holds m₁ (regionBase n .staticData + stVec n 5 + v) (L.grpOf v) :=
    fun v ↦ R₁ _ _ (st.grpOf v) (by omega) (by omega) (by omega)
  have gs₁ : ∀ g : Fin L.G,
      Holds m₁ (regionBase n .staticData + stVec n 18 + g) (L.groupSize g) :=
    fun g ↦ R₁ _ _ (st.grpSize g) (by omega) (by omega) (by have := g.isLt; omega)
  rw [← sF.1] at a42 a189
  refine MemSpec.bind (sf36Loop_spec (D := ctx.Δ) (u := u) (DR := lay31Draws n)
    (B := lay36Sample n) (SB := regionBase n .staticData) (by omega) (by omega) (by omega)
    (by omega) hΔ hsq hB hG dr₁ bd₁ gr₁ gs₁ (R₁ _ _ c193 (by omega) (by omega) (by omega))
    (R₁ _ _ c198 (by omega) (by omega) (by omega)) a40 a41 a42 a43 a44 a45 a55) ?_
  rintro k₂ m₂ ⟨b42, words, F₂, hk₂⟩
  have b189 : Holds m₂ 189 (lay36Sample n) := holds_frame F₂ a189 (by omega) (by omega)
  unfold Holds at b42 b189
  refine MemSpec.mono (subCells_spec (dst := 190) b42 b189) ?_
  rintro k₃ m₃ ⟨hk₃, rfl⟩
  have sel : ∀ a, a ≠ 190 → a < 2 ^ wordWidth 96 n → ∀ x, Holds m₂ a x →
      Holds (cellUpdate m₂ 190 (.word (BitVec.ofNat (wordWidth 96 n)
        (lay36Sample n + (sparseSample36 L ctx.Δ u).length - lay36Sample n)))) a x :=
    fun a h1 h2 x h ↦ by unfold Holds at h ⊢; rw [cellUpdate_other _ _ h2 (by omega) h1]; exact h
  refine ⟨⟨by omega, by omega, fun i ↦ sel _ (by omega) (by omega) _ (words i i.isLt)⟩,
    sel _ (by omega) (by omega) _ b189, by vr_val, ?_, by omega⟩
  · intro a fa wa
    rw [cellUpdate_other _ _ fa (by omega) (fun e ↦ wa (Or.inr (Or.inr (Or.inl e))))]
    rw [F₂ a fa (fun h ↦ wa ?_), F₁ a fa (fun h ↦ wa ?_)]
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2⟩))

end Filter

section Frame

variable {n : ℕ}

public theorem sf36Writes_sub (n a : ℕ) (h : sf36Writes n a) :
    type33Writes n a ∨ sample36Writes n a := by
  have Fa := lay33_facts n
  rcases h with h | h | h | h
  · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr h

public theorem sf36Writes_type36 {a : ℕ} (h : sf36Writes n a) : type36Writes n a := by
  rcases sf36Writes_sub n a h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

public theorem sf36Writes_round31 {a : ℕ} (h : sf36Writes n a) : round31Writes n a :=
  type36Writes_sub_round31 n a (sf36Writes_type36 h)

public theorem sf36Writes_facts {a : ℕ} (h : sf36Writes n a) :
    (a < 60 ∨ a = 189 ∨ a = 190 ∨ (lay36Sample n ≤ a ∧ a < lay36Sample n + n)) ∧
    a < segBase n 29 ∧ (a < 192 ∨ regionBase n .labels ≤ a) := by
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  unfold sf36Writes sample36Writes at h
  omega

public theorem sf36_keep {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)}
    (rd : Ready n ctx m) (K : Keep33 ctx L raw u j m) (dw : DrawsAt33 ctx u m)
    (F : FrameOn (sf36Writes n) m m') :
    Ready n ctx m' ∧ Keep33 ctx L raw u j m' ∧ DrawsAt33 ctx u m' := by
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  have top := repIdTop31 n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have eL := (static74_bases n).2.2.2.2
  have fa := fun a (h : sf36Writes n a) ↦ sf36Writes_facts h
  have st' : Static74 m' ctx L := go31_static_of_frame K.static (F.mono fun a h ↦ (fa a h).2.2)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ sf36Writes n a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := fa a w
    omega
  refine ⟨ready_of_frame36 hbfs rd F fun a h ↦ sf36Writes_sub n a h,
    keep33_of_off K F st' (fun a l u w ↦ by have := fa a w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := fa a w; omega)
      (fun a l u w ↦ by have := fa a w; omega)
      (fun a l u w ↦ by have := fa a w; unfold lay36Sample at this; omega),
    dw.of_frame F fun a l u w ↦ by have := fa a w; omega⟩

public theorem cur36_sf36_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (c : Cur36 Ready ctx L raw padS u j m)
    (F : FrameOn (sf36Writes n) m m') : Cur36 Ready ctx L raw padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  obtain ⟨rd', K', dw'⟩ := sf36_keep hbfs c.ready c.keep c.draws F
  refine ⟨rd', K', fun t ht ↦ ?_, dw'⟩
  have := t.isLt
  obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  refine orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u w ↦ ?_
  obtain ⟨e, b⟩ := slot33_bounds n (show sparseSlot36 ((t : ℕ) + 1) ≤ 180 by omega)
  have := sf36Writes_facts w
  omega

public theorem sf36_keeps {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (F : FrameOn (sf36Writes n) m m') :
    (∀ (d : Fin 10) (rows : List (List (ℕ × ℕ))), rowListCells rows ≤ seg n →
      RowList74 m (slotBase74 n d) rows → RowList74 m' (slotBase74 n d) rows) ∧
    (∀ (j t : ℕ) (p : Fin L.count), RouteWords33 ctx L j t p (lay33Route n) m →
      RouteWords33 ctx L j t p (lay33Route n) m') ∧
    (∀ (s : ℕ) (o : Fin n ≃ Fin n), s ≤ 180 → SlotWords33 m s o → SlotWords33 m' s o) ∧
    (∀ a x, 176 ≤ a → a < 256 → a ≠ 189 → a ≠ 190 → Holds m a x → Holds m' a x) := by
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  refine ⟨fun d rows cells h ↦ ?_, fun j t p h ↦ ?_, fun s o hs h ↦ ?_, fun a x l u h1 h2 h ↦ ?_⟩
  · obtain ⟨l, u⟩ := slotBase74_range (n := n) d
    exact rowList_frame F h fun i h1 h2 w ↦ by have := sf36Writes_facts w; omega
  · intro i hi
    have := i.isLt
    exact holds_frame F (h i hi) (by omega) fun w ↦ by have := sf36Writes_facts w; omega
  · exact h.frame hs F fun a l u w ↦ by
      obtain ⟨e, b⟩ := slot33_bounds n hs
      have := sf36Writes_facts w
      omega
  · exact holds_frame F h (by omega) fun w ↦ by have := sf36Writes_facts w; omega

end Frame

section Cache

variable {n : ℕ}

@[expose] public def sc36Builds (bfs : Stmt) : ℕ → Stmt
  | 0 => skipStmt
  | s + 1 => .seq (sc36Builds bfs s) (ord36Call bfs (parH33 (s + 1)) (sparseSlot36 (s + 2)) 189 190)

@[expose] public def sparseCache36 (bfs : Stmt) : Stmt := .seq sparseFilter36 (sc36Builds bfs 35)

@[expose] public def cache36Writes (n a : ℕ) : Prop := ∃ k, 74 ≤ k ∧ k ≤ 108 ∧ build33Writes n k a

@[expose] public def sparseCache36Writes (n a : ℕ) : Prop := sf36Writes n a ∨ cache36Writes n a

public theorem SampleAt36.congr_list {B : ℕ} {l l' : List (Fin n)} {m : Mem (wordWidth 96 n)}
    (e : l = l') (h : SampleAt36 n B l.length l.get m) : SampleAt36 n B l'.length l'.get m := by
  subst e
  exact h

public theorem ordCost33_mono (T : ℕ → ℕ) (n : ℕ) {K K' : ℕ} (h : K ≤ K') :
    ordCost33 T n K ≤ ordCost33 T n K' := by
  unfold ordCost33
  have := Nat.mul_le_mul_right (ordBodyCost33 T n + 4) h
  omega

set_option maxHeartbeats 4000000 in

public theorem sc36Builds_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)}
    (rd : Ready n ctx m) (K : Keep33 ctx L raw u j m) (dw : DrawsAt33 ctx u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hK : (sparseSample36 L ctx.Δ u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
      (sparseSample36 L ctx.Δ u).get m)
    (cb : Holds m 189 (lay36Sample n)) (ck : Holds m 190 (sparseSample36 L ctx.Δ u).length)
    (s : ℕ) (hs : s ≤ 35) :
    MemSpec (sc36Builds bfs s) m fun c m' ↦
      (∀ t : Fin ctx.σ, 0 < (t : ℕ) → (t : ℕ) ≤ s →
        OrderWords31 m' (lay31OrdSlot n (sparseSlot36 ((t : ℕ) + 1)))
          (sparseOrd36 ctx L ctx.Δ t j u [])) ∧
      Ready n ctx m' ∧ Keep33 ctx L raw u j m' ∧ DrawsAt33 ctx u m' ∧
      SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
        (sparseSample36 L ctx.Δ u).get m' ∧
      (∀ a x, 176 ≤ a → a < 256 → Holds m a x → Holds m' a x) ∧
      FrameOn (cache36Writes n) m m' ∧
      c ≤ s * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) + 1 := by
  have σ36 := K.static.sigma_eq
  induction s with
  | zero =>
    refine MemSpec.mono (skipStmt_spec m) ?_
    rintro c m' ⟨rfl, rfl⟩
    exact ⟨fun t h1 h2 ↦ absurd h2 (by omega), rd, K, dw, sample, fun a x _ _ h ↦ h,
      FrameOn.refl _ _, by omega⟩
  | succ s ih =>
    refine MemSpec.bind (ih (by omega)) ?_
    rintro c₁ m₁ ⟨ow₁, rd₁, K₁, dw₁, sm₁, cl₁, F₁, hc₁⟩
    have hs1 : s + 1 < ctx.σ := by omega
    have sp₁ : SampleAt36 n (lay36Sample n)
        (sparseSample36 L ctx.Δ u ++ ((fun _ _ ↦ []) : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) →
          List (Fin n)) (j : ℕ) u).length
        (sparseW36 ctx L (fun _ _ ↦ []) u j) m₁ :=
      SampleAt36.congr_list (List.append_nil _).symm sm₁
    have ck₁ : Holds m₁ 190 (sparseSample36 L ctx.Δ u ++ ((fun _ _ ↦ []) :
        ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (j : ℕ) u).length := by
      rw [List.append_nil]; exact cl₁ _ _ (by norm_num) (by norm_num) ck
    have step := sparseReady36_build (padS := fun _ _ ↦ []) hbfs rd₁ K₁ dw₁
      (cl₁ _ _ (by norm_num) (by norm_num) jc) hd ⟨s + 1, hs1⟩ (by simp)
      (by rw [List.append_nil]; exact hK) sp₁ (cB := 189) (cK := 190) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (cl₁ _ _ (by norm_num) (by norm_num) cb) ck₁
    refine MemSpec.mono step ?_
    rintro c₂ m₂ ⟨ow, rd₂, K₂, dw₂, keep, F₂, hc₂⟩
    have hk : sparseSlot36 (s + 1 + 1) ≤ 180 := by unfold sparseSlot36; omega
    have hlen : (sparseSample36 L ctx.Δ u ++ ((fun _ _ ↦ []) :
        ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (j : ℕ) u).length =
        (sparseSample36 L ctx.Δ u).length := by simp
    rw [hlen] at hc₂
    refine ⟨fun t h1 h2 ↦ ?_, rd₂, K₂, dw₂,
      sm₁.of_frame F₂ (lay36Sample_off hK hk),
      fun a x l u h ↦ cell_keep_build hk F₂ l u (cl₁ a x l u h),
      F₁.trans (F₂.mono fun a h ↦ ⟨sparseSlot36 (s + 1 + 1), by unfold sparseSlot36; omega,
        by unfold sparseSlot36; omega, h⟩), ?_⟩
    · by_cases ht : (t : ℕ) = s + 1
      · have e : t = ⟨s + 1, hs1⟩ := Fin.ext ht
        subst e
        exact ow
      · exact keep t h1 (fun e ↦ ht (by rw [e])) (ow₁ t h1 (by omega))
    · have e : (s + 1) * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) =
          s * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) +
          (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) := by ring
      omega

public theorem sparseCache36Writes_facts {a : ℕ} (h : sparseCache36Writes n a) :
    round31Writes n a ∧
    (32 ≤ n → ¬ (lay31RoundFrame n ≤ a ∧ a < lay31RoundFrame n + 64)) ∧
    ¬ (176 ≤ a ∧ a < 256 ∧ a ≠ 189 ∧ a ≠ 190) ∧
    ¬ (segBase n 27 ≤ a ∧ a < segBase n 28) ∧ ¬ (7 * seg n ≤ a ∧ a < 28 * seg n) ∧
    (∀ s, GlobalSlot33 s → ¬ (lay31OrdSlot n s ≤ a ∧ a < lay31OrdSlot n s + 2 * n)) := by
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  rcases h with h | ⟨k, hk1, hk2, h⟩
  · have := sf36Writes_facts h
    refine ⟨sf36Writes_round31 h, fun _ ↦ by omega, by omega, by omega, by omega, fun s gs ↦ ?_⟩
    obtain ⟨e, b⟩ := slot33_bounds n (globalSlot33_facts gs).1
    omega
  · have o := build33_off (show k ≤ 180 by omega) h
    obtain ⟨e, b⟩ := slot33_bounds n (show k ≤ 180 by omega)
    refine ⟨(writes33_sub_round31 n a).2.1 k (by omega) h, fun h32 ↦ ?_, ?_, ?_, ?_, fun s gs ↦ ?_⟩
    · have m74 : 74 * (2 * n) ≤ k * (2 * n) := Nat.mul_le_mul_right _ hk1
      unfold build33Writes at h
      obtain ⟨-, -, -, bB, -⟩ := static74_bases n
      omega
    · omega
    · unfold build33Writes at h
      omega
    · omega
    · have g := globalSlot33_facts gs
      have hne : s ≠ k := fun e ↦ by
        subst e
        unfold GlobalSlot33 at gs
        omega
      exact o.2.2.2.2.1 s g.1 hne

end Cache

section Phase

variable {n : ℕ}

set_option maxHeartbeats 4000000 in

public theorem sparseCache36_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)}
    (rd : Ready n ctx m) (K : Keep33 ctx L raw u j m) (dw : DrawsAt33 ctx u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hΔ : ctx.Δ ^ 2 ≤ n) (h32 : 32 ≤ n) :
    MemSpec (sparseCache36 bfs) m fun c m' ↦
      Cur36 Ready ctx L raw (fun _ _ ↦ []) u j m' ∧
      SampleAt36 n (lay36Sample n) (sparseSample36 L ctx.Δ u).length
        (sparseSample36 L ctx.Δ u).get m' ∧
      Holds m' 189 (lay36Sample n) ∧ Holds m' 190 (sparseSample36 L ctx.Δ u).length ∧
      (∀ a x, 176 ≤ a → a < 256 → a ≠ 189 → a ≠ 190 → Holds m a x → Holds m' a x) ∧
      FrameOn (sparseCache36Writes n) m m' ∧
      Same (lay31RoundFrame n) (lay31RoundFrame n + 64) m m' ∧
      c ≤ 112 * ctx.Δ ^ 2 + 111 +
        35 * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) := by
  have σ36 := K.static.sigma_eq
  unfold sparseCache36
  refine MemSpec.bind (sparseFilter36_spec K.static K.dir dw hΔ) ?_
  rintro k₁ m₁ ⟨sm₁, cb₁, ck₁, F₁, hk₁⟩
  obtain ⟨rd₁, K₁, dw₁⟩ := sf36_keep hbfs rd K dw F₁
  have ks := (sf36_keeps (ctx := ctx) (L := L) F₁).2.2.2
  refine MemSpec.mono (sc36Builds_spec hbfs rd₁ K₁ dw₁
    (ks _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) jc) hd
    ((sparseSample36_length_le _ _ _).trans hΔ) sm₁ cb₁ ck₁ 35 le_rfl) ?_
  rintro k₂ m₂ ⟨ow, rd₂, K₂, dw₂, sm₂, cl₂, F₂, hk₂⟩
  have F : FrameOn (sparseCache36Writes n) m m₂ :=
    (F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr h)
  refine ⟨⟨rd₂, K₂, fun t ht ↦ ow t ht (by have := t.isLt; omega), dw₂⟩, sm₂,
    cl₂ _ _ (by norm_num) (by norm_num) cb₁, cl₂ _ _ (by norm_num) (by norm_num) ck₁,
    fun a x l u h1 h2 h ↦ cl₂ a x l u (ks a x l u h1 h2 h), F,
    F.same fun i l u w ↦ (sparseCache36Writes_facts w).2.1 h32 ⟨l, u⟩, by omega⟩

public theorem sparseCache36_cost_le (T : ℕ → ℕ) {ctx : Section74Context n} (L : StaticData74 n)
    (u : Draws33 ctx) :
    112 * ctx.Δ ^ 2 + 111 + 35 * (ordCost33 T n (sparseSample36 L ctx.Δ u).length + 320) ≤
      112 * ctx.Δ ^ 2 + 111 + 35 * (ordCost33 T n (ctx.Δ ^ 2) + 320) := by
  have := ordCost33_mono T n (sparseSample36_length_le L ctx.Δ u)
  omega

end Phase

section NP

@[expose] public def sf36Kind : Instruction → Bool
  | .wordConst .. | .load .word .. | .store .. => true
  | .wordBinary op .. => op == .add || op == .sub || op == .mul || op == .lt
  | _ => false

@[expose] public def stmtAllPrims (f : Instruction → Bool) : Stmt → Bool
  | .prim i => f i
  | .ret _ | .retInf => true
  | .seq a b => stmtAllPrims f a && stmtAllPrims f b
  | .ite _ a b => stmtAllPrims f a && stmtAllPrims f b
  | .loop _ b => stmtAllPrims f b

public theorem sparseFilter36_kinds : stmtAllPrims sf36Kind sparseFilter36 = true := by decide

public theorem sparseFilter36_realFree : sparseFilter36.RealFree = true := by decide

public theorem sparseFilter36_gCheck :
    sparseFilter36.gCheck (fun _ ↦ false, fun _ ↦ false) = true := by decide

public theorem sparseFilter36_safe {w : ℕ} {U : Catalogue w} {m : Mem w} :
    SafeAtG U sparseFilter36 m :=
  SafeAtG.of_realFree_check sparseFilter36_realFree sparseFilter36_gCheck

public theorem os36Patch_realFree : (os36Patch 189 190).RealFree = true := by decide

public theorem os36Patch_gCheck :
    (os36Patch 189 190).gCheck (fun _ ↦ false, fun _ ↦ false) = true := by decide

public theorem sparseCache36_over {U : Stmt → Prop} {bfs : Stmt}
    (h : Stmt.Over U (ord33Program bfs)) : Stmt.Over U (sparseCache36 bfs) := by
  have hb : ∀ s, Stmt.Over U (sc36Builds bfs s) := by
    intro s
    induction s with
    | zero => exact Stmt.over_of_realFree rfl
    | succ s ih =>
      simp only [sc36Builds, ord36Call]
      exact .seq ih (.seq (Stmt.over_of_realFree rfl) (.seq (Stmt.over_of_realFree rfl) h))
  exact .seq (Stmt.over_of_realFree sparseFilter36_realFree) (hb 35)

end NP

end BeyondImp036Sparse

#print axioms BeyondImp036Sparse.sparsePre36_zero
#print axioms BeyondImp036Sparse.sparsePre36_full
#print axioms BeyondImp036Sparse.sparsePre36_succ
#print axioms BeyondImp036Sparse.sparsePre36_length_le
#print axioms BeyondImp036Sparse.sparsePre36_length_succ
#print axioms BeyondImp036Sparse.sparsePre36_getElem_lt
#print axioms BeyondImp036Sparse.sparsePre36_getElem_new
#print axioms BeyondImp036Sparse.bdIndexSucc_le
#print axioms BeyondImp036Sparse.groupSize_le
#print axioms BeyondImp036Sparse.sparseFlag36_iff
#print axioms BeyondImp036Sparse.sf36Body_spec
#print axioms BeyondImp036Sparse.sf36Loop_spec
#print axioms BeyondImp036Sparse.sf36Init_spec
#print axioms BeyondImp036Sparse.sparseFilter36_spec
#print axioms BeyondImp036Sparse.sf36Writes_sub
#print axioms BeyondImp036Sparse.sf36Writes_type36
#print axioms BeyondImp036Sparse.sf36Writes_round31
#print axioms BeyondImp036Sparse.sf36Writes_facts
#print axioms BeyondImp036Sparse.sf36_keep
#print axioms BeyondImp036Sparse.cur36_sf36_frame
#print axioms BeyondImp036Sparse.sf36_keeps
#print axioms BeyondImp036Sparse.SampleAt36.congr_list
#print axioms BeyondImp036Sparse.ordCost33_mono
#print axioms BeyondImp036Sparse.sc36Builds_spec
#print axioms BeyondImp036Sparse.sparseCache36Writes_facts
#print axioms BeyondImp036Sparse.sparseCache36_spec
#print axioms BeyondImp036Sparse.sparseCache36_cost_le
#print axioms BeyondImp036Sparse.sparseFilter36_kinds
#print axioms BeyondImp036Sparse.sparseFilter36_realFree
#print axioms BeyondImp036Sparse.sparseFilter36_gCheck
#print axioms BeyondImp036Sparse.sparseFilter36_safe
#print axioms BeyondImp036Sparse.os36Patch_realFree
#print axioms BeyondImp036Sparse.os36Patch_gCheck
#print axioms BeyondImp036Sparse.sparseCache36_over
