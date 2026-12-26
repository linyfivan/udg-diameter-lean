module

public import Imp13Conv31Audit

namespace ImproveAudit

open BaselineAudit UDG.Ram Finset

section MoveUp

variable {w : ℕ}

@[expose] public def ss31UpBody (C : ℕ) : Stmt :=
  .seq (subConstCell (C + 1) (C + 1) 3)
  (.seq (subConstCell (C + 2) (C + 2) 3)
  (.seq (derefWordCell (C + 1) 0 (C + 3))
  (.seq (derefWordCell (C + 1) 1 (C + 4))
  (.seq (storeWordDeref (C + 3) (C + 2) 0)
  (.seq (storeWordDeref (C + 4) (C + 2) 1) (subConstCell C C 1))))))

@[expose] public def ss31MoveUp (C : ℕ) : Stmt := whileCell C (ss31UpBody C)

@[expose] public def Ss31UpInv (C src dst T : ℕ) (lo hi : ℕ → ℕ) (m₀ : Mem w) (i : ℕ)
    (m : Mem w) : Prop :=
  i ≤ T ∧ Holds m C i ∧ Holds m (C + 1) (src + 3 * i) ∧ Holds m (C + 2) (dst + 3 * i) ∧
    (∀ g, g < i → Holds m (src + 3 * g) (lo g) ∧ Holds m (src + 3 * g + 1) (hi g)) ∧
    (∀ g, i ≤ g → g < T → Holds m (dst + 3 * g) (lo g) ∧ Holds m (dst + 3 * g + 1) (hi g)) ∧
    Keeps (C + 5) (dst + 3 * i) (dst + 3 * T) m₀ m ∧ Same 0 C m₀ m

public theorem ss31UpBody_spec {C src dst T i : ℕ} {lo hi : ℕ → ℕ} {m₀ m : Mem w}
    (ctrl : C + 5 ≤ src) (up : src ≤ dst) (fit : dst + 3 * T + 1 < 2 ^ w)
    (inv : Ss31UpInv C src dst T lo hi m₀ (i + 1) m) :
    MemSpec (ss31UpBody C) m fun k m' ↦ Ss31UpInv C src dst T lo hi m₀ i m' ∧ k ≤ 46 := by
  obtain ⟨hiT, cC, c1, c2, srcW, dstW, keeps, same⟩ := inv
  obtain ⟨l0, h0⟩ := srcW i (by omega)
  simp only [Holds] at cC c1 c2 l0 h0
  unfold ss31UpBody
  mstep subConstCell_spec (dst := C + 1) (k := 3) c1
  mstep subConstCell_spec (dst := C + 2) (k := 3) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := C + 3) (p := src + 3 * i) (by cell_read [show src + 3 * (i + 1) - 3 = src + 3 * i by omega])
    (by cell_read)
  mstep derefWordCell_spec (off := 1) (dst := C + 4) (p := src + 3 * i) (by cell_read [show src + 3 * (i + 1) - 3 = src + 3 * i by omega])
    (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := dst + 3 * i) (by cell_read) (by cell_read [show dst + 3 * (i + 1) - 3 = dst + 3 * i by omega])
  mstep storeWordDeref_spec (off := 1) (p := dst + 3 * i) (by cell_read) (by cell_read [show dst + 3 * (i + 1) - 3 = dst + 3 * i by omega])
  mlast subConstCell_spec (dst := C) (k := 1) (by cell_read)
  refine ⟨⟨by omega, by cell_read [Holds], by cell_read [Holds, show src + 3 * (i + 1) - 3 = src + 3 * i by omega],
    by cell_read [Holds, show dst + 3 * (i + 1) - 3 = dst + 3 * i by omega], fun g hg ↦ ?_, fun g hg1 hg2 ↦ ?_, ?_, ?_⟩, by omega⟩
  · obtain ⟨a, b⟩ := srcW g (by omega)
    simp only [Holds] at a b
    exact ⟨by cell_read [Holds], by cell_read [Holds]⟩
  · rcases Nat.eq_or_lt_of_le hg1 with e | lt
    · subst e
      exact ⟨by cell_read [Holds], by cell_read [Holds]⟩
    · obtain ⟨a, b⟩ := dstW g (by omega) hg2
      simp only [Holds] at a b
      exact ⟨by cell_read [Holds], by cell_read [Holds]⟩
  · intro j hj hc hout
    simp (disch := omega) only [cellUpdate_other]
    exact keeps j hj hc (by omega)
  · intro j hj h1 h2
    simp (disch := omega) only [cellUpdate_other]
    exact same j hj h1 h2

public theorem ss31MoveUp_spec {C src dst T : ℕ} {lo hi : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 5 ≤ src) (up : src ≤ dst) (fit : dst + 3 * T + 1 < 2 ^ w)
    (cT : Holds m C T) (c1 : Holds m (C + 1) (src + 3 * T)) (c2 : Holds m (C + 2) (dst + 3 * T))
    (words : ∀ g, g < T → Holds m (src + 3 * g) (lo g) ∧ Holds m (src + 3 * g + 1) (hi g)) :
    MemSpec (ss31MoveUp C) m fun k m' ↦
      (∀ g, g < T → Holds m' (dst + 3 * g) (lo g) ∧ Holds m' (dst + 3 * g + 1) (hi g)) ∧
      Keeps (C + 5) dst (dst + 3 * T) m m' ∧ Same 0 C m m' ∧ k ≤ 50 * T + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 46) (Ss31UpInv C src dst T lo hi m)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ss31UpBody_spec ctrl up fit h) (N := T)
    ⟨le_rfl, cT, c1, c2, words, fun g h1 h2 ↦ by omega, fun j _ _ _ ↦ rfl, fun j _ _ _ ↦ rfl⟩) ?_
  rintro k m' ⟨⟨-, -, -, -, -, dstW, keeps, same⟩, hk⟩
  exact ⟨fun g hg ↦ dstW g (by omega) hg, by simpa using keeps, same, by omega⟩

end MoveUp

section Block

variable {n : ℕ}

public theorem ss31_downset {S : Finset (Fin n)} (hd : ∀ i j : Fin n, j ≤ i → i ∈ S → j ∈ S)
    (i : Fin n) : i ∈ S ↔ (i : ℕ) < S.card := by
  constructor
  · intro hi
    have h := card_le_card (show Finset.Iic i ⊆ S from fun j hj ↦ hd i j (Finset.mem_Iic.mp hj) hi)
    rw [Fin.card_Iic] at h
    omega
  · intro hc
    by_contra hi
    have h := card_le_card (show S ⊆ Finset.Iio i from fun j hj ↦ Finset.mem_Iio.mpr (by
      by_contra h
      exact hi (hd j i (not_lt.mp h) hj)))
    rw [Fin.card_Iio] at h
    omega

public theorem ss31_card_member (L : StaticData74 n) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun i ↦ P (L.member i)).card = (univ.filter P).card :=
  card_nbij' L.member L.member.symm (fun a ha ↦ by simpa using ha) (fun a ha ↦ by simpa using ha)
    (fun a _ ↦ by simp) (fun a _ ↦ by simp)

public theorem ss31_block {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) (p : Fin L.count) (i : Fin n) :
    L.pieceOf (L.member i) = p ↔
      L.pieceStart p ≤ i ∧ (i : ℕ) < L.pieceStart p + (L.piece p).card := by
  have mono : ∀ a b : Fin n, a ≤ b → L.pieceOf (L.member a) ≤ L.pieceOf (L.member b) :=
    fun a b h ↦ hv.grp_piece _ _ (hv.grp_sorted h)
  have hA := ss31_downset (S := univ.filter fun i ↦ L.pieceOf (L.member i) < p)
    (fun a b hba ha ↦ by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact lt_of_le_of_lt (mono b a hba) ha) i
  have hB := ss31_downset (S := univ.filter fun i ↦ L.pieceOf (L.member i) ≤ p)
    (fun a b hba ha ↦ by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact le_trans (mono b a hba) ha) i
  have cA : (univ.filter fun i ↦ L.pieceOf (L.member i) < p).card = L.pieceStart p :=
    ss31_card_member L (fun v ↦ L.pieceOf v < p)
  have cB : (univ.filter fun i ↦ L.pieceOf (L.member i) ≤ p).card =
      L.pieceStart p + (L.piece p).card := by
    rw [ss31_card_member L (fun v ↦ L.pieceOf v ≤ p)]
    have e : (univ.filter fun v ↦ L.pieceOf v ≤ p) =
        (univ.filter fun v ↦ L.pieceOf v < p) ∪ (univ.filter fun v ↦ L.pieceOf v = p) := by
      ext v
      simp [le_iff_lt_or_eq]
    rw [e, card_union_of_disjoint]
    · rfl
    · exact disjoint_filter.mpr fun v _ h1 h2 ↦ by rw [h2] at h1; exact lt_irrefl _ h1
  simp only [mem_filter, mem_univ, true_and] at hA hB
  rw [cA] at hA
  rw [cB] at hB
  constructor
  · intro h
    refine ⟨?_, hB.mp (le_of_eq h)⟩
    by_contra hc
    exact lt_irrefl p (h ▸ hA.mpr (by omega))
  · rintro ⟨h1, h2⟩
    exact le_antisymm (hB.mpr h2) (not_lt.mp fun h ↦ by have := hA.mp h; omega)

public theorem ss31_idxOf_sorted {α : Type*} [DecidableEq α] (g : α → ℕ) :
    ∀ (l : List α), l.Pairwise (fun a b ↦ g a < g b) → ∀ v ∈ l,
      l.idxOf v = (l.filter fun u ↦ decide (g u < g v)).length
  | [], _, v, hv => by simp at hv
  | a :: l, hp, v, hv => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hp
    by_cases e : a = v
    · subst e
      rw [List.idxOf_cons_self, List.filter_cons]
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u hu
      have := ha u hu
      simp only [decide_eq_true_eq, not_lt]
      omega
    · have hv' : v ∈ l := by
        rcases List.mem_cons.mp hv with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.idxOf_cons_ne l e, ss31_idxOf_sorted g l hl v hv', List.filter_cons]
      simp [ha v hv']

public theorem ss31_cs_sorted (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count) :
    (c31Cs L leg p).Pairwise fun a b ↦ (L.member.symm a : ℕ) < L.member.symm b := by
  unfold c31Cs
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_ofFn]
  intro i j h
  simpa using h

@[expose] public def ss31Cnt (L : StaticData74 n) (S : Finset (Fin n)) (a : ℕ) : ℕ :=
  (S.filter fun u ↦ (L.member.symm u : ℕ) < a).card

public theorem ss31_idxOf (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    {v : Fin n} (hv : v ∈ c31Cs L leg p) :
    (c31Cs L leg p).idxOf v = ss31Cnt L (legCenters31 L leg p) (L.member.symm v) := by
  rw [ss31_idxOf_sorted _ _ (ss31_cs_sorted L leg p) v hv, ss31Cnt]
  have nd := (c31Cs_nodup L leg p).filter (fun u ↦ decide ((L.member.symm u : ℕ) <
    L.member.symm v))
  rw [← List.toFinset_card_of_nodup nd, List.toFinset_filter]
  congr 1
  ext u
  simp [mem_c31Cs]

public theorem ss31_length (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count) :
    (c31Cs L leg p).length = (legCenters31 L leg p).card := by
  rw [← List.toFinset_card_of_nodup (c31Cs_nodup L leg p)]
  congr 1
  ext u
  simp [mem_c31Cs]

public theorem ss31Cnt_succ (L : StaticData74 n) (S : Finset (Fin n)) (a : ℕ) (ha : a < n) :
    ss31Cnt L S (a + 1) = ss31Cnt L S a + if L.member ⟨a, ha⟩ ∈ S then 1 else 0 := by
  unfold ss31Cnt
  have e : (S.filter fun u ↦ (L.member.symm u : ℕ) < a + 1) =
      (S.filter fun u ↦ (L.member.symm u : ℕ) < a) ∪ (S.filter fun u ↦ u = L.member ⟨a, ha⟩) := by
    ext u
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hu, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inl ⟨hu, h⟩
      · refine Or.inr ⟨hu, ?_⟩
        rw [← Equiv.apply_symm_apply L.member u]
        congr 1
        exact Fin.ext h
    · rintro (⟨hu, h⟩ | ⟨hu, rfl⟩)
      · exact ⟨hu, by omega⟩
      · exact ⟨hu, by simp⟩
  rw [e, card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨L.member ⟨a, ha⟩, ?_⟩
      ext u
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, rfl⟩; rfl
      · rintro rfl; exact ⟨h, rfl⟩
    · rw [card_eq_zero, filter_eq_empty_iff]; intro u hu e; exact h (e ▸ hu)
  · exact disjoint_filter.mpr fun u _ h1 h2 ↦ by subst h2; simp at h1

public theorem ss31Cnt_block {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count) :
    ss31Cnt L (legCenters31 L leg p) (L.pieceStart p) = 0 ∧
    ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + (L.piece p).card) =
      (legCenters31 L leg p).card := by
  have inP : ∀ u ∈ legCenters31 L leg p, L.pieceStart p ≤ L.member.symm u ∧
      (L.member.symm u : ℕ) < L.pieceStart p + (L.piece p).card := by
    intro u hu
    have hp : u ∈ L.piece p := by
      unfold legCenters31 at hu
      cases h : legClass31 leg <;> rw [h] at hu <;>
        simp only [CenterClass.select, Finset.mem_sdiff, Finset.mem_inter] at hu <;>
        first | exact hu | exact hu.1
    have := (ss31_block L hv p (L.member.symm u)).mp (by
      simpa [StaticData74.piece] using hp)
    exact this
  unfold ss31Cnt
  constructor
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu h
    have := (inP u hu).1
    omega
  · congr 1
    rw [filter_eq_self]
    intro u hu
    exact (inP u hu).2

end Block

section Bit

variable {n : ℕ}

public theorem ss31_bitWord (w : ℕ) (b : Bool) : bitWord w b = BitVec.ofNat w (if b then 1 else 0) := by
  cases b <;> rfl

private theorem ss31_eval_eq {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a = b then 1 else 0))) := by
  rw [evalWordBinary_eq_ofNat ha hb, ss31_bitWord]
  simp

private theorem ss31_eval_add {w a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

public theorem ss31_bdIndexSucc_eq_zero (L : StaticData74 n) (v : Fin n) :
    L.bdIndexSucc v = 0 ↔ v ∉ L.bd := by
  unfold StaticData74.bdIndexSucc StaticData74.bd
  split_ifs with h
  · simp only [Nat.add_one_ne_zero, false_iff, not_not, mem_image, mem_univ, true_and]
    exact h
  · simp only [mem_image, mem_univ, true_and, true_iff]
    exact h

public theorem ss31_bit_eq {α : Type*} [DecidableEq α] (cls : CenterClass) {P bd : Finset α}
    {v : α} (hv : v ∈ P) :
    (if classCode74 cls = 0 then 1 else 0) +
      (if classCode74 cls = 2 - (if v ∉ bd then 1 else 0) then 1 else 0) =
      if v ∈ cls.select P bd then 1 else 0 := by
  by_cases hb : v ∈ bd <;> cases cls <;> simp [classCode74, CenterClass.select, hv, hb]

@[expose] public def ss31Bit : Stmt :=
  .seq (bumpCell 51 40 49 1) (.seq (derefWordCell 51 0 52) (.seq (bumpCell 51 41 52 1)
  (.seq (derefWordCell 51 0 53) (.seq (wordOpCells .eq 54 53 42) (.seq (subCells 55 43 54)
  (.seq (wordOpCells .eq 56 190 55) (.seq (wordOpCells .eq 57 190 42)
    (wordOpCells .add 50 57 56))))))))

public theorem ss31Bit_spec {L : StaticData74 n} {p : Fin L.count} {cls : CenterClass}
    {MB BB i : ℕ} {m : Mem (wordWidth 96 n)} (hMB : 256 ≤ MB) (hBB : 256 ≤ BB) (hi : i < n) (hP : L.member ⟨i, hi⟩ ∈ L.piece p)
    (hB : L.B ≤ n) (fitM : MB + n < 2 ^ wordWidth 96 n) (fitB : BB + n < 2 ^ wordWidth 96 n)
    (c49 : Holds m 49 i) (c40 : Holds m 40 MB) (c41 : Holds m 41 BB) (c42 : Holds m 42 0)
    (c43 : Holds m 43 2) (c190 : Holds m 190 (classCode74 cls))
    (mem : ∀ j : Fin n, Holds m (MB + j) (L.member j))
    (bdw : ∀ v : Fin n, Holds m (BB + v) (L.bdIndexSucc v)) :
    MemSpec ss31Bit m fun k m' ↦
      Holds m' 50 (if L.member ⟨i, hi⟩ ∈ cls.select (L.piece p) L.bd then 1 else 0) ∧
      FrameOn (fun a ↦ 50 ≤ a ∧ a < 58) m m' ∧ k ≤ 70 := by
  have hb := word_big n
  have nlt := lay31_n_lt n
  have bdLe : L.bdIndexSucc (L.member ⟨i, hi⟩) ≤ n := by
    unfold StaticData74.bdIndexSucc
    split_ifs with h
    · have := (Classical.choose h).isLt; omega
    · omega
  have cLt : classCode74 cls ≤ 2 := by cases cls <;> simp [classCode74]
  have m1 := mem ⟨i, hi⟩
  have b1 := bdw (L.member ⟨i, hi⟩)
  unfold Holds at c49 c40 c41 c42 c43 c190 m1 b1
  unfold ss31Bit
  mstep bumpCell_spec (mult := 1) (dst := 51) c40 c49
  mstep derefWordCell_spec (off := 0) (dst := 52) (p := MB + i) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 51) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 53) (p := BB + (L.member ⟨i, hi⟩ : ℕ))
    (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 54) (by cell_read) (by cell_read) (ss31_eval_eq (by omega)
    (by omega))
  mstep subCells_spec (dst := 55) (by cell_read) (by cell_read)
    (bLt := by split_ifs <;> omega) (le := by split_ifs <;> omega)
  mstep wordOpCells_spec (dst := 56) (by cell_read) (by cell_read) (ss31_eval_eq (by omega)
    (by split_ifs <;> omega))
  mstep wordOpCells_spec (dst := 57) (by cell_read) (by cell_read) (ss31_eval_eq (by omega)
    (by omega))
  mlast wordOpCells_spec (dst := 50) (by cell_read) (by cell_read) ss31_eval_add
  refine ⟨?_, by vr_frame, by omega⟩
  have e := ss31_bit_eq cls (bd := L.bd) hP
  have hz : (if L.bdIndexSucc (L.member ⟨i, hi⟩) = 0 then 1 else 0) =
      (if L.member ⟨i, hi⟩ ∉ L.bd then 1 else 0) := by
    simp only [ss31_bdIndexSucc_eq_zero]
  unfold Holds
  rw [← e, ← hz]
  cell_read

end Bit

section RowMath

variable {n : ℕ}

public theorem ss31_runsBefore_gl (row : ℕ → List (ℕ × ℕ)) {M : ℕ} :
    ∀ t, t ≤ M → runsBefore (glRows row M) t = glTot row t
  | 0, _ => by simp [runsBefore, glTot]
  | t + 1, h => by
    rw [runsBefore_succ (by rw [glRows_length]; omega), ss31_runsBefore_gl row t (by omega),
      glRows_getElem, glTot_succ]

public theorem ss31_decomp (row : ℕ → List (ℕ × ℕ)) :
    ∀ M g, g < glTot row M → ∃ t, t < M ∧ ∃ j, j < (row t).length ∧ g = glTot row t + j
  | 0, g, h => by simp [glTot] at h
  | M + 1, g, h => by
    rw [glTot_succ] at h
    by_cases hg : g < glTot row M
    · obtain ⟨t, ht, j, hj, e⟩ := ss31_decomp row M g hg
      exact ⟨t, by omega, j, hj, e⟩
    · exact ⟨M, by omega, g - glTot row M, by omega, by omega⟩

@[expose] public def ss31Flat (row : ℕ → List (ℕ × ℕ)) (M : ℕ) : List (ℕ × ℕ) :=
  (glRows row M).flatten

public theorem ss31Flat_length (row : ℕ → List (ℕ × ℕ)) (M : ℕ) :
    (ss31Flat row M).length = glTot row M := by
  induction M with
  | zero => simp [ss31Flat, glRows, glTot]
  | succ M ih =>
    rw [ss31Flat, glRows_succ, List.flatten_append, List.length_append, ← ss31Flat, ih,
      glTot_succ]
    simp

public theorem ss31Flat_get (row : ℕ → List (ℕ × ℕ)) :
    ∀ M t j, t < M → j < (row t).length →
      (ss31Flat row M).getD (glTot row t + j) (0, 0) = (row t)[j]!
  | 0, t, j, h, _ => by omega
  | M + 1, t, j, h, hj => by
    rw [ss31Flat, glRows_succ, List.flatten_append, ← ss31Flat]
    have hl := ss31Flat_length row M
    rcases Nat.lt_or_ge t M with lt | ge
    · have mono := glTot_mono row (show t + 1 ≤ M by omega)
      rw [glTot_succ] at mono
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, ss31Flat_get row M t j lt hj]
    · obtain rfl : t = M := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
      simp [hj, getElem!_pos]

public theorem ss31_pos_lt (L : StaticData74 n) (p : Fin L.count) {k : ℕ}
    (hk : k < (L.piece p).card) : L.pieceStart p + k < n := by
  have := L.pieceStart_add_card_le p; omega

public theorem ss31_newRow (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    (row : ℕ → List (ℕ × ℕ)) {k : ℕ} (hk : k < (L.piece p).card)
    (h : k < (L.pieceRows74 p (c31Out (c31Cs L leg p) row)).length) :
    (L.pieceRows74 p (c31Out (c31Cs L leg p) row))[k] =
      if L.member ⟨L.pieceStart p + k, ss31_pos_lt L p hk⟩ ∈ legCenters31 L leg p then
        row (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + k)) else [] := by
  rw [StaticData74.pieceRows74_getElem]
  unfold c31Out
  by_cases hm : L.member ⟨L.pieceStart p + k, ss31_pos_lt L p hk⟩ ∈ legCenters31 L leg p
  · have hc := (mem_c31Cs L leg p _).mpr hm
    rw [if_pos hc, if_pos hm, ss31_idxOf L leg p hc]
    simp
  · rw [if_neg (fun hc ↦ hm ((mem_c31Cs L leg p _).mp hc)), if_neg hm]

public theorem ss31_newRunsBefore {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    (row : ℕ → List (ℕ × ℕ)) :
    ∀ k, k ≤ (L.piece p).card →
      runsBefore (L.pieceRows74 p (c31Out (c31Cs L leg p) row)) k =
        glTot row (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + k))
  | 0, _ => by
    rw [Nat.add_zero, (ss31Cnt_block L hv leg p).1]
    simp [runsBefore, glTot]
  | k + 1, h => by
    have hl : k < (L.pieceRows74 p (c31Out (c31Cs L leg p) row)).length := by
      rw [StaticData74.pieceRows74_length]; omega
    rw [runsBefore_succ hl, ss31_newRunsBefore L hv leg p row k (by omega),
      ss31_newRow L leg p row (by omega) hl, ← Nat.add_assoc,
      ss31Cnt_succ L _ _ (ss31_pos_lt L p (show k < (L.piece p).card by omega))]
    split_ifs
    · rw [glTot_succ]
    · simp

public theorem ss31Cnt_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count) :
    ∀ k, k ≤ (L.piece p).card →
      ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + k) ≤ k
  | 0, _ => by rw [Nat.add_zero, (ss31Cnt_block L hv leg p).1]
  | k + 1, h => by
    have := ss31Cnt_le L hv leg p k (by omega)
    rw [← Nat.add_assoc, ss31Cnt_succ L _ _ (ss31_pos_lt L p (show k < (L.piece p).card by omega))]
    split_ifs <;> omega

end RowMath

section Scatter

variable {n : ℕ}

public theorem ss31_sd_facts (n : ℕ) :
    256 ≤ regionBase n .staticData ∧
    regionBase n .staticData + stVec n 13 + n < 2 ^ wordWidth 96 n ∧
    regionBase n .staticData + seg n ≤ regionBase n .bfsWork := by
  have q := quadratic_le_seg n
  have e : regionBase n .staticData = 3 * seg n := by simp [regionBase, segBase, Region74.index]
  have lt := regionBase_add_lt (n := n) (a := stVec n 13 + n) .staticData (by unfold stVec; nlinarith)
  refine ⟨by rw [e]; nlinarith, by omega, regionBase_le (by decide)⟩

@[expose] public def ss31ScSetup : Stmt :=
  .seq (addConstCell 51 193 1) (.seq (bumpCell 40 227 51 3) (.seq (addConstCell 40 40 16)
  (.seq (bumpCell 41 227 51 2) (.seq (addConstCell 41 41 16) (.seq (storeConstCell 0 42)
  (.seq (storeConstCell 2 43) (.seq (bumpCell 58 227 51 8) (.seq (addConstCell 58 58 16)
  (.seq (bumpCell 59 58 178 1) (.seq (derefWordCell 59 0 44) (.seq (bumpCell 58 227 51 7)
  (.seq (addConstCell 58 58 16) (.seq (bumpCell 59 58 178 1) (.seq (derefWordCell 59 0 45)
    (copyWordCell 188 46)))))))))))))))

public theorem ss31ScSetup_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {D : ℕ} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (c178 : Holds m 178 p)
    (c188 : Holds m 188 D) :
    MemSpec ss31ScSetup m fun k m' ↦
      Holds m' 40 (regionBase n .staticData + stVec n 3) ∧
      Holds m' 41 (regionBase n .staticData + stVec n 2) ∧ Holds m' 42 0 ∧ Holds m' 43 2 ∧
      Holds m' 44 (L.piece p).card ∧ Holds m' 45 (L.pieceStart p) ∧ Holds m' 46 D ∧
      FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m' ∧ k ≤ 150 := by
  obtain ⟨sd1, sd2, -⟩ := ss31_sd_facts n
  have hb := word_big n
  obtain ⟨cN, -, -⟩ := st.sizes
  have hp := p.isLt
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have hK := st.pSize p
  have hS := st.pStart p
  have e8 : regionBase n .staticData + stVec n 8 + p =
      regionBase n .staticData + 8 * (n + 1) + 16 + p := by unfold stVec; ring
  have e7 : regionBase n .staticData + stVec n 7 + p =
      regionBase n .staticData + 7 * (n + 1) + 16 + p := by unfold stVec; ring
  have s13 : stVec n 8 + p ≤ stVec n 13 + n := by unfold stVec; omega
  have sd2' := sd2
  unfold stVec at sd2'
  rw [e8] at hK
  rw [e7] at hS
  unfold Holds at dN dS hK hS c178 c188
  unfold ss31ScSetup
  mstep addConstCell_spec (dst := 51) (k := 1) dN
  mstep bumpCell_spec (mult := 3) (dst := 40) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 40) (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 41) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 41) (k := 16) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 42)
  mstep storeConstCell_spec (k := 2) (dst := 43)
  mstep bumpCell_spec (mult := 8) (dst := 58) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 58) (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 59) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 44) (by cell_read)
    (by unfold stVec at s13; cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 58) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 58) (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 59) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 45) (by cell_read)
    (by unfold stVec at s13; cell_read)
  mlast copyWordCell_spec (dst := 46) (by cell_read)
  have e3 : regionBase n .staticData + 3 * (n + 1) + 16 = regionBase n .staticData + stVec n 3 := by
    unfold stVec; ring
  have e2 : regionBase n .staticData + 2 * (n + 1) + 16 = regionBase n .staticData + stVec n 2 := by
    unfold stVec; ring
  refine ⟨by rw [← e3]; cell_read [Holds], by rw [← e2]; cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by vr_frame, by omega⟩

@[expose] public def Ss31Stat (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m 40 (regionBase n .staticData + stVec n 3) ∧
  Holds m 41 (regionBase n .staticData + stVec n 2) ∧ Holds m 42 0 ∧ Holds m 43 2 ∧
  Holds m 190 (classCode74 (legClass31 leg)) ∧
  (∀ j : Fin n, Holds m (regionBase n .staticData + stVec n 3 + j) (L.member j)) ∧
  ∀ v : Fin n, Holds m (regionBase n .staticData + stVec n 2 + v) (L.bdIndexSucc v)

public theorem Ss31Stat.frame {L : StaticData74 n} {σ : ℕ} {leg : RoundLeg σ}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Ss31Stat L leg m) (f : FrameOn W m m')
    (hW : ∀ a, W a → (a < 40 ∨ 44 ≤ a) ∧ a ≠ 190 ∧
      (a < regionBase n .staticData ∨ regionBase n .bfsWork ≤ a)) : Ss31Stat L leg m' := by
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  unfold stVec at sd2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  have sbig : 16 + 13 * (n + 1) + n < seg n := by have := quadratic_le_seg n; nlinarith
  have hb := word_big n
  have tr : ∀ {a v : ℕ}, Holds m a v → ¬ W a → a < 2 ^ wordWidth 96 n → Holds m' a v :=
    fun h wa fa ↦ holds_frame f h fa wa
  refine ⟨tr a1 (fun w ↦ by have := hW _ w; omega) (by omega),
    tr a2 (fun w ↦ by have := hW _ w; omega) (by omega),
    tr a3 (fun w ↦ by have := hW _ w; omega) (by omega),
    tr a4 (fun w ↦ by have := hW _ w; omega) (by omega),
    tr a5 (fun w ↦ by have := hW _ w; omega) (by omega), fun j ↦ ?_, fun v ↦ ?_⟩
  · have := j.isLt
    exact tr (a6 j) (fun w ↦ by have := hW _ w; unfold stVec at this; omega)
      (by unfold stVec; omega)
  · have := v.isLt
    exact tr (a7 v) (fun w ↦ by have := hW _ w; unfold stVec at this; omega)
      (by unfold stVec; omega)

public theorem ss31Bit_stat {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hB : L.B ≤ n) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} {i : ℕ} (st : Ss31Stat L leg m) (c49 : Holds m 49 i)
    (h1 : L.pieceStart p ≤ i) (h2 : i < L.pieceStart p + (L.piece p).card) (hi : i < n) :
    MemSpec ss31Bit m fun k m' ↦
      Holds m' 50 (if L.member ⟨i, hi⟩ ∈ legCenters31 L leg p then 1 else 0) ∧
      FrameOn (fun a ↦ 50 ≤ a ∧ a < 58) m m' ∧ k ≤ 70 := by
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  unfold stVec at sd2
  have hP : L.member ⟨i, hi⟩ ∈ L.piece p := by
    have := (ss31_block L hv p ⟨i, hi⟩).mpr ⟨h1, h2⟩
    simpa [StaticData74.piece] using this
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := st
  exact ss31Bit_spec (cls := legClass31 leg) (by unfold stVec; omega) (by unfold stVec; omega)
    hi hP hB (by unfold stVec; omega) (by unfold stVec; omega) c49 a1 a2 a3 a4 a5 a6 a7

@[expose] public def ss31CountBody : Stmt :=
  .seq ss31Bit (.seq (wordOpCells .add 47 47 50) (.seq (addConstCell 49 49 1)
    (subConstCell 48 48 1)))

@[expose] public def ss31Count : Stmt :=
  .seq (storeConstCell 0 47) (.seq (copyWordCell 44 48) (.seq (copyWordCell 45 49)
    (whileCell 48 ss31CountBody)))

@[expose] public def Ss31CntInv (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    (m₀ : Mem (wordWidth 96 n)) (r : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ (L.piece p).card ∧ Holds m 48 r ∧
    Holds m 49 (L.pieceStart p + ((L.piece p).card - r)) ∧
    Holds m 47 (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + ((L.piece p).card - r))) ∧
    FrameOn (fun a ↦ 47 ≤ a ∧ a < 58) m₀ m

public theorem ss31CountBody_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hB : L.B ≤ n) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {m₀ m : Mem (wordWidth 96 n)} {r : ℕ} (st₀ : Ss31Stat L leg m₀)
    (inv : Ss31CntInv L leg p m₀ (r + 1) m) :
    MemSpec ss31CountBody m fun k m' ↦ Ss31CntInv L leg p m₀ r m' ∧ k ≤ 100 := by
  obtain ⟨hr, c48, c49, c47, F⟩ := inv
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have sdf := ss31_sd_facts n
  have st := st₀.frame F (fun a h ↦ by omega)
  have ha : L.pieceStart p + ((L.piece p).card - (r + 1)) < n := by omega
  unfold ss31CountBody
  refine MemSpec.bind (ss31Bit_stat hv hB st c49
    (show L.pieceStart p ≤ L.pieceStart p + ((L.piece p).card - (r + 1)) by omega)
    (show L.pieceStart p + ((L.piece p).card - (r + 1)) < L.pieceStart p + (L.piece p).card by omega)
    ha) ?_
  rintro k₁ m₁ ⟨b, F₁, hk₁⟩
  have c47' := holds_frame F₁ c47 (by omega) (by omega)
  have c48' := holds_frame F₁ c48 (by omega) (by omega)
  have c49' := holds_frame F₁ c49 (by omega) (by omega)
  unfold Holds at b c47' c48' c49'
  mstep wordOpCells_spec (dst := 47) c47' b ss31_eval_add
  mstep addConstCell_spec (dst := 49) (k := 1) (by cell_read)
  mlast subConstCell_spec (dst := 48) (k := 1) (by cell_read)
  have e1 : L.pieceStart p + ((L.piece p).card - (r + 1)) + 1 =
      L.pieceStart p + ((L.piece p).card - r) := by omega
  have ecnt := ss31Cnt_succ L (legCenters31 L leg p) _ ha
  rw [e1] at ecnt
  refine ⟨⟨by omega, by cell_read [Holds], by cell_read [Holds, e1], ?_, ?_⟩, by omega⟩
  · unfold Holds
    rw [ecnt]
    simp (disch := omega) only [cellUpdate_other, cellUpdate_same]
  · intro i hi hW
    simp (disch := omega) only [cellUpdate_other]
    rw [F₁ i hi (by omega)]
    exact F i hi hW

public theorem ss31Count_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hB : L.B ≤ n) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} (st : Ss31Stat L leg m) (c44 : Holds m 44 (L.piece p).card)
    (c45 : Holds m 45 (L.pieceStart p)) :
    MemSpec ss31Count m fun k m' ↦
      Holds m' 47 (c31Cs L leg p).length ∧ FrameOn (fun a ↦ 47 ≤ a ∧ a < 58) m m' ∧
      k ≤ 104 * n + 20 := by
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  unfold Holds at c44 c45
  unfold ss31Count
  mstep storeConstCell_spec (k := 0) (dst := 47)
  mstep copyWordCell_spec (dst := 48) (by cell_read)
  mstep copyWordCell_spec (dst := 49) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 100) (Ss31CntInv L leg p m)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ss31CountBody_spec hv hB st h) (N := (L.piece p).card) ?_) ?_
  · refine ⟨le_rfl, by cell_read [Holds], by cell_read [Holds, Nat.sub_self, Nat.add_zero],
      ?_, by vr_frame⟩
    rw [Nat.sub_self, Nat.add_zero, (ss31Cnt_block L hv leg p).1]
    cell_read [Holds]
  · rintro k m' ⟨⟨-, -, -, c47, F⟩, hk⟩
    rw [Nat.sub_zero, (ss31Cnt_block L hv leg p).2, ← ss31_length] at c47
    refine ⟨c47, ?_, by omega⟩
    intro i hi hW
    rw [F i hi hW]

@[expose] public def ss31ScMove : Stmt :=
  .seq (wordOpCells .add 59 46 47) (.seq (derefWordCell 59 0 60) (.seq (copyWordCell 60 100)
  (.seq (addConstCell 61 59 1) (.seq (bumpCell 101 61 60 3) (.seq (wordOpCells .add 62 46 44)
  (.seq (addConstCell 62 62 1) (.seq (bumpCell 102 62 60 3) (ss31MoveUp 100))))))))

public theorem ss31ScMove_spec {D M K T : ℕ} {lo hi : ℕ → ℕ} {m : Mem (wordWidth 96 n)}
    (hD : 256 ≤ D) (hMK : M ≤ K) (fit : D + K + 1 + 3 * T + 1 < 2 ^ wordWidth 96 n)
    (c46 : Holds m 46 D) (c47 : Holds m 47 M) (c44 : Holds m 44 K) (hT : Holds m (D + M) T)
    (words : ∀ g, g < T → Holds m (D + M + 1 + 3 * g) (lo g) ∧
      Holds m (D + M + 1 + 3 * g + 1) (hi g)) :
    MemSpec ss31ScMove m fun k m' ↦
      (∀ g, g < T → Holds m' (D + K + 1 + 3 * g) (lo g) ∧
        Holds m' (D + K + 1 + 3 * g + 1) (hi g)) ∧
      FrameOn (fun a ↦ (59 ≤ a ∧ a < 63) ∨ (100 ≤ a ∧ a < 105) ∨
        (D + K + 1 ≤ a ∧ a < D + K + 1 + 3 * T)) m m' ∧ k ≤ 50 * T + 70 := by
  have hb := word_big n
  unfold Holds at c46 c47 c44 hT
  unfold ss31ScMove
  mstep wordOpCells_spec (dst := 59) c46 c47 ss31_eval_add
  mstep derefWordCell_spec (off := 0) (dst := 60) (p := D + M) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 100) (by cell_read)
  mstep addConstCell_spec (dst := 61) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 101) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 62) (by cell_read) (by cell_read) ss31_eval_add
  mstep addConstCell_spec (dst := 62) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 102) (by cell_read) (by cell_read)
  refine MemSpec.mono (ss31MoveUp_spec (C := 100) (src := D + M + 1) (dst := D + K + 1) (T := T)
    (lo := lo) (hi := hi) (by omega) (by omega) fit (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) (fun g hg ↦ ?_)) ?_
  · obtain ⟨a, b⟩ := words g hg
    unfold Holds at a b
    exact ⟨by cell_read [Holds], by cell_read [Holds]⟩
  · rintro k m' ⟨out, keeps, same, hk⟩
    refine ⟨out, ?_, by omega⟩
    intro i hi hW
    by_cases h : i < 100
    · rw [same i hi (Nat.zero_le _) h]
      simp (disch := omega) only [cellUpdate_other]
    · rw [keeps i hi (by omega) (by omega)]
      simp (disch := omega) only [cellUpdate_other]

@[expose] public def ss31HdrBody : Stmt :=
  .seq (subConstCell 49 49 1) (.seq (subConstCell 58 58 1) (.seq ss31Bit (.seq (subCells 60 60 50)
  (.seq (wordOpCells .add 59 46 60) (.seq (derefWordCell 59 0 61) (.seq (storeWordDeref 61 58 0)
    (subConstCell 48 48 1)))))))

@[expose] public def ss31Hdr : Stmt :=
  .seq (wordOpCells .add 58 46 44) (.seq (wordOpCells .add 59 46 47) (.seq (derefWordCell 59 0 61)
  (.seq (storeWordDeref 61 58 0) (.seq (copyWordCell 47 60) (.seq (wordOpCells .add 49 45 44)
    (.seq (copyWordCell 44 48) (whileCell 48 ss31HdrBody)))))))

@[expose] public def Ss31HdrInv (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    (D : ℕ) (row : ℕ → List (ℕ × ℕ)) (m₀ : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ (L.piece p).card ∧ Holds m 48 r ∧ Holds m 49 (L.pieceStart p + r) ∧ Holds m 58 (D + r) ∧
  Holds m 60 (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + r)) ∧
  (∀ k, r ≤ k → k ≤ (L.piece p).card →
    Holds m (D + k) (glTot row (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + k)))) ∧
  (∀ t, t ≤ ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + r) →
    Holds m (D + t) (glTot row t)) ∧
  FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ (D ≤ a ∧ a ≤ D + (L.piece p).card)) m₀ m

public theorem ss31HdrBody_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hB : L.B ≤ n) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {D : ℕ} {row : ℕ → List (ℕ × ℕ)} {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (hD : regionBase n .bfsWork ≤ D) (fitD : D + n + 1 < 2 ^ wordWidth 96 n)
    (st₀ : Ss31Stat L leg m₀) (c46 : Holds m₀ 46 D)
    (inv : Ss31HdrInv L leg p D row m₀ (r + 1) m) :
    MemSpec ss31HdrBody m fun k m' ↦ Ss31HdrInv L leg p D row m₀ r m' ∧ k ≤ 130 := by
  obtain ⟨hr, c48, c49, c58, c60, hdr, old, F⟩ := inv
  have sdf := ss31_sd_facts n
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have bfs : 256 ≤ regionBase n .bfsWork := by
    have := low_le_seg n
    have e : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
    omega
  have st := st₀.frame F (fun a h ↦ by omega)
  have c46' : Holds m 46 D := holds_frame F c46 (by omega) (by omega)
  have ha : L.pieceStart p + r < n := by omega
  have ecnt := ss31Cnt_succ L (legCenters31 L leg p) _ ha
  rw [show L.pieceStart p + r + 1 = L.pieceStart p + (r + 1) by omega] at ecnt
  have tle := ss31Cnt_le L hv leg p r (by omega)
  have oldT := old (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + r)) (by rw [ecnt]; omega)
  unfold Holds at c48 c49 c58 c60 c46' oldT
  unfold ss31HdrBody
  mstep subConstCell_spec (dst := 49) (k := 1) c49
  mstep subConstCell_spec (dst := 58) (k := 1) (by cell_read)
  refine MemSpec.bind (ss31Bit_stat hv hB
    (st.frame (W := fun a ↦ a = 49 ∨ a = 58) (by vr_frame) (fun a h ↦ by omega))
    (p := p) (i := L.pieceStart p + r)
    (by cell_read [Holds, show L.pieceStart p + (r + 1) - 1 = L.pieceStart p + r by omega])
    (by omega) (by omega) ha) ?_
  rintro k₁ m₁ ⟨b, F₁, hk₁⟩
  have r60 := holds_frame F₁ (show Holds _ 60 _ by unfold Holds; cell_read) (by omega) (by omega)
  have r46 := holds_frame F₁ (show Holds _ 46 D by unfold Holds; cell_read) (by omega) (by omega)
  have r58 := holds_frame F₁ (show Holds _ 58 (D + r) by
    unfold Holds; cell_read [show D + (r + 1) - 1 = D + r by omega]) (by omega) (by omega)
  have r48 := holds_frame F₁ (show Holds _ 48 (r + 1) by unfold Holds; cell_read) (by omega)
    (by omega)
  have r49 := holds_frame F₁ (show Holds _ 49 (L.pieceStart p + r) by
    unfold Holds; cell_read [show L.pieceStart p + (r + 1) - 1 = L.pieceStart p + r by omega])
    (by omega) (by omega)
  have rT := holds_frame F₁ (show Holds _ (D + ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + r))
    (glTot row (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + r))) by
      unfold Holds; cell_read) (by omega) (by omega)
  rw [ecnt] at r60
  unfold Holds at b r60 r46 r58 r48 r49 rT
  mstep subCells_spec (dst := 60) r60 b (bLt := by split_ifs <;> omega) (le := by split_ifs <;> omega)
  mstep wordOpCells_spec (dst := 59) (by cell_read) (by cell_read [Nat.add_sub_cancel]) ss31_eval_add
  mstep derefWordCell_spec (off := 0) (dst := 61)
    (p := D + ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + r)) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := D + r) (by cell_read) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 48) (k := 1) (by cell_read)) ?_
  intro k m' h
  obtain ⟨hk, hm⟩ := h
  subst hk
  have Fb : FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ a = D + r) m m' := by
    intro i hi hW
    rw [hm]
    simp (disch := omega) only [cellUpdate_other]
    rw [F₁ i hi (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  refine ⟨⟨by omega, by rw [hm]; cell_read [Holds, Nat.add_sub_cancel], by rw [hm]; unfold Holds; cell_read,
    by rw [hm]; unfold Holds; cell_read, by rw [hm]; cell_read [Holds, Nat.add_sub_cancel], fun k hk1 hk2 ↦ ?_,
    fun t ht ↦ ?_, F.trans (Fb.mono fun i h ↦ by omega)⟩, by omega⟩
  · by_cases e : k = r
    · subst e
      rw [hm]
      unfold Holds
      cell_read
    · exact holds_frame Fb (hdr k (by omega) hk2) (by omega) (by omega)
  · by_cases e : t = r
    · subst e
      have : ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + t) = t := by omega
      have h' : Holds m' (D + t) (glTot row (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + t))) := by
        rw [hm]; unfold Holds; cell_read
      rwa [this] at h'
    · exact holds_frame Fb (old t (by rw [ecnt]; omega)) (by omega) (by omega)

public theorem ss31Hdr_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hB : L.B ≤ n) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {D : ℕ} {row : ℕ → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (hD : regionBase n .bfsWork ≤ D) (fitD : D + n + 1 < 2 ^ wordWidth 96 n)
    (st : Ss31Stat L leg m) (c46 : Holds m 46 D) (c47 : Holds m 47 (c31Cs L leg p).length)
    (c44 : Holds m 44 (L.piece p).card) (c45 : Holds m 45 (L.pieceStart p))
    (old : ∀ t, t ≤ (c31Cs L leg p).length → Holds m (D + t) (glTot row t)) :
    MemSpec ss31Hdr m fun k m' ↦
      (∀ k, k ≤ (L.piece p).card →
        Holds m' (D + k) (glTot row (ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + k)))) ∧
      FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ (D ≤ a ∧ a ≤ D + (L.piece p).card)) m m' ∧
      k ≤ 134 * n + 60 := by
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have bfs : 256 ≤ regionBase n .bfsWork := by
    have := low_le_seg n
    have e : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
    omega
  have eM : (c31Cs L leg p).length =
      ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + (L.piece p).card) := by
    rw [(ss31Cnt_block L hv leg p).2, ss31_length]
  have hMK : (c31Cs L leg p).length ≤ (L.piece p).card := by
    have := ss31Cnt_le L hv leg p (L.piece p).card le_rfl
    omega
  have oM := old _ le_rfl
  unfold Holds at c46 c47 c44 c45 oM
  unfold ss31Hdr
  mstep wordOpCells_spec (dst := 58) c46 c44 ss31_eval_add
  mstep wordOpCells_spec (dst := 59) (by cell_read) (by cell_read) ss31_eval_add
  mstep derefWordCell_spec (off := 0) (dst := 61) (p := D + (c31Cs L leg p).length) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := D + (L.piece p).card) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 60) (by cell_read)
  mstep wordOpCells_spec (dst := 49) (by cell_read) (by cell_read) ss31_eval_add
  refine MemSpec.bind (copyWordCell_spec (dst := 48) (by cell_read)) ?_
  intro k₀ m₀ h
  obtain ⟨hk₀, hm₀⟩ := h
  have F₀ : FrameOn (fun a ↦ (47 ≤ a ∧ a < 62) ∨ a = D + (L.piece p).card) m m₀ := by
    rw [hm₀]; vr_frame
  refine MemSpec.mono (MemSpec.countdown_const (c := 130) (Ss31HdrInv L leg p D row m)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ss31HdrBody_spec hv hB hD fitD st (by unfold Holds; exact c46) h)
    (N := (L.piece p).card) ?_) ?_
  · refine ⟨le_rfl, by rw [hm₀]; cell_read [Holds], by rw [hm₀]; cell_read [Holds],
      by rw [hm₀]; cell_read [Holds], by rw [hm₀, ← eM]; cell_read [Holds], fun k h1 h2 ↦ ?_,
      fun t ht ↦ ?_, F₀.mono fun i h ↦ by omega⟩
    · obtain rfl : k = (L.piece p).card := by omega
      rw [hm₀, ← eM]
      unfold Holds
      cell_read
    · rw [← eM] at ht
      by_cases e : t = (L.piece p).card
      · subst e
        obtain e2 : (c31Cs L leg p).length = (L.piece p).card := by omega
        have h' : Holds m₀ (D + (L.piece p).card) (glTot row (c31Cs L leg p).length) := by
          rw [hm₀]; unfold Holds; cell_read
        rwa [e2] at h'
      · exact holds_frame F₀ (old t ht) (by omega) (by omega)
  · rintro k m' ⟨⟨-, -, -, -, -, hdr, -, F⟩, hk⟩
    exact ⟨fun k hk ↦ hdr k (Nat.zero_le _) hk, F, by subst hk₀; omega⟩

@[expose] public def c31Sc : Stmt :=
  .seq ss31ScSetup (.seq ss31Count (.seq ss31ScMove ss31Hdr))

public theorem ss31_oldWords {w : ℕ} {m : Mem w} {D M : ℕ} {row : ℕ → List (ℕ × ℕ)}
    (rl : RowList74 m D (glRows row M)) :
    ∀ g, g < glTot row M →
      ((ss31Flat row M).getD g (0, 0)).1 < 2 ^ w ∧ ((ss31Flat row M).getD g (0, 0)).2 < 2 ^ w ∧
      Holds m (D + M + 1 + 3 * g) ((ss31Flat row M).getD g (0, 0)).1 ∧
      Holds m (D + M + 1 + 3 * g + 1) ((ss31Flat row M).getD g (0, 0)).2 := by
  intro g hg
  obtain ⟨t, ht, j, hj, rfl⟩ := ss31_decomp row M g hg
  have htl : t < (glRows row M).length := by rw [glRows_length]; exact ht
  have r := rl.2.2.2 t htl
  rw [glRows_getElem, ss31_runsBefore_gl row t ht.le, glRows_length] at r
  obtain ⟨b1, b2, w1, w2⟩ := runPairWords_iff.mp r j hj
  rw [ss31Flat_get row M t j ht hj, getElem!_pos (row t) j hj]
  refine ⟨b1, b2, ?_, ?_⟩
  · unfold Holds; rw [show D + M + 1 + 3 * (glTot row t + j) = D + M + 1 + 3 * glTot row t + 3 * j
      by ring]; exact w1
  · unfold Holds; rw [show D + M + 1 + 3 * (glTot row t + j) + 1 =
      D + M + 1 + 3 * glTot row t + 3 * j + 1 by ring]; exact w2

public theorem c31Sc_spec : C31ScatterSpec c31Sc 300 := by
  intro n ctx L leg p dst row m hn hp st hd0 c178 c188 c190 rl cells
  have hv := st.valid
  have hB := st.sizes.2.1
  obtain ⟨-, -, sl1, sl2, -, -, -, -, -, -, -, -, lB, -, big, room⟩ := c31_lay n dst
  have hK := L.pieceStart_add_card_le p
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have eM : (c31Cs L leg p).length =
      ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + (L.piece p).card) := by
    rw [(ss31Cnt_block L hv leg p).2, ss31_length]
  have hMK : (c31Cs L leg p).length ≤ (L.piece p).card := by
    have := ss31Cnt_le L hv leg p (L.piece p).card le_rfl
    omega
  rw [glRows_cells] at cells
  have hD : regionBase n .bfsWork ≤ slotBase74 n dst := by omega
  have fitD : slotBase74 n dst + n + 1 < 2 ^ wordWidth 96 n := by omega

  unfold c31Sc
  refine MemSpec.bind (ss31ScSetup_spec (D := slotBase74 n dst) st c178 c188) ?_
  rintro k₁ m₁ ⟨c40, c41, c42, c43, c44, c45, c46, F₁, hk₁⟩
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  have stat₁ : Ss31Stat L leg m₁ := by
    refine ⟨c40, c41, c42, c43, holds_frame F₁ c190 (by omega) (by omega), fun j ↦ ?_,
      fun v ↦ ?_⟩
    · have := j.isLt
      exact holds_frame F₁ (st.member j) (by unfold stVec at sd2 ⊢; omega)
        (by unfold stVec; omega)
    · have := v.isLt
      exact holds_frame F₁ (st.bdIdx v) (by unfold stVec at sd2 ⊢; omega)
        (by unfold stVec; omega)

  refine MemSpec.bind (ss31Count_spec hv hB stat₁ c44 c45) ?_
  rintro k₂ m₂ ⟨c47, F₂, hk₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → ¬ (47 ≤ a ∧ a < 58) → a < 2 ^ wordWidth 96 n →
      Holds m₂ a v := fun h wa fa ↦ holds_frame F₂ h fa wa
  have hdr0 : ∀ t, t ≤ (c31Cs L leg p).length →
      Holds m₂ (slotBase74 n dst + t) (glTot row t) := by
    intro t ht
    have h := rl.2.2.1 t (by rw [glRows_length]; exact ht)
    rw [ss31_runsBefore_gl row t ht] at h
    exact t2 (holds_frame F₁ h (by omega) (by omega)) (by omega) (by omega)

  refine MemSpec.bind (ss31ScMove_spec (D := slotBase74 n dst) (M := (c31Cs L leg p).length)
    (K := (L.piece p).card) (T := glTot row (c31Cs L leg p).length)
    (lo := fun g ↦ ((ss31Flat row (c31Cs L leg p).length).getD g (0, 0)).1)
    (hi := fun g ↦ ((ss31Flat row (c31Cs L leg p).length).getD g (0, 0)).2)
    (by omega) hMK (by omega) (t2 c46 (by omega) (by omega)) c47
    (t2 c44 (by omega) (by omega)) (hdr0 _ le_rfl) (fun g hg ↦ ?_)) ?_
  · obtain ⟨-, -, w1, w2⟩ := ss31_oldWords rl g hg
    exact ⟨t2 (holds_frame F₁ w1 (by omega) (by omega)) (by omega) (by omega),
      t2 (holds_frame F₁ w2 (by omega) (by omega)) (by omega) (by omega)⟩
  rintro k₃ m₃ ⟨moved, F₃, hk₃⟩
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → (a < 59 ∨ 63 ≤ a) → (a < 100 ∨ 105 ≤ a) →
      (a < slotBase74 n dst + (L.piece p).card + 1 ∨
        slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row (c31Cs L leg p).length ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₃ a v := fun h a1 a2 a3 fa ↦
    holds_frame F₃ h fa (by omega)
  have stat₃ : Ss31Stat L leg m₃ :=
    (stat₁.frame F₂ fun a h ↦ by omega).frame F₃ fun a h ↦ by omega

  refine MemSpec.mono (ss31Hdr_spec (D := slotBase74 n dst) (row := row) hv hB hD fitD stat₃
    (t3 (t2 c46 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (t3 c47 (by omega) (by omega) (by omega) (by omega))
    (t3 (t2 c44 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (t3 (t2 c45 (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega))
    (fun t ht ↦ t3 (hdr0 t ht) (by omega) (by omega) (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨hdr, F₄, hk₄⟩
  have eR := ss31_newRunsBefore L hv leg p row
  have hlen := L.pieceRows74_length p (c31Out (c31Cs L leg p) row)
  have eRK : runsBefore (L.pieceRows74 p (c31Out (c31Cs L leg p) row)) (L.piece p).card =
      glTot row (c31Cs L leg p).length := by rw [eR _ le_rfl, ← eM]
  have cntMono : ∀ a b, a ≤ b → ss31Cnt L (legCenters31 L leg p) a ≤
      ss31Cnt L (legCenters31 L leg p) b := fun a b h ↦
    card_le_card fun u hu ↦ by
      simp only [mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩
  refine ⟨⟨by rw [hlen], by rw [hlen, eRK]; omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_, ?_⟩
  · rw [hlen] at hi
    rw [eR i hi]
    exact hdr i hi
  · have hi' : i < (L.piece p).card := by rwa [hlen] at hi
    rw [hlen, eR i hi'.le, ss31_newRow L leg p row hi' hi]
    split_ifs with hm
    · have hsucc := ss31Cnt_succ L (legCenters31 L leg p) _ (ss31_pos_lt L p hi')
      rw [if_pos hm] at hsucc
      have tlt : ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + i) <
          (c31Cs L leg p).length := by
        have := cntMono (L.pieceStart p + i + 1) (L.pieceStart p + (L.piece p).card) (by omega)
        omega
      set t := ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + i) with ht
      have gm := glTot_mono row (show t + 1 ≤ (c31Cs L leg p).length by omega)
      rw [glTot_succ] at gm
      refine runPairWords_iff.mpr fun j hj ↦ ?_
      have hg : glTot row t + j < glTot row (c31Cs L leg p).length := by omega
      obtain ⟨b1, b2, -, -⟩ := ss31_oldWords rl _ hg
      obtain ⟨w1, w2⟩ := moved _ hg
      have ef := ss31Flat_get row (c31Cs L leg p).length t j tlt hj
      rw [getElem!_pos (row t) j hj] at ef
      rw [ef] at b1 b2 w1 w2
      refine ⟨b1, b2, ?_, ?_⟩
      · have := holds_frame F₄ w1 (by omega) (by omega)
        unfold Holds at this
        rw [show slotBase74 n dst + (L.piece p).card + 1 + 3 * (glTot row t + j) =
          slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row t + 3 * j by ring] at this
        exact this
      · have := holds_frame F₄ w2 (by omega) (by omega)
        unfold Holds at this
        rw [show slotBase74 n dst + (L.piece p).card + 1 + 3 * (glTot row t + j) + 1 =
          slotBase74 n dst + (L.piece p).card + 1 + 3 * glTot row t + 3 * j + 1 by ring] at this
        exact this
    · trivial
  · intro i hi hW
    unfold c31ScW at hW
    rw [F₄ i hi (by omega), F₃ i hi (by omega), F₂ i hi (by omega), F₁ i hi (by omega)]
  · omega

end Scatter

section Sel

variable {n : ℕ}

@[expose] public def ss31SelSetup : Stmt :=
  .seq (addConstCell 51 193 1) (.seq (bumpCell 40 227 51 3) (.seq (addConstCell 40 40 16)
  (.seq (bumpCell 41 227 51 2) (.seq (addConstCell 41 41 16) (.seq (storeConstCell 0 42)
  (.seq (storeConstCell 2 43) (.seq (bumpCell 58 227 51 8) (.seq (addConstCell 58 58 16)
  (.seq (bumpCell 59 58 178 1) (.seq (derefWordCell 59 0 44) (.seq (bumpCell 58 227 51 7)
  (.seq (addConstCell 58 58 16) (.seq (bumpCell 59 58 178 1) (derefWordCell 59 0 45))))))))))))))

public theorem ss31SelSetup_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (c178 : Holds m 178 p) :
    MemSpec ss31SelSetup m fun k m' ↦
      Holds m' 40 (regionBase n .staticData + stVec n 3) ∧
      Holds m' 41 (regionBase n .staticData + stVec n 2) ∧ Holds m' 42 0 ∧ Holds m' 43 2 ∧
      Holds m' 44 (L.piece p).card ∧ Holds m' 45 (L.pieceStart p) ∧
      FrameOn (fun a ↦ 40 ≤ a ∧ a < 60) m m' ∧ k ≤ 150 := by
  obtain ⟨sd1, sd2, -⟩ := ss31_sd_facts n
  have hb := word_big n
  obtain ⟨cN, -, -⟩ := st.sizes
  have hp := p.isLt
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have hK := st.pSize p
  have hS := st.pStart p
  have e8 : regionBase n .staticData + stVec n 8 + p =
      regionBase n .staticData + 8 * (n + 1) + 16 + p := by unfold stVec; ring
  have e7 : regionBase n .staticData + stVec n 7 + p =
      regionBase n .staticData + 7 * (n + 1) + 16 + p := by unfold stVec; ring
  have s13 : stVec n 8 + p ≤ stVec n 13 + n := by unfold stVec; omega
  have sd2' := sd2
  unfold stVec at sd2'
  rw [e8] at hK
  rw [e7] at hS
  unfold Holds at dN dS hK hS c178
  unfold ss31SelSetup
  mstep addConstCell_spec (dst := 51) (k := 1) dN
  mstep bumpCell_spec (mult := 3) (dst := 40) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 40) (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 41) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 41) (k := 16) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 42)
  mstep storeConstCell_spec (k := 2) (dst := 43)
  mstep bumpCell_spec (mult := 8) (dst := 58) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 58) (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 59) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 44) (by cell_read)
    (by unfold stVec at s13; cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 58) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 58) (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 59) (by cell_read) (by cell_read)
  mlast derefWordCell_spec (off := 0) (dst := 45) (by cell_read)
    (by unfold stVec at s13; cell_read)
  have e3 : regionBase n .staticData + 3 * (n + 1) + 16 = regionBase n .staticData + stVec n 3 := by
    unfold stVec; ring
  have e2 : regionBase n .staticData + 2 * (n + 1) + 16 = regionBase n .staticData + stVec n 2 := by
    unfold stVec; ring
  refine ⟨by rw [← e3]; cell_read [Holds], by rw [← e2]; cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by vr_frame, by omega⟩

@[expose] public def ss31SelAddr : Stmt :=
  .seq (wordOpCells .add 80 214 195) (.seq (wordOpCells .add 81 193 193) (.seq (addConstCell 81 81 1)
  (.seq (mulCells 82 189 81) (.seq (wordOpCells .add 83 80 82) (.seq (bumpCell 83 83 193 2)
  (.seq (derefWordCell 83 0 84) (.seq (storeConstCell 73 86) (.seq (mulCells 85 86 81)
  (.seq (wordOpCells .add 87 80 85) (.seq (mulCells 88 84 47) (.seq (wordOpCells .add 89 87 88)
  (.seq (copyWordCell 236 31) (.seq (copyWordCell 47 256) (.seq (copyWordCell 175 264)
  (.seq (bumpCell 265 235 193 3) (.seq (addConstCell 265 265 1) (.seq (copyWordCell 175 270)
  (.seq (bumpCell 271 235 193 2) (.seq (copyWordCell 84 276) (.seq (copyWordCell 44 48)
  (.seq (copyWordCell 45 49) (.seq (copyWordCell 187 67) (.seq (copyWordCell 236 65)
  (.seq (copyWordCell 89 73) (.seq (wordOpCells .add 71 187 44)
    (addConstCell 71 71 1))))))))))))))))))))))))))

public theorem ss31SelAddr_spec {M K PS N S0 f P LG q : ℕ} {m : Mem (wordWidth 96 n)}
    (hf : f < 73) (hq : q ≤ n) (hM : M ≤ n)
    (c47 : Holds m 47 M) (c44 : Holds m 44 K) (c45 : Holds m 45 PS) (c175 : Holds m 175 N)
    (c187 : Holds m 187 S0) (c189 : Holds m 189 f) (c193 : Holds m 193 n)
    (c195 : Holds m 195 (seg n)) (c214 : Holds m 214 (lay31RepTab n)) (c235 : Holds m 235 P)
    (c236 : Holds m 236 LG) (cq : Holds m (repIdBase31 n f + 2 * n) q) :
    MemSpec ss31SelAddr m fun k m' ↦
      Holds m' 31 LG ∧ Holds m' 256 M ∧ Holds m' (256 + 8) N ∧ Holds m' (256 + 9) (P + 3 * n + 1) ∧
      Holds m' (256 + 14) N ∧ Holds m' (256 + 15) (P + 2 * n) ∧ Holds m' (256 + 20) q ∧
      Holds m' 48 K ∧ Holds m' 49 PS ∧ Holds m' 67 S0 ∧ Holds m' 65 LG ∧
      Holds m' 73 (cwSD n q M) ∧ Holds m' 71 (S0 + K + 1) ∧
      FrameOn (fun a ↦ a = 31 ∨ (48 ≤ a ∧ a < 90) ∨ (256 ≤ a ∧ a < 277)) m m' ∧ k ≤ 250 := by
  have hb := word_big n
  have q512 := quadratic_le_seg n
  have hb2 : 2048 < 2 ^ wordWidth 96 n := by
    have := regionBase_lt n .input
    have e : regionBase n .input = 1 * seg n := by simp [regionBase, segBase, Region74.index]
    nlinarith
  have e31 : lay31RepTab n + seg n = segBase n 31 := by
    simp [lay31RepTab, segBase]; ring
  have eI : segBase n 31 + f * (n + n + 1) + 2 * n = repIdBase31 n f + 2 * n := by
    simp only [repIdBase31, lay31RepIdArr, lay31RepId]; ring
  have eTb : segBase n 31 + 73 * (n + n + 1) = cwTb n := by unfold cwTb; ring
  have big31 : repIdBase31 n f + 2 * n < 2 ^ wordWidth 96 n := by
    have := segBase_lt (n := n) (r := 31) (a := f * (2 * n + 1) + 2 * n) (by norm_num) (by
      have : f * (2 * n + 1) ≤ 72 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith)
    simpa [repIdBase31, lay31RepIdArr, lay31RepId, Nat.add_assoc] using this
  have big' : lay31RepTab n + seg n + f * (n + n + 1) + 2 * n < 2 ^ wordWidth 96 n := by
    rw [e31, eI]; exact big31
  have rt : 256 ≤ lay31RepTab n := by
    have := low_le_seg n
    have e : lay31RepTab n = 30 * seg n := rfl
    omega
  rw [← eI, ← e31] at cq
  unfold Holds at c47 c44 c45 c175 c187 c189 c193 c195 c214 c235 c236 cq
  unfold ss31SelAddr
  mstep wordOpCells_spec (dst := 80) c214 c195 ss31_eval_add
  mstep wordOpCells_spec (dst := 81) (by cell_read) (by cell_read) ss31_eval_add
  mstep addConstCell_spec (dst := 81) (k := 1) (by cell_read)
  mstep mulCells_spec (dst := 82) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 83) (by cell_read) (by cell_read) ss31_eval_add
  mstep bumpCell_spec (mult := 2) (dst := 83) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 84) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 73) (dst := 86)
  mstep mulCells_spec (dst := 85) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 87) (by cell_read) (by cell_read) ss31_eval_add
  mstep mulCells_spec (dst := 88) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 89) (by cell_read) (by cell_read) ss31_eval_add
  mstep copyWordCell_spec (dst := 31) (by cell_read)
  mstep copyWordCell_spec (dst := 256) (by cell_read)
  mstep copyWordCell_spec (dst := 264) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 265) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 265) (k := 1) (by cell_read)
  mstep copyWordCell_spec (dst := 270) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 271) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 276) (by cell_read)
  mstep copyWordCell_spec (dst := 48) (by cell_read)
  mstep copyWordCell_spec (dst := 49) (by cell_read)
  mstep copyWordCell_spec (dst := 67) (by cell_read)
  mstep copyWordCell_spec (dst := 65) (by cell_read)
  mstep copyWordCell_spec (dst := 73) (by cell_read)
  mstep wordOpCells_spec (dst := 71) (by cell_read) (by cell_read) ss31_eval_add
  mlast addConstCell_spec (dst := 71) (k := 1) (by cell_read)
  have eSD : lay31RepTab n + seg n + 73 * (n + n + 1) + q * M = cwSD n q M := by
    rw [e31, eTb]; rfl
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by rw [← eSD]; cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

@[expose] public def ss31Ptr (L : StaticData74 n) (p : Fin L.count) (rowIn : Fin n → List (ℕ × ℕ))
    (S0 : ℕ) (v : Fin n) : ℕ :=
  S0 + (L.piece p).card + 1 +
    3 * runsBefore (L.pieceRows74 p rowIn) ((L.member.symm v : ℕ) - L.pieceStart p)

@[expose] public def ss31SelBody : Stmt :=
  .seq ss31Bit (.seq (bumpCell 63 40 49 1) (.seq (derefWordCell 63 0 64)
  (.seq (storeWordDeref 64 65 0) (.seq (derefWordCell 67 0 68) (.seq (derefWordCell 67 1 69)
  (.seq (subCells 70 69 68) (.seq (bumpCell 72 71 68 3) (.seq (storeWordDeref 72 73 0)
  (.seq (storeWordDeref 70 73 1) (.seq (bumpCell 65 65 50 1) (.seq (bumpCell 73 73 50 2)
  (.seq (addConstCell 49 49 1) (.seq (addConstCell 67 67 1) (subConstCell 48 48 1))))))))))))))

@[expose] public def ss31SelW (n LG SD : ℕ) (a : ℕ) : Prop :=
  (48 ≤ a ∧ a < 71) ∨ a = 72 ∨ a = 73 ∨ (LG ≤ a ∧ a < LG + n) ∨ (SD ≤ a ∧ a < SD + 2 * n + 2)

@[expose] public def Ss31SelInv (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    (rowIn : Fin n → List (ℕ × ℕ)) (S0 LG SD : ℕ) (m₀ : Mem (wordWidth 96 n)) (r : ℕ)
    (m : Mem (wordWidth 96 n)) : Prop :=
  r ≤ (L.piece p).card ∧ Holds m 48 r ∧
  Holds m 49 (L.pieceStart p + ((L.piece p).card - r)) ∧
  Holds m 67 (S0 + ((L.piece p).card - r)) ∧
  Holds m 65 (LG + ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + ((L.piece p).card - r))) ∧
  Holds m 73 (SD + 2 * ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + ((L.piece p).card - r))) ∧
  (∀ t (ht : t < (c31Cs L leg p).length),
    t < ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + ((L.piece p).card - r)) →
    Holds m (LG + t) ((c31Cs L leg p)[t] : ℕ) ∧
    Holds m (SD + 2 * t) (ss31Ptr L p rowIn S0 (c31Cs L leg p)[t]) ∧
    Holds m (SD + 2 * t + 1) (rowIn (c31Cs L leg p)[t]).length) ∧
  FrameOn (ss31SelW n LG SD) m₀ m

public theorem ss31_cs_at (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    {i : ℕ} (hi : i < n) (hm : L.member ⟨i, hi⟩ ∈ legCenters31 L leg p) :
    ∃ h : ss31Cnt L (legCenters31 L leg p) i < (c31Cs L leg p).length,
      (c31Cs L leg p)[ss31Cnt L (legCenters31 L leg p) i] = L.member ⟨i, hi⟩ := by
  have hc := (mem_c31Cs L leg p _).mpr hm
  have e := ss31_idxOf L leg p hc
  simp only [Equiv.symm_apply_apply] at e
  have hl := List.idxOf_lt_length_of_mem hc
  rw [e] at hl
  refine ⟨hl, ?_⟩
  have := List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)
  simp only [e] at this
  exact this

public theorem ss31SelBody_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hB : L.B ≤ n) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {rowIn : Fin n → List (ℕ × ℕ)} {S0 LG SD : ℕ} {m₀ m : Mem (wordWidth 96 n)} {r : ℕ}
    (st₀ : Ss31Stat L leg m₀) (c71 : Holds m₀ 71 (S0 + (L.piece p).card + 1))
    (list : RowList74 m₀ S0 (L.pieceRows74 p rowIn))
    (hLG : regionBase n .bfsWork ≤ LG) (hSD : regionBase n .bfsWork ≤ SD)
    (fitLG : LG + n < 2 ^ wordWidth 96 n) (fitSD : SD + 2 * n + 2 < 2 ^ wordWidth 96 n)
    (hS0 : 74 ≤ S0) (fitS0 : S0 + (L.piece p).card + 1 < 2 ^ wordWidth 96 n) (hLS : LG + n ≤ SD)
    (offS0 : ∀ i, i ≤ (L.piece p).card → ¬ ss31SelW n LG SD (S0 + i))
    (inv : Ss31SelInv L leg p rowIn S0 LG SD m₀ (r + 1) m) :
    MemSpec ss31SelBody m fun k m' ↦ Ss31SelInv L leg p rowIn S0 LG SD m₀ r m' ∧ k ≤ 200 := by
  obtain ⟨hr, c48, c49, c67, c65, c73, ent, F⟩ := inv
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have bfs : 256 ≤ regionBase n .bfsWork := by
    have := low_le_seg n
    have e : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
    omega
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  unfold stVec at sd2
  set K := (L.piece p).card with hKdef
  set k := K - (r + 1) with hkdef
  have hkK : k < K := by omega
  have ha : L.pieceStart p + k < n := by omega
  have st := st₀.frame F (fun a h ↦ by unfold ss31SelW at h; omega)
  obtain ⟨a40, -, -, -, -, a6, -⟩ := st
  have hlen := L.pieceRows74_length p rowIn
  have h0 := holds_frame F (list.2.2.1 k (by omega)) (by omega) (offS0 k (by omega))
  have h1 := holds_frame F (list.2.2.1 (k + 1) (by omega)) (by omega) (offS0 (k + 1) (by omega))
  have c71' := holds_frame F c71 (by omega) (by unfold ss31SelW; omega)
  have mv := a6 ⟨L.pieceStart p + k, ha⟩
  unfold stVec at mv
  simp only [Fin.val_mk] at mv
  have tle := ss31Cnt_le L hv leg p k (by omega)
  have ecnt := ss31Cnt_succ L (legCenters31 L leg p) _ ha
  have e1 : L.pieceStart p + k + 1 = L.pieceStart p + (K - r) := by omega
  rw [e1] at ecnt
  have erb := runsBefore_succ (rows := L.pieceRows74 p rowIn) (i := k) (by omega)
  rw [StaticData74.pieceRows74_getElem] at erb
  unfold ss31SelBody
  refine MemSpec.bind (ss31Bit_stat hv hB (st₀.frame F (fun a h ↦ by unfold ss31SelW at h; omega))
    (p := p) c49 (by omega) (by omega) ha) ?_
  rintro k₁ m₁ ⟨b, F₁, hk₁⟩
  have g : ∀ {a v : ℕ}, Holds m a v → (a < 50 ∨ 58 ≤ a) → a < 2 ^ wordWidth 96 n →
      Holds m₁ a v := fun h a1 fa ↦ holds_frame F₁ h fa (by omega)
  have c48' := g c48 (by omega) (by omega)
  have c49' := g c49 (by omega) (by omega)
  have c67' := g c67 (by omega) (by omega)
  have c65' := g c65 (by omega) (by omega)
  have c73' := g c73 (by omega) (by omega)
  have c71'' := g c71' (by omega) (by omega)
  have a40' := g a40 (by omega) (by omega)
  have h0' := g h0 (by omega) (by omega)
  have h1' := g h1 (by omega) (by omega)
  have mv' := g mv (by omega) (by omega)
  have mono := runsBefore_mono (rows := L.pieceRows74 p rowIn) (show k ≤ k + 1 by omega)
  unfold Holds at b c48' c49' c67' c65' c73' c71'' a40' h0' h1' mv'
  unfold stVec at a40'
  rw [← Nat.add_assoc] at h1'
  have offk := offS0 k (by omega)
  have offk1 := offS0 (k + 1) (by omega)
  unfold ss31SelW at offk offk1
  mstep bumpCell_spec (mult := 1) (dst := 63) a40' c49'
  mstep derefWordCell_spec (off := 0) (dst := 64) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 68) (p := S0 + k) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (dst := 69) (p := S0 + k) (by cell_read) (by cell_read)
  have rbk : runsBefore (L.pieceRows74 p rowIn) k < 2 ^ wordWidth 96 n := by
    have := list.2.1
    have := runsBefore_mono (rows := L.pieceRows74 p rowIn) (show k ≤ (L.pieceRows74 p rowIn).length by omega)
    omega
  mstep subCells_spec (dst := 70) (by cell_read) (by cell_read) (bLt := rbk) (le := mono)
  mstep bumpCell_spec (mult := 3) (dst := 72) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 65) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 73) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 49) (k := 1) (by cell_read)
  mstep addConstCell_spec (dst := 67) (k := 1) (by cell_read)
  refine MemSpec.mono (subConstCell_spec (dst := 48) (k := 1) (by cell_read)) ?_
  intro c m' h
  obtain ⟨hc, hm⟩ := h
  subst hc
  set t := ss31Cnt L (legCenters31 L leg p) (L.pieceStart p + k) with htdef
  have Fb : FrameOn (fun a ↦ (48 ≤ a ∧ a < 71) ∨ a = 72 ∨ a = 73 ∨ a = LG + t ∨ a = SD + 2 * t ∨
      a = SD + 2 * t + 1) m m' := by
    intro i hi hW
    rw [hm]
    simp (disch := omega) only [cellUpdate_other]
    rw [F₁ i hi (by omega)]
  have e2 : S0 + k + 1 = S0 + (K - r) := by omega
  refine ⟨⟨by omega, by rw [hm]; cell_read [Holds, Nat.add_sub_cancel],
    by rw [hm]; unfold Holds; rw [← e1]; cell_read,
    by rw [hm]; unfold Holds; rw [← e2]; cell_read,
    by rw [hm]; unfold Holds; rw [ecnt]
       simp (disch := omega) only [cellUpdate_other, cellUpdate_same, one_mul, Nat.add_assoc],
    by rw [hm]; unfold Holds; rw [ecnt]
       simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.mul_add, Nat.add_assoc],
    fun t' ht' hlt ↦ ?_, F.trans (Fb.mono fun i h ↦ by unfold ss31SelW; omega)⟩, by omega⟩
  rw [ecnt] at hlt
  by_cases hlt2 : t' < t
  · obtain ⟨x1, x2, x3⟩ := ent t' ht' hlt2
    exact ⟨holds_frame Fb x1 (by omega) (by omega), holds_frame Fb x2 (by omega) (by omega),
      holds_frame Fb x3 (by omega) (by omega)⟩
  · by_cases hmv : L.member ⟨L.pieceStart p + k, ha⟩ ∈ legCenters31 L leg p
    · obtain ⟨hl3, hcs⟩ := ss31_cs_at L leg p ha hmv
      have et : t' = t := by
        rw [if_pos hmv] at hlt
        omega
      subst et
      have hcs' : (c31Cs L leg p)[t] = L.member ⟨L.pieceStart p + k, ha⟩ := hcs
      have eptr : ss31Ptr L p rowIn S0 (c31Cs L leg p)[t] =
          S0 + K + 1 + 3 * runsBefore (L.pieceRows74 p rowIn) k := by
        rw [hcs']
        simp [ss31Ptr, hKdef]
      have elen : (rowIn (c31Cs L leg p)[t]).length =
          runsBefore (L.pieceRows74 p rowIn) (k + 1) - runsBefore (L.pieceRows74 p rowIn) k := by
        rw [hcs', erb]
        simp
      rw [eptr, elen, hcs']
      refine ⟨by rw [hm]; unfold Holds; cell_read, by rw [hm]; unfold Holds; cell_read,
        by rw [hm]; unfold Holds; cell_read⟩
    · rw [if_neg hmv] at hlt
      omega

public theorem ss31SelScan_spec {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (hB : L.B ≤ n) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {rowIn : Fin n → List (ℕ × ℕ)} {S0 LG SD : ℕ} {m₀ : Mem (wordWidth 96 n)}
    (st₀ : Ss31Stat L leg m₀) (c71 : Holds m₀ 71 (S0 + (L.piece p).card + 1))
    (list : RowList74 m₀ S0 (L.pieceRows74 p rowIn))
    (hLG : regionBase n .bfsWork ≤ LG) (hSD : regionBase n .bfsWork ≤ SD)
    (fitLG : LG + n < 2 ^ wordWidth 96 n) (fitSD : SD + 2 * n + 2 < 2 ^ wordWidth 96 n)
    (hS0 : 74 ≤ S0) (fitS0 : S0 + (L.piece p).card + 1 < 2 ^ wordWidth 96 n) (hLS : LG + n ≤ SD)
    (offS0 : ∀ i, i ≤ (L.piece p).card → ¬ ss31SelW n LG SD (S0 + i))
    (c48 : Holds m₀ 48 (L.piece p).card) (c49 : Holds m₀ 49 (L.pieceStart p))
    (c67 : Holds m₀ 67 S0) (c65 : Holds m₀ 65 LG) (c73 : Holds m₀ 73 SD) :
    MemSpec (whileCell 48 ss31SelBody) m₀ fun k m' ↦
      (∀ t (ht : t < (c31Cs L leg p).length),
        Holds m' (LG + t) ((c31Cs L leg p)[t] : ℕ) ∧
        Holds m' (SD + 2 * t) (ss31Ptr L p rowIn S0 (c31Cs L leg p)[t]) ∧
        Holds m' (SD + 2 * t + 1) (rowIn (c31Cs L leg p)[t]).length) ∧
      FrameOn (ss31SelW n LG SD) m₀ m' ∧ k ≤ 204 * n + 3 := by
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have z := (ss31Cnt_block L hv leg p).1
  refine MemSpec.mono (MemSpec.countdown_const (c := 200) (Ss31SelInv L leg p rowIn S0 LG SD m₀)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun i m' h ↦ ss31SelBody_spec hv hB st₀ c71 list hLG hSD fitLG fitSD hS0 fitS0 hLS offS0 h)
    (N := (L.piece p).card) ?_) ?_
  · refine ⟨le_rfl, c48, ?_, ?_, ?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · rw [Nat.sub_self, Nat.add_zero]; exact c49
    · rw [Nat.sub_self, Nat.add_zero]; exact c67
    · rw [Nat.sub_self, Nat.add_zero, z, Nat.add_zero]; exact c65
    · rw [Nat.sub_self, Nat.add_zero, z, Nat.mul_zero, Nat.add_zero]; exact c73
    · intro t ht hlt
      rw [Nat.sub_self, Nat.add_zero, z] at hlt
      omega
  · rintro k m' ⟨⟨-, -, -, -, -, -, ent, F⟩, hk⟩
    refine ⟨fun t ht ↦ ent t ht ?_, F, ?_⟩
    · rw [Nat.sub_zero, (ss31Cnt_block L hv leg p).2, ← ss31_length]; exact ht
    · have : (L.piece p).card ≤ n := by omega
      nlinarith

public theorem ss31_src_row {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {σ : ℕ} {leg : RoundLeg σ} {p : Fin L.count}
    {rowIn : Fin n → List (ℕ × ℕ)} {S0 : ℕ} {w : ℕ} {m : Mem w}
    (list : RowList74 m S0 (L.pieceRows74 p rowIn)) {t : ℕ} (ht : t < (c31Cs L leg p).length) :
    RunPairWords m (ss31Ptr L p rowIn S0 (c31Cs L leg p)[t]) (rowIn (c31Cs L leg p)[t]) ∧
    ss31Ptr L p rowIn S0 (c31Cs L leg p)[t] + 3 * (rowIn (c31Cs L leg p)[t]).length ≤
      S0 + rowListCells (L.pieceRows74 p rowIn) := by
  set v := (c31Cs L leg p)[t] with hvdef
  have hS : v ∈ legCenters31 L leg p := (mem_c31Cs L leg p v).mp (List.getElem_mem ht)
  have hP : v ∈ L.piece p := by
    unfold legCenters31 at hS
    cases h : legClass31 leg <;> rw [h] at hS <;>
      simp only [CenterClass.select, Finset.mem_sdiff, Finset.mem_inter] at hS <;>
      first | exact hS | exact hS.1
  have hb := (ss31_block L hv p (L.member.symm v)).mp (by simpa [StaticData74.piece] using hP)
  have hlen := L.pieceRows74_length p rowIn
  set k := (L.member.symm v : ℕ) - L.pieceStart p with hkdef
  have hk : k < (L.pieceRows74 p rowIn).length := by rw [hlen]; omega
  have er : (L.pieceRows74 p rowIn)[k] = rowIn v := by
    rw [StaticData74.pieceRows74_getElem]
    congr 1
    rw [← Equiv.apply_symm_apply L.member v]
    congr 1
    exact Fin.ext (by simp only; omega)
  have r := list.2.2.2 k hk
  rw [er, hlen] at r
  have erb := runsBefore_succ hk
  rw [er] at erb
  have mono := runsBefore_mono (rows := L.pieceRows74 p rowIn) (show k + 1 ≤ (L.pieceRows74 p rowIn).length by omega)
  refine ⟨r, ?_⟩
  unfold ss31Ptr rowListCells
  rw [← hkdef]
  rw [hlen] at mono ⊢
  omega

@[expose] public def c31Sel : Stmt :=
  .seq ss31SelSetup (.seq ss31Count (.seq ss31SelAddr (whileCell 48 ss31SelBody)))

public theorem c31Sel_spec' : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (leg : RoundLeg ctx.σ) (p : Fin L.count) (src : Region74) (Ssrc : ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → leg.source ctx ≠ none → p ∈ largePieces74 ctx L → Static74 m ctx L → Dir31Extra m n →
    RepReady31 ctx raw j m → regionBase n .views + seg n ≤ regionBase n src →
    regionBase n src + seg n ≤ segBase n 27 →
    (regionBase n src + seg n ≤ regionBase n .leg ∨ regionBase n .leg + seg n ≤ regionBase n src) →
    regionBase n src ≤ Ssrc →
    Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n →
    RowList74 m Ssrc (L.pieceRows74 p rowIn) →
    Holds m ctl74Piece p → Holds m ctl31ConvSrcRow Ssrc →
    Holds m ctl31ConvFamily (famIdx31 ctx.σ leg.family) →
    Holds m ctl31ConvCenter (classCode74 (legClass31 leg)) →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec c31Sel m fun k m' ↦ ∃ ptr : ℕ → ℕ,
      Holds m' 31 (regionBase n .leg) ∧
      (∀ t (ht : t < (c31Cs L leg p).length),
        Holds m' (regionBase n .leg + t) ((c31Cs L leg p)[t] : ℕ)) ∧
      (∀ t (ht : t < (c31Cs L leg p).length),
        Holds m' (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length + 2 * t) (ptr t) ∧
        Holds m' (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length + 2 * t + 1)
          (rowIn (c31Cs L leg p)[t]).length ∧
        RunPairWords m' (ptr t) (rowIn (c31Cs L leg p)[t]) ∧ 256 + 213 ≤ ptr t ∧
        ptr t + 3 * (rowIn (c31Cs L leg p)[t]).length ≤ cwTb n) ∧
      Holds m' 256 (c31Cs L leg p).length ∧
      Holds m' (256 + 8) (pieceGround74 ctx L p).card ∧
      Holds m' (256 + 9) (regionBase n .piece + 3 * n + 1) ∧
      Holds m' (256 + 14) (pieceGround74 ctx L p).card ∧
      Holds m' (256 + 15) (regionBase n .piece + 2 * n) ∧
      Holds m' (256 + 20) (repQ31 ctx raw j leg.family) ∧
      FrameOn (c31SelW n) m m' ∧ k ≤ 450 * (n + 1) := by
  intro n ctx L raw j leg p src Ssrc rowIn m hn hsrc hp st dir rep hsv srcTop srcLeg srcLo srcHi
    list c178 c187 c189 c190 c175
  have hv := st.valid
  have hB := st.sizes.2.1
  have σ36 := st.sigma_eq
  have hf : famIdx31 ctx.σ leg.family < 73 := by have := famIdx31_lt leg; omega
  have rw := rep leg hsrc
  have hq : repQ31 ctx raw j leg.family ≤ n := by
    unfold repQ31; simpa using Finset.card_le_univ (univ.image (rep31 ctx raw j leg.family))
  have hM : (c31Cs L leg p).length ≤ n := by
    simpa using (c31Cs_nodup L leg p).length_le_card
  have hqM : repQ31 ctx raw j leg.family * (c31Cs L leg p).length ≤ n * n := Nat.mul_le_mul hq hM
  obtain ⟨lP, lL, -, -, -, lR, lTb, -, l32, -, l27, lV, lB, -, big, room⟩ := c31_lay n 0
  have hb := word_big n
  have hK := L.pieceStart_add_card_le p
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have hlen := L.pieceRows74_length p rowIn
  have hcells : (L.piece p).card + 1 ≤ rowListCells (L.pieceRows74 p rowIn) := by
    unfold rowListCells; rw [hlen]; omega
  have eSD : cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length =
      cwTb n + repQ31 ctx raw j leg.family * (c31Cs L leg p).length := rfl
  have hfb : famIdx31 ctx.σ leg.family * (2 * n + 1) ≤ 72 * (2 * n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have cqfit : repIdBase31 n (famIdx31 ctx.σ leg.family) + 2 * n < 2 ^ wordWidth 96 n := by
    unfold repIdBase31 lay31RepIdArr lay31RepId segBase; omega
  obtain ⟨dN0, -, dS0, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 195 (seg n) := dS0
  have dP : Holds m 235 (regionBase n .piece) := dB .piece
  have dL : Holds m 236 (regionBase n .leg) := dB .leg
  have d214 : Holds m 214 (lay31RepTab n) := dir.2.2.2.1
  have cq := rw.2.2.1
  obtain ⟨sd1, sd2, sd3⟩ := ss31_sd_facts n
  have sdv : regionBase n .staticData = 3 * seg n := by simp [regionBase, segBase, Region74.index]

  unfold c31Sel
  refine MemSpec.bind (ss31SelSetup_spec st c178) ?_
  rintro k₁ m₁ ⟨c40, c41, c42, c43, c44, c45, F₁, hk₁⟩
  have stat₁ : Ss31Stat L leg m₁ := by
    refine ⟨c40, c41, c42, c43, holds_frame F₁ c190 (by omega) (by omega), fun j ↦ ?_,
      fun v ↦ ?_⟩
    · have := j.isLt
      exact holds_frame F₁ (st.member j) (by unfold stVec at sd2 ⊢; omega)
        (by unfold stVec; omega)
    · have := v.isLt
      exact holds_frame F₁ (st.bdIdx v) (by unfold stVec at sd2 ⊢; omega)
        (by unfold stVec; omega)

  refine MemSpec.bind (ss31Count_spec hv hB stat₁ c44 c45) ?_
  rintro k₂ m₂ ⟨c47, F₂, hk₂⟩
  have t12 : ∀ {a v : ℕ}, Holds m a v → ¬ (40 ≤ a ∧ a < 60) → a < 2 ^ wordWidth 96 n →
      Holds m₂ a v := fun h wa fa ↦
    holds_frame F₂ (holds_frame F₁ h fa wa) fa (by omega)

  refine MemSpec.bind (ss31SelAddr_spec hf hq hM c47 (holds_frame F₂ c44 (by omega) (by omega))
    (holds_frame F₂ c45 (by omega) (by omega)) (t12 c175 (by decide) (by omega))
    (t12 c187 (by decide) (by omega)) (t12 c189 (by decide) (by omega))
    (t12 dN (by decide) (by omega)) (t12 dS (by decide) (by omega))
    (t12 d214 (by decide) (by omega)) (t12 dP (by decide) (by omega))
    (t12 dL (by decide) (by omega)) (t12 cq (by unfold repIdBase31 lay31RepIdArr lay31RepId segBase; omega) cqfit)) ?_
  rintro k₃ m₃ ⟨c31, p256, p264, p265, p270, p271, p276, c48, c49, c67, c65, c73, c71, F₃, hk₃⟩
  have st₃ : Ss31Stat L leg m₃ :=
    (stat₁.frame F₂ fun a h ↦ by omega).frame F₃ fun a h ↦ by omega
  have offSrc : ∀ i, regionBase n src ≤ i → i < regionBase n src + seg n →
      ¬ (40 ≤ i ∧ i < 60) ∧ ¬ (47 ≤ i ∧ i < 58) ∧
      ¬ (i = 31 ∨ (48 ≤ i ∧ i < 90) ∨ (256 ≤ i ∧ i < 277)) ∧
      ¬ ss31SelW n (regionBase n .leg)
        (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length) i := by
    intro i h1 h2
    refine ⟨by omega, by omega, by omega, ?_⟩
    unfold ss31SelW
    rw [eSD, lTb]
    rcases srcLeg with h | h <;> omega
  have list₃ : RowList74 m₃ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame F₃ (rowList_frame F₂ (rowList_frame F₁ list fun i a b ↦ (offSrc i (by omega)
      (by omega)).1) fun i a b ↦ (offSrc i (by omega) (by omega)).2.1)
      fun i a b ↦ (offSrc i (by omega) (by omega)).2.2.1

  refine MemSpec.mono (ss31SelScan_spec (LG := regionBase n .leg)
    (SD := cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length) hv hB st₃ c71 list₃
    (by omega) (by rw [eSD, lTb]; omega) (by omega) (by rw [eSD, lTb]; omega) (by omega)
    (by omega) (by rw [eSD, lTb]; omega)
    (fun i hi ↦ (offSrc (Ssrc + i) (by omega) (by omega)).2.2.2) c48 c49 c67 c65 c73) ?_
  rintro k₄ m₄ ⟨ent, F₄, hk₄⟩
  have Fall : FrameOn (fun a ↦ (40 ≤ a ∧ a < 60) ∨ (47 ≤ a ∧ a < 58) ∨
      (a = 31 ∨ (48 ≤ a ∧ a < 90) ∨ (256 ≤ a ∧ a < 277)) ∨
      ss31SelW n (regionBase n .leg) (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length) a)
      m m₄ :=
    (((F₁.mono fun i h ↦ Or.inl h).trans (F₂.mono fun i h ↦ Or.inr (Or.inl h))).trans
      (F₃.mono fun i h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      (F₄.mono fun i h ↦ Or.inr (Or.inr (Or.inr h)))
  have t4 : ∀ {a v : ℕ}, Holds m₃ a v → ¬ ss31SelW n (regionBase n .leg)
      (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length) a →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h wa fa ↦ holds_frame F₄ h fa wa
  have sw : ∀ a, (a = 31 ∨ (256 ≤ a ∧ a < 277)) → ¬ ss31SelW n (regionBase n .leg)
      (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length) a := by
    intro a h; unfold ss31SelW; rw [eSD, lTb]; omega
  refine ⟨fun t ↦ if h : t < (c31Cs L leg p).length then
      ss31Ptr L p rowIn Ssrc (c31Cs L leg p)[t] else 0,
    t4 c31 (sw _ (by omega)) (by omega), fun t ht ↦ (ent t ht).1, fun t ht ↦ ?_,
    t4 p256 (sw _ (by omega)) (by omega), t4 p264 (sw _ (by omega)) (by omega),
    t4 p265 (sw _ (by omega)) (by omega), t4 p270 (sw _ (by omega)) (by omega),
    t4 p271 (sw _ (by omega)) (by omega), t4 p276 (sw _ (by omega)) (by omega), ?_, by omega⟩
  · obtain ⟨-, e2, e3⟩ := ent t ht
    obtain ⟨rp, rb⟩ := ss31_src_row hv list ht
    simp only [ht, ↓reduceDIte]
    have plo : Ssrc ≤ ss31Ptr L p rowIn Ssrc (c31Cs L leg p)[t] := by unfold ss31Ptr; omega
    refine ⟨e2, e3, cw_rpw_frame Fall rp (fun i a b ↦ by
        obtain ⟨n1, n2, n3, n4⟩ := offSrc i (by omega) (by omega)
        rintro (h | h | h | h)
        exacts [n1 h, n2 h, n3 h, n4 h]) (by omega), by omega, by omega⟩
  · refine Fall.mono fun i h ↦ ?_
    unfold c31SelW
    unfold ss31SelW at h
    rw [eSD, lTb] at h
    rw [lR]
    unfold cstackBase segBase
    omega

public theorem c31Sel_spec : C31SelSpec c31Sel 450 := fun {n} ↦ @c31Sel_spec' n

public theorem conv31_spec : Conv31Spec (conv31Full c31Sel c31Sc) (c31Const 450 300) :=
  conv31_spec_of c31Sel_spec c31Sc_spec

end Sel

#print axioms ss31UpBody_spec
#print axioms ss31MoveUp_spec
#print axioms ss31_downset
#print axioms ss31_card_member
#print axioms ss31_block
#print axioms ss31_idxOf_sorted
#print axioms ss31_cs_sorted
#print axioms ss31_idxOf
#print axioms ss31_length
#print axioms ss31Cnt_succ
#print axioms ss31Cnt_block
#print axioms ss31_bitWord
#print axioms ss31_bdIndexSucc_eq_zero
#print axioms ss31_bit_eq
#print axioms ss31Bit_spec
#print axioms ss31_runsBefore_gl
#print axioms ss31_decomp
#print axioms ss31Flat_length
#print axioms ss31Flat_get
#print axioms ss31_pos_lt
#print axioms ss31_newRow
#print axioms ss31_newRunsBefore
#print axioms ss31Cnt_le
#print axioms ss31_sd_facts
#print axioms ss31ScSetup_spec
#print axioms Ss31Stat.frame
#print axioms ss31Bit_stat
#print axioms ss31CountBody_spec
#print axioms ss31Count_spec
#print axioms ss31ScMove_spec
#print axioms ss31HdrBody_spec
#print axioms ss31Hdr_spec
#print axioms ss31_oldWords
#print axioms c31Sc_spec
#print axioms ss31SelSetup_spec
#print axioms ss31SelAddr_spec
#print axioms ss31_cs_at
#print axioms ss31SelBody_spec

#print axioms ss31SelScan_spec
#print axioms ss31_src_row
#print axioms c31Sel_spec'
#print axioms c31Sel_spec
#print axioms conv31_spec
end ImproveAudit
