module

public import BeyondImp033SpecAudit
public import Imp13TypeAudit

namespace BeyondImp033Call

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sc BeyondImp033Sel BeyondImp033Classify BeyondImp033Route BeyondImp033Q5
  BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev BeyondImp033Expect

section Set

variable {n : ℕ}

@[expose] public def cv33Base (bM : ℕ) : Stmt :=
  .seq (bumpCell 191 212 193 bM) (addConstCell 191 191 64)

@[expose] public def cv33Wrap37 : Stmt :=
  .seq (storeConstCell 36 150) (.seq (wordOpCells .eq 151 182 150)
  (.seq (storeConstCell 0 150) (.seq (bumpCell 150 150 151 36) (subCells 189 189 150))))

@[expose] public def cv33Core (sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell : ℕ) : Stmt :=
  .seq (cv33Base bM) (.seq (storeConstCell 0 150)
  (.seq (bumpCell 185 150 182 sM) (.seq (addConstCell 185 185 s0)
  (.seq (bumpCell 186 150 182 dM) (.seq (addConstCell 186 186 d0)
  (.seq (copyWordCell srcCell 187) (.seq (copyWordCell dstCell 188)
  (.seq (bumpCell 189 150 182 fM) (.seq (addConstCell 189 189 f0)
  (.seq (bumpCell 190 150 182 cM) (addConstCell 190 190 c0)))))))))))

@[expose] public def cv33Set (sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell : ℕ) (wrap : Bool) :
    Stmt :=
  if wrap then .seq (cv33Core sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell) cv33Wrap37
  else cv33Core sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell

@[expose] public def cv33FamVal (fM f0 : ℕ) (wrap : Bool) (τ : ℕ) : ℕ :=
  if wrap = true ∧ τ = 36 then fM * τ + f0 - 36 else fM * τ + f0

@[expose] public def cv33BaseVal (n bM : ℕ) : ℕ := lay31OrdRec n + bM * n + 64

@[expose] public def cv33SetCost : ℕ := 200

@[expose] public def cv33SetW (a : ℕ) : Prop := a = 150 ∨ a = 151 ∨ (185 ≤ a ∧ a ≤ 191)

private theorem cv33_eval_eq {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a = b then 1 else 0))) := by
  rw [evalWordBinary_eq_ofNat ha hb, ss31_bitWord]
  simp

public theorem cv33Base_spec {bM : ℕ} {m : Mem (wordWidth 96 n)} (hb : bM ≤ 5)
    (dx : Dir31Extra m n) (c193 : Holds m 193 n) :
    MemSpec (cv33Base bM) m fun k m' ↦
      Holds m' 191 (cv33BaseVal n bM) ∧ FrameOn (fun a ↦ a = 191) m m' ∧ k ≤ 20 := by
  have hbig := word_big n
  obtain ⟨-, d212, -⟩ := dx
  have F := lay33_facts n
  unfold dir31OrdRec at d212
  unfold Holds at c193
  unfold cv33Base
  mstep bumpCell_spec (dst := 191) (mult := bM) d212 c193
  mlast addConstCell_spec (dst := 191) (k := 64) (by cell_read)
  refine ⟨?_, by vr_frame, by omega⟩
  unfold cv33BaseVal
  simp only [Holds, cellUpdate_same]

local macro "cv_val" : tactic => `(tactic| ((simp (disch := omega) only [Holds, cellUpdate_other,
    cellUpdate_same, Nat.add_zero]) <;> exact holds_word_congr (by ring)))

public theorem cv33Core_spec {m : Mem (wordWidth 96 n)}
    {sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell τ S D : ℕ}
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (dx : Dir31Extra m n) (c193 : Holds m 193 n) (c182 : Holds m 182 τ)
    (cS : Holds m srcCell S) (cD : Holds m dstCell D)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ cM ≤ 1 ∧ bM ≤ 5 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      c0 < 256) :
    MemSpec (cv33Core sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell) m fun k m' ↦
      Holds m' 185 (sM * τ + s0) ∧ Holds m' 186 (dM * τ + d0) ∧ Holds m' 187 S ∧
      Holds m' 188 D ∧ Holds m' 189 (fM * τ + f0) ∧ Holds m' 190 (cM * τ + c0) ∧
      Holds m' 191 (cv33BaseVal n bM) ∧ Holds m' 182 τ ∧
      FrameOn (fun a ↦ a = 150 ∨ (185 ≤ a ∧ a ≤ 191)) m m' ∧ k ≤ 120 := by
  have hbig := word_big n
  obtain ⟨sc1, sc2, sc3⟩ := hsc
  obtain ⟨dc1, dc2, dc3⟩ := hdc
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := small
  unfold cv33Core
  refine MemSpec.bind (cv33Base_spec k5 dx c193) ?_
  rintro k₀ m₀ ⟨h191, f₀, hk₀⟩
  have rd0 : ∀ a v, a ≠ 191 → a < 2 ^ wordWidth 96 n → Holds m a v → Holds m₀ a v :=
    fun a v ne fa h ↦ holds_frame f₀ h fa ne
  have c182' := rd0 _ _ (by omega) (by omega) c182
  have cS' := rd0 _ _ (by omega) (by omega) cS
  have cD' := rd0 _ _ (by omega) (by omega) cD
  unfold Holds at c182' cS' cD' h191
  mstep storeConstCell_spec (k := 0) (dst := 150)
  mstep bumpCell_spec (dst := 185) (aSlot := 150) (bSlot := 182) (mult := sM) (a := 0) (b := τ)
    (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 185) (aSlot := 185) (k := s0) (by cell_read)
  mstep bumpCell_spec (dst := 186) (aSlot := 150) (bSlot := 182) (mult := dM) (a := 0) (b := τ)
    (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 186) (aSlot := 186) (k := d0) (by cell_read)
  mstep copyWordCell_spec (src := srcCell) (dst := 187) (by cell_read)
  mstep copyWordCell_spec (src := dstCell) (dst := 188) (by cell_read)
  mstep bumpCell_spec (dst := 189) (aSlot := 150) (bSlot := 182) (mult := fM) (a := 0) (b := τ)
    (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 189) (aSlot := 189) (k := f0) (by cell_read)
  mstep bumpCell_spec (dst := 190) (aSlot := 150) (bSlot := 182) (mult := cM) (a := 0) (b := τ)
    (by cell_read) (by cell_read)
  mlast addConstCell_spec (dst := 190) (aSlot := 190) (k := c0) (by cell_read)
  refine ⟨by cv_val, by cv_val, by cell_read [Holds], by cell_read [Holds], by cv_val, by cv_val,
    by cell_read [Holds], by cell_read [Holds], ?_, by omega⟩
  refine FrameOn.trans (f₀.mono fun a h ↦ Or.inr ⟨by omega, by omega⟩) ?_
  vr_frame

public theorem cv33Wrap37_spec {m : Mem (wordWidth 96 n)} {τ v : ℕ} (c182 : Holds m 182 τ)
    (c189 : Holds m 189 v) (hτ : τ ≤ 36) (hv : τ = 36 → 36 ≤ v) :
    MemSpec cv33Wrap37 m fun k m' ↦
      Holds m' 189 (if τ = 36 then v - 36 else v) ∧ Holds m' 182 τ ∧
      FrameOn (fun a ↦ a = 150 ∨ a = 151 ∨ a = 189) m m' ∧ k ≤ 70 := by
  have hbig := word_big n
  unfold Holds at c182 c189
  unfold cv33Wrap37
  mstep storeConstCell_spec (k := 36) (dst := 150)
  mstep wordOpCells_spec (dst := 151) (aSlot := 182) (bSlot := 150) (by cell_read) (by cell_read)
    (cv33_eval_eq (show τ < 2 ^ wordWidth 96 n by omega) (show 36 < 2 ^ wordWidth 96 n by omega))
  mstep storeConstCell_spec (k := 0) (dst := 150)
  mstep bumpCell_spec (dst := 150) (aSlot := 150) (bSlot := 151) (mult := 36) (a := 0)
    (b := if τ = 36 then 1 else 0) (by cell_read) (by cell_read)
  have hle : 0 + 36 * (if τ = 36 then 1 else 0) ≤ v := by
    by_cases h : τ = 36
    · simp only [h, ↓reduceIte]; have := hv h; omega
    · simp only [h, ↓reduceIte]; omega
  have hlt : 0 + 36 * (if τ = 36 then 1 else 0) < 2 ^ wordWidth 96 n := by
    split_ifs <;> omega
  mlast subCells_spec (dst := 189) (aSlot := 189) (bSlot := 150) (a := v)
    (b := 0 + 36 * if τ = 36 then 1 else 0) (by cell_read) (by cell_read) (bLt := hlt) (le := hle)
  refine ⟨?_, by cell_read [Holds], by vr_frame, by omega⟩
  simp only [Holds, cellUpdate_same]
  split_ifs <;> rfl

public theorem cv33Set_spec {m : Mem (wordWidth 96 n)}
    {sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell τ S D : ℕ} {wrap : Bool}
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (dx : Dir31Extra m n) (c193 : Holds m 193 n) (c182 : Holds m 182 τ)
    (hτ : wrap = true → τ ≤ 36) (cS : Holds m srcCell S) (cD : Holds m dstCell D)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ cM ≤ 1 ∧ bM ≤ 5 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      c0 < 256)
    (hwrap : wrap = true → τ = 36 → 36 ≤ fM * τ + f0) :
    MemSpec (cv33Set sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell wrap) m fun k m' ↦
      Holds m' 185 (sM * τ + s0) ∧ Holds m' 186 (dM * τ + d0) ∧ Holds m' 187 S ∧
      Holds m' 188 D ∧ Holds m' 189 (cv33FamVal fM f0 wrap τ) ∧ Holds m' 190 (cM * τ + c0) ∧
      Holds m' 191 (cv33BaseVal n bM) ∧ Holds m' 182 τ ∧ FrameOn cv33SetW m m' ∧
      k ≤ cv33SetCost := by
  have hbig := word_big n
  have core := cv33Core_spec (sM := sM) (s0 := s0) (dM := dM) (d0 := d0) (fM := fM) (f0 := f0)
    (cM := cM) (c0 := c0) (bM := bM) hsc hdc dx c193 c182 cS cD small
  cases wrap with
  | false =>
    simp only [cv33Set, Bool.false_eq_true, ↓reduceIte]
    refine MemSpec.mono core ?_
    rintro k m' ⟨h1, h2, h3, h4, h5, h6, h7, h8, f, hk⟩
    refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8, f.mono fun a h ↦ ?_, by unfold cv33SetCost; omega⟩
    · simpa [cv33FamVal] using h5
    · unfold cv33SetW; omega
  | true =>
    simp only [cv33Set, ↓reduceIte]
    refine MemSpec.bind core ?_
    rintro k₁ m₁ ⟨h1, h2, h3, h4, h5, h6, h7, h8, f₁, hk₁⟩
    refine MemSpec.mono (cv33Wrap37_spec h8 h5 (hτ rfl) (hwrap rfl)) ?_
    rintro k₂ m₂ ⟨h189, h182, f₂, hk₂⟩
    have rd : ∀ a v, a ≠ 150 → a ≠ 151 → a ≠ 189 → a < 2 ^ wordWidth 96 n → Holds m₁ a v →
        Holds m₂ a v := fun a v n1 n2 n3 fa h ↦ holds_frame f₂ h fa (by omega)
    refine ⟨rd _ _ (by omega) (by omega) (by omega) (by omega) h1,
      rd _ _ (by omega) (by omega) (by omega) (by omega) h2,
      rd _ _ (by omega) (by omega) (by omega) (by omega) h3,
      rd _ _ (by omega) (by omega) (by omega) (by omega) h4, ?_,
      rd _ _ (by omega) (by omega) (by omega) (by omega) h6,
      rd _ _ (by omega) (by omega) (by omega) (by omega) h7, h182,
      (f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_), by unfold cv33SetCost; omega⟩
    · unfold cv33FamVal
      by_cases h : τ = 36 <;> simp only [h, ↓reduceIte, true_and] at h189 ⊢ <;> exact h189
    · unfold cv33SetW; omega
    · unfold cv33SetW; omega

end Set

section Stage

variable {n : ℕ}

@[expose] public def SlotWords33 (m : Mem (wordWidth 96 n)) (k : ℕ) (ord : Fin n ≃ Fin n) :
    Prop :=
  ∀ r : Fin n, Holds m (lay31OrdSlot n k + r) (ord.symm r)

public theorem SlotWords33.frame {m m' : Mem (wordWidth 96 n)} {k : ℕ} {ord : Fin n ≃ Fin n}
    {W : ℕ → Prop} (h : SlotWords33 m k ord) (hk : k ≤ 180) (f : FrameOn W m m')
    (off : ∀ a, lay31OrdSlot n k ≤ a → a < lay31OrdSlot n k + n → ¬ W a) :
    SlotWords33 m' k ord := fun r ↦ by
  obtain ⟨e, b⟩ := slot33_bounds n hk
  have F := lay33_facts n
  have := r.isLt
  exact holds_frame f (h r) (by omega) (off _ (by omega) (by omega))

@[expose] public def stage33Copy (k0 d : ℕ) : Stmt :=
  .seq (addConstCell 150 182 k0) (.seq (mulCells 150 150 193) (.seq (bumpCell 141 215 150 2)
  (.seq (bumpCell 142 215 193 (2 * d)) (.seq (copyWordCell 193 140) (moveWordsDown 140)))))

@[expose] public def stage33 : Stmt :=
  .seq (stage33Copy 108 slot33StageDst)
    (.seq (subConstCell 151 182 1)
      (iteCell 151 (storeConstCell 0 150) (stage33Copy 144 slot33StageSrc)))

@[expose] public def stage33Cost (n : ℕ) : ℕ := 72 * n + 200

public theorem stage33Copy_spec {k0 d τ : ℕ} {ord : Fin n ≃ Fin n} {m : Mem (wordWidth 96 n)}
    (hk : k0 + τ ≤ 180) (hd : 1 ≤ d ∧ d ≤ 2) (hdk : d ≤ k0) (dx : Dir31Extra m n) (c193 : Holds m 193 n)
    (c182 : Holds m 182 τ) (words : SlotWords33 m (k0 + τ) ord) :
    MemSpec (stage33Copy k0 d) m fun k m' ↦
      SlotWords33 m' d ord ∧
      FrameOn (fun a ↦ (140 ≤ a ∧ a < 151) ∨ (lay31OrdSlot n d ≤ a ∧ a < lay31OrdSlot n d + n))
        m m' ∧ k ≤ 36 * n + 60 := by
  have F := lay33_facts n
  have hbig := word_big n
  obtain ⟨-, -, -, -, d215, -⟩ := dx
  unfold dir31Ord at d215
  obtain ⟨eS, bS⟩ := slot33_bounds n hk
  obtain ⟨eD, bD⟩ := slot33_bounds n (show d ≤ 180 by omega)
  have q := quadratic_le_seg n
  have sl : lay31OrdSlot n d ≤ lay31OrdSlot n (k0 + τ) := by
    unfold lay31OrdSlot; gcongr; omega
  have fitS : lay31OrdSlot n (k0 + τ) + n < 2 ^ wordWidth 96 n := by omega
  have lowD : 144 ≤ lay31OrdSlot n d := by omega
  unfold SlotWords33 at words
  unfold Holds at c193 c182 words
  unfold stage33Copy
  mstep addConstCell_spec (dst := 150) (k := k0) c182
  mstep mulCells_spec (dst := 150) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 141) (mult := 2) (a := lay31Ord n) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 142) (mult := 2 * d) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 140) (by cell_read)
  have e141 : lay31Ord n + 2 * ((τ + k0) * n) = lay31OrdSlot n (k0 + τ) := by
    unfold lay31OrdSlot; ring
  have e142 : lay31Ord n + 2 * d * n = lay31OrdSlot n d := by unfold lay31OrdSlot; ring
  refine MemSpec.mono (moveWordsDown_spec (C := 140) (src := lay31OrdSlot n (k0 + τ))
    (dst := lay31OrdSlot n d) (len := n)
    (v := fun j ↦ BitVec.ofNat _ (if h : j < n then (ord.symm ⟨j, h⟩ : ℕ) else 0))
    (by omega) sl fitS (by cell_read) (by rw [← e141]; cell_read) (by rw [← e142]; cell_read) ?_) ?_
  · intro j hj
    have := words ⟨j, hj⟩
    simp only [hj, ↓reduceDIte]
    cell_read
  · rintro c m' ⟨out, keeps, same, hc⟩
    refine ⟨fun r ↦ ?_, ?_, by omega⟩
    · have := out r r.isLt
      simpa using this
    · intro i hi hW
      have hi' : i < 140 ∨ (151 ≤ i ∧ (i < lay31OrdSlot n d ∨ lay31OrdSlot n d + n ≤ i)) := by
        omega
      rcases hi' with h | ⟨h1, h2⟩
      · rw [same i hi (Nat.zero_le _) h]
        simp (disch := omega) only [cellUpdate_other]
      · rw [keeps i hi (by omega) h2]
        simp (disch := omega) only [cellUpdate_other]

public theorem stage33_spec {τ : ℕ} {S H : Fin n ≃ Fin n} {m : Mem (wordWidth 96 n)}
    (h1 : 1 ≤ τ) (h36 : τ ≤ 36) (dx : Dir31Extra m n) (c193 : Holds m 193 n)
    (c182 : Holds m 182 τ) (wS : SlotWords33 m (108 + τ) S)
    (wH : 2 ≤ τ → SlotWords33 m (144 + τ) H) :
    MemSpec stage33 m fun k m' ↦
      SlotWords33 m' slot33StageDst S ∧ (2 ≤ τ → SlotWords33 m' slot33StageSrc H) ∧
      Holds m' 182 τ ∧ FrameOn (stage33Writes n) m m' ∧ k ≤ stage33Cost n := by
  have F := lay33_facts n
  have hbig := word_big n
  obtain ⟨e1, b1⟩ := slot33_bounds n (show 1 ≤ 180 by omega)
  obtain ⟨e2, b2⟩ := slot33_bounds n (show 2 ≤ 180 by omega)
  have dsrc : slot33StageSrc = 1 := rfl
  have ddst : slot33StageDst = 2 := rfl
  unfold stage33
  refine MemSpec.bind (stage33Copy_spec (by omega) (by rw [ddst]; omega) (by rw [ddst]; omega)
    dx c193 c182 wS) ?_
  rintro k₁ m₁ ⟨sS, f₁, hk₁⟩
  have rd1 : ∀ a v, a < 140 ∨ (151 ≤ a ∧ a < 256) → Holds m a v → Holds m₁ a v :=
    fun a v ha h ↦ holds_frame f₁ h (by omega) (by rw [ddst]; omega)
  have dx₁ : Dir31Extra m₁ n :=
    dx.of_same (f₁.same fun i l u ↦ by rw [ddst]; omega) le_rfl le_rfl (by omega)
  have c193₁ := rd1 _ _ (by omega) c193
  have c182₁ := rd1 _ _ (by omega) c182
  unfold Holds at c182₁
  mstep subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := τ) c182₁
  have stW : ∀ a, (140 ≤ a ∧ a < 151) ∨ a = 151 ∨ a = 150 ∨
      (lay31OrdSlot n 1 ≤ a ∧ a < lay31OrdSlot n 1 + n) ∨
      (lay31OrdSlot n 2 ≤ a ∧ a < lay31OrdSlot n 2 + n) → stage33Writes n a := by
    intro a h
    unfold stage33Writes
    rw [dsrc, ddst]
    omega
  by_cases hτ : τ = 1
  · subst hτ
    refine MemSpec.iteCell_zero (by cell_read) ?_
    mlast storeConstCell_spec (k := 0) (dst := 150)
    have f₂' : FrameOn (fun a ↦ a = 151 ∨ a = 150) m₁ (cellUpdate (cellUpdate m₁ 151
        (.word (BitVec.ofNat _ (1 - 1)))) 150 (.word (BitVec.ofNat _ 0))) := by vr_frame
    refine ⟨sS.frame (by rw [ddst]; omega) f₂' (fun a l u ↦ by rw [ddst] at l; omega),
      fun h ↦ absurd h (by omega), by cell_read [Holds],
      (f₁.mono fun a h ↦ stW a (by rw [ddst] at h; omega)).trans
        (f₂'.mono fun a h ↦ stW a (by omega)), by unfold stage33Cost; omega⟩
  · have hne : BitVec.ofNat (wordWidth 96 n) (τ - 1) ≠ 0 :=
      ofNat_word_ne_zero (by omega) (by omega)
    refine MemSpec.iteCell_nonzero (by cell_read) hne ?_
    have f₂ : FrameOn (fun a ↦ a = 151) m₁ (cellUpdate m₁ 151 (.word (BitVec.ofNat _ (τ - 1)))) :=
      by vr_frame
    have dx₂ : Dir31Extra (cellUpdate m₁ 151 (.word (BitVec.ofNat _ (τ - 1)))) n :=
      dx₁.of_same (f₂.same fun i l u ↦ by omega) le_rfl le_rfl (by omega)
    have wH₂ : SlotWords33 (cellUpdate m₁ 151 (.word (BitVec.ofNat _ (τ - 1)))) (144 + τ) H := by
      obtain ⟨e, b⟩ := slot33_bounds n (show 144 + τ ≤ 180 by omega)
      have : 146 * (2 * n) ≤ (144 + τ) * (2 * n) := Nat.mul_le_mul_right _ (by omega)
      refine ((wH (by omega)).frame (by omega) f₁ fun a l u ↦ ?_).frame (by omega) f₂
        fun a l u ↦ ?_
      · rw [ddst]; omega
      · omega
    refine MemSpec.mono (stage33Copy_spec (k0 := 144) (d := slot33StageSrc) (ord := H)
      (by omega) (by rw [dsrc]; omega) (by rw [dsrc]; omega) dx₂ (by cell_read [Holds])
      (by cell_read [Holds]) wH₂) ?_
    rintro k₃ m₃ ⟨sH, f₃, hk₃⟩
    have fall : FrameOn (stage33Writes n) m m₃ :=
      ((f₁.mono fun a h ↦ stW a (by rw [ddst] at h; omega)).trans
        (f₂.mono fun a h ↦ stW a (by omega))).trans (f₃.mono fun a h ↦ stW a (by rw [dsrc] at h; omega))
    refine ⟨(sS.frame (by rw [ddst]; omega) f₂ fun a l u ↦ by rw [ddst] at l u; omega).frame
        (by rw [ddst]; omega) f₃ (fun a l u h ↦ by simp only [ddst, dsrc] at l u h; omega),
      fun _ ↦ sH, holds_frame fall c182 (by omega)
        (by unfold stage33Writes ctl31ConvSrcOrd ctl31ConvDstOrd; rw [dsrc, ddst]; omega), fall,
      by unfold stage33Cost; omega⟩

end Stage

section Keep

variable {n : ℕ}

public theorem type33W_num (n a : ℕ) (h : type33Writes n a) :
    a < 176 ∨ (185 ≤ a ∧ a ≤ 191) ∨ (256 ≤ a ∧ a < seg n) ∨ (7 * seg n ≤ a ∧ a < 8 * seg n) ∨
      (11 * seg n ≤ a ∧ a < 27 * seg n) ∨ (lay33Route n ≤ a ∧ a < lay33Route n + n) ∨
      (29 * seg n ≤ a ∧ a < 29 * seg n + 6 * n) ∨
      (31 * seg n ≤ a ∧ repIdBase31 n 73 ≤ a ∧ a < 37 * seg n) := by
  have F := lay33_facts n
  obtain ⟨e1, b1⟩ := slot33_bounds n (show 1 ≤ 180 by omega)
  obtain ⟨e2, b2⟩ := slot33_bounds n (show 2 ≤ 180 by omega)
  rcases h with h | h | h
  · have := ty31W_num n a h; omega
  · unfold classify33Writes at h; omega
  · unfold stage33Writes slot33StageSrc slot33StageDst ctl31ConvSrcOrd ctl31ConvDstOrd at h
    omega

public theorem keep33_frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (K : Keep33 ctx L raw u j m)
    (F : FrameOn (type33Writes n) m m') (st' : Static74 m' ctx L)
    (cl' : CleanWords (lay31Pos n) n n m') : Keep33 ctx L raw u j m' := by
  have Fa := lay33_facts n
  have hbig := word_big n
  have σ36 := K.static.sigma_eq
  have top := repIdTop31 n
  have ow : ∀ {o : Ord33} {ord : Fin n ≃ Fin n}, o.Legal →
      OrderWords31 m (lay33Ord n o) ord → OrderWords31 m' (lay33Ord n o) ord := by
    intro o ord ho h
    have g := ord33Slot_global ho
    obtain ⟨h180, -⟩ := globalSlot33_facts g
    exact orderWords31_of_frame h180 h F fun a l u ↦ (orders33_keep n g l u).2.1
  obtain ⟨op, ot⟩ := K.orders
  refine ⟨st', K.dir.of_same (F.same fun i l u h ↦ ?_) le_rfl le_rfl (by omega),
    ⟨ow trivial op, fun t ↦ ?_⟩, ⟨RepReady31.of_frame σ36.le K.reps.1 F
      fun a l u ↦ (rep33_keep n a l u).2.1, repWords33_frame (by omega) K.reps.2 F
      fun a l u ↦ (rep33_keep n a l u).2.1⟩, cl', ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have := type33W_num n i h; omega
  · have ht := t.isLt
    obtain ⟨hS, hC, hH⟩ := ot t
    refine ⟨ow ⟨by omega, by omega⟩ hS, ow ⟨by omega, by omega⟩ hC,
      fun hp ↦ ow ⟨by omega, by omega⟩ (hH hp)⟩
  · have := i.isLt
    obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
    exact holds_frame F (K.sel.1 i) (by omega) fun h ↦ by have := type33W_num n _ h; omega
  · have := i.isLt
    obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
    exact holds_frame F (K.sel.2 i) (by omega) fun h ↦ by have := type33W_num n _ h; omega

public theorem clean_stage33 {m m' : Mem (wordWidth 96 n)} (h : CleanWords (lay31Pos n) n n m)
    (F : FrameOn (stage33Writes n) m m') : CleanWords (lay31Pos n) n n m' :=
  ty31_clean h (F.same fun i l u w ↦ by
    have Fa := lay33_facts n
    obtain ⟨e1, b1⟩ := slot33_bounds n (show 1 ≤ 180 by omega)
    obtain ⟨e2, b2⟩ := slot33_bounds n (show 2 ≤ 180 by omega)
    unfold stage33Writes slot33StageSrc slot33StageDst ctl31ConvSrcOrd ctl31ConvDstOrd at w
    have top := repIdTop31 n
    have e33 : segBase n 33 = 33 * seg n := rfl
    omega)

public theorem static_stage33 {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (F : FrameOn (stage33Writes n) m m') :
    Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have Fa := lay33_facts n
  have fit := static74_fits n
  refine h.of_frameOn (by omega) F (fun i l u _ w ↦ ?_) (fun i l u w ↦ ?_) (fun i l u w ↦ ?_)
  all_goals
    have := type33W_num n i (Or.inr (Or.inr w))
    unfold low74Dir cstackBase at *
    omega

public theorem stage33_keep33 {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec stage33 m fun k m' ↦
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧
      (0 < (t : ℕ) → SlotWords33 m' slot33StageSrc (ordH33 ctx u j t)) ∧
      Keep33 ctx L raw u j m' ∧ Holds m' ctl74Item ((t : ℕ) + 1) ∧
      FrameOn (stage33Writes n) m m' ∧ k ≤ stage33Cost n := by
  have σ36 := K.static.sigma_eq
  have ht := t.isLt
  obtain ⟨-, ot⟩ := K.orders
  obtain ⟨hS, -, hH⟩ := ot t
  have c193 : Holds m 193 n := K.static.dirs.dir.1
  have e1 : 108 + ((t : ℕ) + 1) = ord33Slot (.search ((t : ℕ) + 1)) := rfl
  have e2 : 144 + ((t : ℕ) + 1) = ord33Slot (.hub ((t : ℕ) + 1)) := rfl
  refine MemSpec.mono (stage33_spec (τ := (t : ℕ) + 1) (S := ordS33 ctx u j t)
    (H := ordH33 ctx u j t) (by omega) (by omega) K.dir c193 c182 (by rw [e1]; exact hS.1)
    (fun h2 ↦ by rw [e2]; exact (hH (by omega)).1)) ?_
  rintro k m' ⟨sS, sH, c182', F, hk⟩
  have st' := static_stage33 K.static F
  exact ⟨sS, fun h ↦ sH (by omega),
    keep33_frame K (F.mono fun a h ↦ Or.inr (Or.inr h)) st' (clean_stage33 K.posClean F),
    c182', F, hk⟩

public theorem slotWords33_staged_keep {m m' : Mem (wordWidth 96 n)} {k : ℕ}
    {ord : Fin n ≃ Fin n} (h : SlotWords33 m k ord) (hk : k = slot33StageSrc ∨ k = slot33StageDst)
    {W : ℕ → Prop} (F : FrameOn W m m')
    (hW : ∀ a, W a → type31Writes n a ∨ classify33Writes n (lay33Route n) a) :
    SlotWords33 m' k ord := by
  have hk' : k ≤ 180 := by rcases hk with rfl | rfl <;> decide
  refine h.frame hk' F fun a l u w ↦ ?_
  have K := stage33_keep n (a := a) (by rcases hk with rfl | rfl <;> simp_all)
  rcases hW a w with w | w
  · exact K.2.1 w
  · exact K.2.2.2 w

end Keep

section Call

variable {n : ℕ}

@[expose] public def Cv33Out (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (I : Finset (Fin n)) (p : Fin L.count) (ta : Fin n ≃ Fin n)
    (dst : Fin 10) (out : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) : Prop :=
  RowList74 m (slotBase74 n dst) (L.pieceRows74 p out) ∧
  (∀ v ∈ L.piece p, CanonicalRuns (out v) ∧ ∀ x ∈ out v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
  (∀ v ∈ I, LocalRuns ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (out v)) ∧
  (∀ v ∈ L.piece p, v ∉ I → out v = []) ∧
  PieceScratch74 ctx L p ta m ∧
  Holds m convRCell74 (pieceGround74 ctx L p).card ∧ Static74 m ctx L ∧
  CleanWords (lay31Pos n) n n m

public theorem Cv33Out.runsOk {ctx : Section74Context n} {L : StaticData74 n}
    {j : Fin ctx.rounds} {f : RoundRowFamily} {I : Finset (Fin n)} {p : Fin L.count}
    {ta : Fin n ≃ Fin n} {dst : Fin 10} {out : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (h : Cv33Out ctx L j f I p ta dst out m) (hIP : I ⊆ L.piece p) :
    ∀ v ∈ I, RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (out v) :=
  fun v hv ↦ ⟨(h.2.1 v (hIP hv)).1, (h.2.1 v (hIP hv)).2, h.2.2.1 v hv⟩

public theorem conv33Charge_mono {cg cg' : ℕ} (h : cg ≤ cg') (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    conv33Charge cg ctx L raw j p f I so ta ≤ conv33Charge cg' ctx L raw j p f I so ta := by
  unfold conv33Charge
  gcongr

public theorem conv33Charge_ge (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    cg * (n + 1) ≤ conv33Charge cg ctx L raw j p f I so ta := by
  unfold conv33Charge
  calc cg * (n + 1) ≤ cg * (lg31 n + 1) * (n + 1) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem conv31W_ctl {dst : Fin 10} {a : ℕ} (h : conv31Writes n dst a) :
    a < 176 ∨ 256 ≤ a := by
  obtain ⟨lP, lL, sl1, sl2, lE, lR, -, -, l32, l37, -, -, -, -, big, room⟩ := c31_lay n dst
  have low := low_le_seg n
  unfold conv31Writes cstackBase at h
  rw [lE, lR] at h
  omega

public theorem cv33SetW_ty31CW (n : ℕ) (dst : Fin 10) (a : ℕ) (h : cv33SetW a) :
    ty31CW n dst a := by
  unfold cv33SetW at h
  unfold ty31CW conv31Writes ctl31ConvSrcOrd ctl31Leg
  omega

public theorem cv33Call_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {so ta : Fin n ≃ Fin n} {kSo kTa : ℕ} {I : Finset (Fin n)}
    {p : Fin L.count} {src : Region74} {dst : Fin 10} {Ssrc : ℕ} {rowIn : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell τ : ℕ} {wrap : Bool}
    (hf : LegalFamily33 ctx.σ f) (hIP : I ⊆ L.piece p) (hp : p ∈ largePieces74 ctx L)
    (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ordS : SlotWords33 m kSo so) (ordT : SlotWords33 m kTa ta)
    (rep : RepReady33 ctx raw j m) (clean : CleanWords (lay31Pos n) n n m)
    (hsrc : ConvSource74 j src dst) (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (hsel : ∀ m' : Mem (wordWidth 96 n), FrameOn cv33SetW m m' →
      Holds m' ctl31ConvCenter (cM * τ + c0) → Holds m' ctl33SelBase (cv33BaseVal n bM) →
      selWords33 n ctx L p I m')
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ) (hτ : wrap = true → τ ≤ 36)
    (cS : Holds m srcCell Ssrc) (cD : Holds m dstCell (slotBase74 n dst))
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (eS : sM * τ + s0 = kSo) (eD : dM * τ + d0 = kTa) (hkS : kSo ≤ 72) (hkT : kTa ≤ 72)
    (eF : cv33FamVal fM f0 wrap τ = famIdx33 ctx.σ f)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ cM ≤ 1 ∧ bM ≤ 5 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      c0 < 256)
    (hwrap : wrap = true → τ = 36 → 36 ≤ fM * τ + f0) :
    MemSpec (.seq (cv33Set sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell wrap)
        (conv31Full c33Sel c33Sc)) m fun k m' ↦
      ∃ out : Fin n → List (ℕ × ℕ), Cv33Out ctx L j f I p ta dst out m' ∧
        Holds m' ctl31ConvCenter (cM * τ + c0) ∧ Holds m' ctl33SelBase (cv33BaseVal n bM) ∧
        FrameOn (ty31CW n dst) m m' ∧
        k ≤ conv33Charge cg ctx L raw j p f I so ta + cv33SetCost := by
  have hbig := word_big n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have σ36 := st.sigma_eq
  have top := repIdTop31 n
  obtain ⟨-, hsv, -⟩ := convSource_place n (j : ℕ) hsrc
  have c193 : Holds m 193 n := st.dirs.dir.1
  refine MemSpec.bind (cv33Set_spec (wrap := wrap) hsc hdc dx c193 c182 hτ cS cD small hwrap) ?_
  rintro k₁ m₁ ⟨h185, h186, h187, h188, h189, h190, h191, -, f₁, hk₁⟩
  have sub₁ : ∀ a, cv33SetW a → type31Writes n a := fun a h ↦ ty31_glueW n a h
  have st₁ := ty31_static st f₁ sub₁
  have dx₁ := ty31_dir dx f₁ sub₁
  have offW : ∀ a, 256 ≤ a → ¬ cv33SetW a := fun a h w ↦ by unfold cv33SetW at w; omega
  have ordS₁ := ordS.frame (by omega) f₁ fun a l u ↦ offW a (by
    obtain ⟨e, -⟩ := slot33_bounds n (show kSo ≤ 180 by omega); omega)
  have ordT₁ := ordT.frame (by omega) f₁ fun a l u ↦ offW a (by
    obtain ⟨e, -⟩ := slot33_bounds n (show kTa ≤ 180 by omega); omega)
  have hfi : famIdx33 ctx.σ f < 73 := by have := famIdx33_lt hf; omega
  have rep₁ := repWords33_frame hfi (rep.get hf) f₁ fun a l u ↦ offW a (by omega)
  have clean₁ := ty31_clean clean (f₁.same fun a l u ↦ offW a (by omega))
  have list₁ := rowList_frame f₁ list fun a l u ↦ offW a (by omega)
  have c178₁ : Holds m₁ ctl74Piece p :=
    holds_frame f₁ c178 (by unfold ctl74Piece; omega) (by unfold cv33SetW ctl74Piece; omega)
  have sel₁ := hsel m₁ f₁ h190 h191
  refine MemSpec.mono (maskedConv33_words ctx L raw j f (famIdx33 ctx.σ f) so ta kSo kTa I p src
    dst Ssrc rowIn m₁ hfi hkS hkT hIP hp st₁ dx₁ ordS₁ ordT₁ rep₁ clean₁ hsrc srcLo srcHi list₁
    canon lr (fun m' F ↦ selWords33_frame sel₁ F) c178₁ (by rw [← eS]; exact h185)
    (by rw [← eD]; exact h186) h187 h188 (by rw [← eF]; exact h189)) ?_
  rintro k₂ m₂ ⟨out, o1, o2, o3, o4, o5, o6, o7, o8, f₂, hk₂⟩
  refine ⟨out, ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩,
    holds_frame f₂ h190 (by unfold ctl31ConvCenter; omega)
      (fun w ↦ by have := conv31W_ctl w; unfold ctl31ConvCenter at this; omega),
    holds_frame f₂ h191 (by unfold ctl33SelBase; omega)
      (fun w ↦ by have := conv31W_ctl w; unfold ctl33SelBase at this; omega),
    (f₁.mono fun a h ↦ cv33SetW_ty31CW n dst a h).trans (f₂.mono fun a h ↦ Or.inl h), ?_⟩
  have := conv33Charge_mono hcg ctx L raw j p f I so ta
  omega

end Call

section Bridge

variable {n : ℕ}

public theorem cv33BaseVal_route (n : ℕ) : cv33BaseVal n 3 = lay33Route n := by
  unfold cv33BaseVal lay33Route; ring

public theorem cv33BaseVal_KW (n : ℕ) : cv33BaseVal n 4 = lay33KW n := by
  unfold cv33BaseVal lay33KW lay33Route; ring

public theorem cv33BaseVal_BW (n : ℕ) : cv33BaseVal n 5 = lay33BW n := by
  unfold cv33BaseVal lay33BW lay33Route; ring

public theorem selW33_frame_low {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : SelW33 ctx L m) (f : FrameOn W m m')
    (off : ∀ a, W a → a < 256) : SelW33 ctx L m' := by
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have Fa := lay33_facts n
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have := i.isLt
    exact holds_frame f (h.1 i) (by omega) fun w ↦ by have := off _ w; omega
  · have := i.isLt
    exact holds_frame f (h.2 i) (by omega) fun w ↦ by have := off _ w; omega

public theorem selW33_typed {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {τ : ℕ} {m : Mem (wordWidth 96 n)} (h : SelW33 ctx L m) (hσ : ctx.σ ≤ 36) (hτ : τ ≤ 36)
    (c190 : Holds m ctl31ConvCenter τ) (c191 : Holds m ctl33SelBase (lay33KW n)) :
    SelWordsAt33 L p (typedMembers33 ctx L τ p) (lay33KW n) τ m := by
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have hbig := word_big n
  refine ⟨c190, c191, r3, by omega, by omega, fun i hi ↦
    ⟨ctx.kind (L.member i) + 1, ?_, h.1 i, ?_⟩⟩
  · have := ctx.cover (L.member i); omega
  · simp [typedMembers33, hi]

public theorem selW33_interior {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} (h : SelW33 ctx L m) (c190 : Holds m ctl31ConvCenter 0)
    (c191 : Holds m ctl33SelBase (lay33BW n)) :
    SelWordsAt33 L p (L.piece p \ L.bd) (lay33BW n) 0 m := by
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have hbig := word_big n
  refine ⟨c190, c191, by omega, r4, by omega, fun i hi ↦
    ⟨if L.member i ∈ L.bd then 1 else 0, by split_ifs <;> omega, h.2 i, ?_⟩⟩
  by_cases hb : L.member i ∈ L.bd <;> simp [hb, hi]

public theorem selW33_boundary {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} (h : SelW33 ctx L m) (c190 : Holds m ctl31ConvCenter 1)
    (c191 : Holds m ctl33SelBase (lay33BW n)) :
    SelWordsAt33 L p (L.piece p ∩ L.bd) (lay33BW n) 1 m := by
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have hbig := word_big n
  refine ⟨c190, c191, by omega, r4, by omega, fun i hi ↦
    ⟨if L.member i ∈ L.bd then 1 else 0, by split_ifs <;> omega, h.2 i, ?_⟩⟩
  by_cases hb : L.member i ∈ L.bd <;> simp [hb, hi]

public theorem routeWords33_set {ctx : Section74Context n} {L : StaticData74 n} {j t : ℕ}
    {p : Fin L.count} {m m' : Mem (wordWidth 96 n)} (h : RouteWords33 ctx L j t p (lay33Route n) m)
    (F : FrameOn cv33SetW m m') : RouteWords33 ctx L j t p (lay33Route n) m' := by
  have Fa := lay33_facts n
  exact routeWords33_frame h F (by omega) fun a l u w ↦ by unfold cv33SetW at w; omega

public theorem selRoute33_cv33 {ctx : Section74Context n} {L : StaticData74 n} {j t : ℕ}
    {p : Fin L.count} {c : RouteClass33} (hc : c ≠ .zero) {m m' : Mem (wordWidth 96 n)}
    (h : RouteWords33 ctx L j t p (lay33Route n) m) (F : FrameOn cv33SetW m m')
    (c190 : Holds m' ctl31ConvCenter (routeCode33 c))
    (c191 : Holds m' ctl33SelBase (cv33BaseVal n 3)) :
    selWords33 n ctx L p (routeSet33 ctx L j t p c) m' := by
  have Fa := lay33_facts n
  rw [cv33BaseVal_route] at c191
  exact selRoute33_words (selRoute33_of_routeWords33 hc (routeWords33_set h F) c190 c191
    (by omega) (by omega))

public theorem routeSet33_sub (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ)
    (p : Fin L.count) (c : RouteClass33) : routeSet33 ctx L j t p c ⊆ L.piece p :=
  fun _ hv ↦ ((mem_routeSet33 ctx L j t p).mp hv).1

public theorem cv33FamVal_T9 {τ : ℕ} (h1 : 1 ≤ τ) (h36 : τ ≤ 36) :
    cv33FamVal 1 37 true τ = 37 + τ - 36 * (if τ = 36 then 1 else 0) ∧
      cv33FamVal 1 37 true τ = famIdx33 36 (.cumulative τ) := by
  have hf : LegalFamily33 36 (.cumulative τ) := ⟨h1, h36⟩
  obtain ⟨b37, other, -⟩ := famIdx33_block37 hf
  unfold cv33FamVal
  by_cases h : τ = 36
  · subst h
    simp only [true_and, ↓reduceIte, b37]
  · simp only [h, and_false, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    rw [other (fun e ↦ h (RoundRowFamily.cumulative.inj e))]
    simp only [famIdx31]
    omega

end Bridge

section Calls

variable {n : ℕ}

@[expose] public def cv33T1 : Stmt :=
  .seq (cv33Set 0 0 0 2 0 0 1 0 4 181 238 false) (conv31Full c33Sel c33Sc)

@[expose] public def cv33T3d : Stmt :=
  .seq (cv33Set 0 2 0 37 0 1 0 0 5 239 244 false) (conv31Full c33Sel c33Sc)

@[expose] public def cv33T4 : Stmt :=
  .seq (cv33Set 1 35 1 36 1 36 0 1 3 244 240 false) (conv31Full c33Sel c33Sc)

@[expose] public def cv33T5 : Stmt :=
  .seq (cv33Set 0 2 1 36 1 0 0 2 3 239 241 false) (conv31Full c33Sel c33Sc)

@[expose] public def cv33T6 : Stmt :=
  .seq (cv33Set 1 35 0 1 1 36 0 3 3 244 242 false) (conv31Full c33Sel c33Sc)

@[expose] public def cv33T7 : Stmt :=
  .seq (cv33Set 0 2 0 1 1 0 0 3 3 239 243 false) (conv31Full c33Sel c33Sc)

@[expose] public def cv33T9 : Stmt :=
  .seq (cv33Set 0 1 1 36 1 37 0 3 3 244 245 true) (conv31Full c33Sel c33Sc)

@[expose] public def cv33P2 : Stmt :=
  .seq (cv33Set 0 0 0 72 0 0 0 1 5 181 239 false) (conv31Full c33Sel c33Sc)

public theorem Cv33Out.keep {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {f : RoundRowFamily} {I : Finset (Fin n)} {p : Fin L.count}
    {ta : Fin n ≃ Fin n} {dst : Fin 10} {out : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} (K : Keep33 ctx L raw u j m)
    (o : Cv33Out ctx L j f I p ta dst out m') (F : FrameOn (ty31CW n dst) m m') :
    Keep33 ctx L raw u j m' :=
  keep33_frame K (F.mono fun a h ↦ Or.inl (ty31CW_type n dst a h)) o.2.2.2.2.2.2.1
    o.2.2.2.2.2.2.2

public theorem keep33_slotC {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (K : Keep33 ctx L raw u j m)
    (t : Fin ctx.σ) : SlotWords33 m (36 + ((t : ℕ) + 1)) (ordC33 ctx u j t) :=
  (K.orders.2 t).2.1.1

public theorem keep33_slotPrev {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (K : Keep33 ctx L raw u j m) :
    SlotWords33 m 0 (prevOrder33 ctx u j) :=
  K.orders.1.1

public theorem cv33T1_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec cv33T1 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) p (ordS33 ctx u j t) 1
        out m' ∧ Keep33 ctx L raw u j m' ∧ FrameOn (ty31CW n 1) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
        (prevOrder33 ctx u j) (ordS33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have ht := t.isLt
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  refine MemSpec.mono (cv33Call_spec (sM := 0) (s0 := 0) (dM := 0) (d0 := 2) (fM := 0) (f0 := 0)
    (cM := 1) (c0 := 0) (bM := 4) (srcCell := 181) (dstCell := 238) (wrap := false)
    (src := bank74 j) (dst := 1) (kSo := 0) (kTa := slot33StageDst)
    (I := typedMembers33 ctx L ((t : ℕ) + 1) p) hcg (f := .previousFull) trivial
    (Finset.filter_subset _ _) hp K.static K.dir (keep33_slotPrev K) stS K.reps K.posClean
    ⟨by decide, Or.inl rfl⟩ hSb hSb' list (fun v hv ↦ ⟨(rows v hv).1, (rows v hv).2.1⟩)
    (fun v hv ↦ (rows v (Finset.filter_subset _ _ hv)).2.2) ?_ c178 c182 (by simp) c181 d238
    (by decide) (by decide) (by simp) (by simp [slot33StageDst]) (by omega) (by decide)
    (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide) (by simp)) ?_
  · intro m' F c190 c191
    rw [cv33BaseVal_KW] at c191
    have e : 1 * ((t : ℕ) + 1) + 0 = (t : ℕ) + 1 := by ring
    rw [e] at c190
    exact ⟨_, _, selW33_typed (selW33_frame_low K.sel F fun a w ↦ by unfold cv33SetW at w; omega)
      σ36.le (by omega) c190 c191⟩
  · rintro k m' ⟨out, o, -, -, F, hk⟩
    exact ⟨out, o, o.keep K F, F, hk⟩

public theorem cv33T4_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L) (ht : 0 < (t : ℕ))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cells : rowListCells (L.pieceRows74 p crow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
      LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T4 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x) p
        (ordC33 ctx u j t) 3 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 3) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d240 : Holds m 240 (slotBase74 n 3) := dB (.slot 3)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  refine MemSpec.mono (cv33Call_spec (sM := 1) (s0 := 35) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 1) (bM := 3) (srcCell := 244) (dstCell := 240) (wrap := false)
    (src := .slot 7) (dst := 3) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := 36 + ((t : ℕ) + 1)) hcg (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir (keep33_slotC K (prevType31 t)) (keep33_slotC K t)
    K.reps K.posClean ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 7 = regionBase n (.slot 7) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d244 d240
    (by decide) (by decide) (by rw [eP]; omega) (by omega) (by rw [eP]; omega) (by omega)
    ?_ (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .x) (by decide) words F (by simpa [routeCode33] using c190) c191
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    have Fa := lay33_facts n
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 3 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv33T3d_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L) (ht : (t : ℕ) = 0)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ L.piece p \ L.bd, LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T3d m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) p (ordC33 ctx u j t) 7 out m' ∧
      Keep33 ctx L raw u j m' ∧ FrameOn (ty31CW n 7) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
        (ordS33 ctx u j t) (ordC33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  refine MemSpec.mono (cv33Call_spec (sM := 0) (s0 := 2) (dM := 0) (d0 := 37) (fM := 0)
    (f0 := 1) (cM := 0) (c0 := 0) (bM := 5) (srcCell := 239) (dstCell := 244) (wrap := false)
    (src := .slot 2) (dst := 7) (kSo := slot33StageDst) (kTa := 36 + ((t : ℕ) + 1))
    (I := L.piece p \ L.bd) hcg (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    Finset.sdiff_subset hp K.static K.dir stS (keep33_slotC K t) K.reps K.posClean
    ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 2 = regionBase n (.slot 2) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d239 d244 (by decide) (by decide) (by simp [slot33StageDst])
    (by omega) (by decide) (by omega) (by simp [cv33FamVal, famIdx33, famIdx31]; omega)
    (by decide) (by simp)) ?_
  · intro m' F c190 c191
    rw [cv33BaseVal_BW] at c191
    rw [show 0 * ((t : ℕ) + 1) + 0 = 0 by ring] at c190
    exact ⟨_, _, selW33_interior (selW33_frame_low K.sel F fun a w ↦ by unfold cv33SetW at w; omega)
      c190 c191⟩
  · rintro k m' ⟨out, o, -, -, F, hk⟩
    exact ⟨out, o, o.keep K F, F, hk⟩

public theorem cv33T5_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
      LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T5 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) p
        (ordC33 ctx u j t) 4 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 4) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
        cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d241 : Holds m 241 (slotBase74 n 4) := dB (.slot 4)
  refine MemSpec.mono (cv33Call_spec (sM := 0) (s0 := 2) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 0) (cM := 0) (c0 := 2) (bM := 3) (srcCell := 239) (dstCell := 241) (wrap := false)
    (src := .slot 2) (dst := 4) (kSo := slot33StageDst) (kTa := 36 + ((t : ℕ) + 1)) hcg
    (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir stS (keep33_slotC K t) K.reps K.posClean
    ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 2 = regionBase n (.slot 2) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d239 d241 (by decide) (by decide) (by simp [slot33StageDst])
    (by omega) (by decide) (by omega) (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide)
    (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .y) (by decide) words F (by simpa [routeCode33] using c190) c191
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 4 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv33T6_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L) (ht : 0 < (t : ℕ))
    (stH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cells : rowListCells (L.pieceRows74 p crow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T6 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordH33 ctx u j t) 5 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 5) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordH33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d242 : Holds m 242 (slotBase74 n 5) := dB (.slot 5)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  refine MemSpec.mono (cv33Call_spec (sM := 1) (s0 := 35) (dM := 0) (d0 := 1) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 244) (dstCell := 242) (wrap := false)
    (src := .slot 7) (dst := 5) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := slot33StageSrc) hcg (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir (keep33_slotC K (prevType31 t)) stH
    K.reps K.posClean ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 7 = regionBase n (.slot 7) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d244 d242 (by decide) (by decide) (by rw [eP]; omega)
    (by simp [slot33StageSrc]) (by rw [eP]; omega) (by decide) ?_ (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) words F (by simpa [routeCode33] using c190) c191
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 5 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv33T7_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (stH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T7 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordH33 ctx u j t) 6 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 6) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordS33 ctx u j t) (ordH33 ctx u j t) +
        cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d243 : Holds m 243 (slotBase74 n 6) := dB (.slot 6)
  refine MemSpec.mono (cv33Call_spec (sM := 0) (s0 := 2) (dM := 0) (d0 := 1) (fM := 1)
    (f0 := 0) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 239) (dstCell := 243) (wrap := false)
    (src := .slot 2) (dst := 6) (kSo := slot33StageDst) (kTa := slot33StageSrc) hcg
    (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir stS stH K.reps K.posClean
    ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 2 = regionBase n (.slot 2) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d239 d243 (by decide) (by decide) (by simp [slot33StageDst])
    (by simp [slot33StageSrc]) (by decide) (by decide) (by simp [cv33FamVal, famIdx33, famIdx31])
    (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) words F (by simpa [routeCode33] using c190) c191
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 6 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv33T9_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {urow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L)
    (stH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p urow))
    (cells : rowListCells (L.pieceRows74 p urow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (urow v) ∧
      ∀ x ∈ urow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      LocalRuns (ordH33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (urow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T9 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordC33 ctx u j t) 8 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 8) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordH33 ctx u j t) (ordC33 ctx u j t) +
        cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d245 : Holds m 245 (slotBase74 n 8) := dB (.slot 8)
  have eF : cv33FamVal 1 37 true ((t : ℕ) + 1) = famIdx33 ctx.σ (.cumulative ((t : ℕ) + 1)) := by
    exact (cv33FamVal_T9 (by omega) (by omega)).2.trans
      (congrArg (fun s ↦ famIdx33 s (.cumulative ((t : ℕ) + 1))) σ36.symm)
  refine MemSpec.mono (cv33Call_spec (sM := 0) (s0 := 1) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 37) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 244) (dstCell := 245) (wrap := true)
    (src := .slot 7) (dst := 8) (kSo := slot33StageSrc) (kTa := 36 + ((t : ℕ) + 1)) hcg
    (f := .cumulative ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir stH (keep33_slotC K t) K.reps K.posClean
    ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 7 = regionBase n (.slot 7) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (fun _ ↦ by omega) d244 d245 (by decide) (by decide) (by simp [slot33StageSrc])
    (by omega) (by decide) (by omega) eF (by decide) (fun _ _ ↦ by omega)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) words F (by simpa [routeCode33] using c190) c191
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 8 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv33P2_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {p : Fin L.count} {Sb τ : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ largePieces74 ctx L)
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ)
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec cv33P2 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j .previousFull (L.piece p ∩ L.bd) p (ordC33 ctx u j (lastType ctx)) 2
        out m' ∧ Keep33 ctx L raw u j m' ∧ FrameOn (ty31CW n 2) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd)
        (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have eL : (((lastType ctx : Fin ctx.σ)) : ℕ) = ctx.σ - 1 := rfl
  refine MemSpec.mono (cv33Call_spec (sM := 0) (s0 := 0) (dM := 0) (d0 := 72) (fM := 0)
    (f0 := 0) (cM := 0) (c0 := 1) (bM := 5) (srcCell := 181) (dstCell := 239) (wrap := false)
    (src := bank74 j) (dst := 2) (kSo := 0) (kTa := 36 + (((lastType ctx : Fin ctx.σ) : ℕ) + 1))
    (I := L.piece p ∩ L.bd) hcg (f := .previousFull) trivial Finset.inter_subset_left hp
    K.static K.dir (keep33_slotPrev K) (keep33_slotC K (lastType ctx)) K.reps K.posClean
    ⟨by decide, Or.inl rfl⟩ hSb hSb' list (fun v hv ↦ ⟨(rows v hv).1, (rows v hv).2.1⟩)
    (fun v hv ↦ (rows v (Finset.inter_subset_left hv)).2.2) ?_ c178 c182 (by simp) c181 d239
    (by decide) (by decide) (by simp) (by rw [eL]; omega) (by omega) (by rw [eL]; omega)
    (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide) (by simp)) ?_
  · intro m' F c190 c191
    rw [cv33BaseVal_BW] at c191
    rw [show 0 * τ + 1 = 1 by ring] at c190
    exact ⟨_, _, selW33_boundary (selW33_frame_low K.sel F fun a w ↦ by unfold cv33SetW at w; omega)
      c190 c191⟩
  · rintro k m' ⟨out, o, -, -, F, hk⟩
    exact ⟨out, o, o.keep K F, F, hk⟩

end Calls

end BeyondImp033Call

#print axioms BeyondImp033Call.cv33Base_spec
#print axioms BeyondImp033Call.cv33Core_spec
#print axioms BeyondImp033Call.cv33Wrap37_spec
#print axioms BeyondImp033Call.cv33Set_spec
#print axioms BeyondImp033Call.SlotWords33.frame
#print axioms BeyondImp033Call.stage33Copy_spec
#print axioms BeyondImp033Call.stage33_spec
#print axioms BeyondImp033Call.type33W_num
#print axioms BeyondImp033Call.keep33_frame
#print axioms BeyondImp033Call.clean_stage33
#print axioms BeyondImp033Call.static_stage33
#print axioms BeyondImp033Call.stage33_keep33
#print axioms BeyondImp033Call.slotWords33_staged_keep
#print axioms BeyondImp033Call.Cv33Out.runsOk
#print axioms BeyondImp033Call.conv33Charge_mono
#print axioms BeyondImp033Call.conv33Charge_ge
#print axioms BeyondImp033Call.cv33SetW_ty31CW
#print axioms BeyondImp033Call.cv33Call_spec
#print axioms BeyondImp033Call.cv33BaseVal_route
#print axioms BeyondImp033Call.cv33BaseVal_KW
#print axioms BeyondImp033Call.cv33BaseVal_BW
#print axioms BeyondImp033Call.selW33_frame_low
#print axioms BeyondImp033Call.selW33_typed
#print axioms BeyondImp033Call.selW33_interior
#print axioms BeyondImp033Call.selW33_boundary
#print axioms BeyondImp033Call.routeWords33_set
#print axioms BeyondImp033Call.selRoute33_cv33
#print axioms BeyondImp033Call.routeSet33_sub
#print axioms BeyondImp033Call.cv33FamVal_T9
#print axioms BeyondImp033Call.Cv33Out.keep
#print axioms BeyondImp033Call.keep33_slotC
#print axioms BeyondImp033Call.keep33_slotPrev
#print axioms BeyondImp033Call.cv33T1_spec
#print axioms BeyondImp033Call.cv33T3d_spec
#print axioms BeyondImp033Call.cv33T4_spec
#print axioms BeyondImp033Call.cv33T5_spec
#print axioms BeyondImp033Call.cv33T6_spec
#print axioms BeyondImp033Call.cv33T7_spec
#print axioms BeyondImp033Call.cv33T9_spec
#print axioms BeyondImp033Call.cv33P2_spec
