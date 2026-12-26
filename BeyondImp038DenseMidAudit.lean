module

public import BeyondImp038DenseUnionAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DenseMid

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp037Call
  BeyondImp037Batch BeyondImp037TwoBatch BeyondImp037Loop BeyondImp037ConvMath BeyondImp037Decode
  BeyondImp037Level BeyondImp037ConvReloc
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038SrcMachine BeyondImp038OrMachine BeyondImp038DescMachine BeyondImp038TaggedDesc
  BeyondImp038EventStream BeyondImp038Dyn BeyondImp038DynOp BeyondImp038CallSetup
  BeyondImp038EventBuild BeyondImp038SlotOut BeyondImp038ReqPrep BeyondImp038DescSetup
  BeyondImp038DenseUnion

local macro "hread" : tactic => `(tactic| first
  | assumption
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
      Nat.add_sub_cancel]) <;> first | rfl | assumption))

local macro "hrd " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
    Nat.add_sub_cancel, $ls,*] <;> first | rfl | assumption))

local macro "oframe " "[" W:ident "] " o:term : tactic => `(tactic| (
  (repeat' refine Only.upd ?_ ?_ ?_) <;> first | exact $o | omega | (unfold $W; omega)))

section Gen
variable {w : ℕ}

theorem rpwGet {m : Mem w} : ∀ {S : ℕ} {rs : List (ℕ × ℕ)}, RunPairWords m S rs →
    ∀ c (hc : c < rs.length), Holds m (S + 3 * c) rs[c].1 ∧ Holds m (S + 3 * c + 1) rs[c].2
  | _, [], _, c, hc => absurd hc (by simp)
  | S, (lo, hi) :: tl, h, c, hc => by
    obtain ⟨-, -, h0, h1, h2⟩ := h
    rcases c with _ | c
    · exact ⟨h0, h1⟩
    · have := rpwGet h2 c (by simpa using hc)
      simp only [List.getElem_cons_succ]
      rw [show S + 3 * (c + 1) = S + 3 + 3 * c by ring]
      exact this

theorem endpGetD {i : ℕ} : ∀ {rs : List (ℕ × ℕ)} {c : ℕ} (hc : c < rs.length),
    (endp38 i rs).getD (2 * c) (0, 0) = (rs[c].1, i) ∧
      (endp38 i rs).getD (2 * c + 1) (0, 0) = (rs[c].2, i)
  | [], _, hc => absurd hc (by simp)
  | x :: xs, c, hc => by
    rcases c with _ | c
    · simp [endp38]
    · have := endpGetD (i := i) (rs := xs) (c := c) (by simpa using hc)
      simp only [endp38, List.getElem_cons_succ]
      rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring, show 2 * c + 1 + 1 + 1 = 2 * c + 1 + 1 + 1 from rfl]
      simpa [List.getD_cons_succ] using this

theorem selPreSucc (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) :
    selPre38 sel rows (j + 1) =
      selPre38 sel rows j ++ (if sel j = 1 then [rows.getD j []] else []) := by
  unfold selPre38
  rw [List.range_succ, List.filter_append]
  by_cases h : sel j = 1 <;> simp [h]

theorem selRunsSucc (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) :
    selRuns38 sel rows (j + 1) =
      selRuns38 sel rows j + (if sel j = 1 then (rows.getD j []).length else 0) := by
  unfold selRuns38
  rw [selPreSucc]
  by_cases h : sel j = 1 <;> simp [h]

theorem selRunsMono (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) {j j' : ℕ} (h : j ≤ j') :
    selRuns38 sel rows j ≤ selRuns38 sel rows j' := by
  induction j' with
  | zero => rw [Nat.le_zero.1 h]
  | succ j' ih =>
    rcases Nat.lt_or_ge j (j' + 1) with h' | h'
    · rw [selRunsSucc]; have := ih (by omega); omega
    · rw [show j = j' + 1 by omega]

theorem rawEvSelSucc (sel : ℕ → ℕ) (rows : List (List (ℕ × ℕ))) (j : ℕ) :
    rawEv38 (selPre38 sel rows (j + 1)) = rawEv38 (selPre38 sel rows j) ++
      endp38 (selPre38 sel rows j).length (if sel j = 1 then rows.getD j [] else []) := by
  rw [selPreSucc]
  by_cases h : sel j = 1
  · simp only [h, ite_true, rawEv38_snoc]
  · simp [h, endp38]

theorem rpwFrame {m m' : Mem w} : ∀ {S : ℕ} {rs : List (ℕ × ℕ)}, RunPairWords m S rs →
    (∀ a, S ≤ a → a < S + 3 * rs.length → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) →
    RunPairWords m' S rs
  | _, [], _, _ => trivial
  | S, (lo, hi) :: tl, h, e => by
    obtain ⟨f0, f1, h0, h1, h2⟩ := h
    refine ⟨f0, f1, (e S (by omega) (by simp only [List.length_cons]; omega)).trans h0,
      (e (S + 1) (by omega) (by simp only [List.length_cons]; omega)).trans h1, rpwFrame h2 fun a ha hb => e a
        (by omega) (by simp at hb ⊢; omega)⟩

theorem selPreMem {sel : ℕ → ℕ} {rows : List (List (ℕ × ℕ))} {j : ℕ} {r : List (ℕ × ℕ)}
    (h : r ∈ selPre38 sel rows j) : r ∈ rows ∨ r = [] := by
  obtain ⟨j', -, rfl⟩ := List.mem_map.1 h
  rcases Nat.lt_or_ge j' rows.length with h' | h'
  · rw [List.getD_eq_getElem _ _ h']; exact Or.inl (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ h']; exact Or.inr rfl

set_option maxHeartbeats 8000000 in

public theorem genInner38L_spec {X P Q T S t0 i : ℕ} {rs : List (ℕ × ℕ)} {m : Mem w}
    (hPQ : P + T ≤ Q) (hQw : Q + T < 2 ^ w) (hXS : X + 14 ≤ S) (hT : t0 + 2 * rs.length ≤ T)
    (hS : S + 3 * rs.length ≤ P) (src : RunPairWords m S rs)
    (h4 : Holds m (X + 4) t0) (h5 : Holds m (X + 5) (P + t0)) (h6 : Holds m (X + 6) (Q + t0))
    (h7 : Holds m (X + 7) rs.length) (h8 : Holds m (X + 8) S) (h3 : Holds m (X + 3) i) :
    MemSpec (genInner38 X) m fun k m' =>
      (∀ q < 2 * rs.length, Holds m' (P + t0 + q) ((endp38 i rs).getD q (0, 0)).1 ∧
        Holds m' (Q + t0 + q) ((endp38 i rs).getD q (0, 0)).2) ∧
      Holds m' (X + 4) (t0 + 2 * rs.length) ∧ Holds m' (X + 5) (P + (t0 + 2 * rs.length)) ∧
      Holds m' (X + 6) (Q + (t0 + 2 * rs.length)) ∧
      Only (InnerWr38 P Q X t0 rs.length) m m' ∧ k ≤ 77 * rs.length + 3 := by
  set c := rs.length with hc
  have rd := rpwGet src
  unfold genInner38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun d m1 => d ≤ c ∧ Holds m1 (X + 7) (c - d) ∧ Holds m1 (X + 8) (S + 3 * d) ∧
      Holds m1 (X + 4) (t0 + 2 * d) ∧ Holds m1 (X + 5) (P + t0 + 2 * d) ∧
      Holds m1 (X + 6) (Q + t0 + 2 * d) ∧
      (∀ q < 2 * d, Holds m1 (P + t0 + q) ((endp38 i rs).getD q (0, 0)).1 ∧
        Holds m1 (Q + t0 + q) ((endp38 i rs).getD q (0, 0)).2) ∧
      Only (InnerWr38 P Q X t0 c) m m1)
    (fun d => c - d) (fun d => 77 * (c - d)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using h7, by simpa using h8, by simpa using h4, by simpa using h5,
      by simpa using h6, fun q hq => by omega, Only.refl _ _⟩) ?_
  · rintro d m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro d m1 u ⟨hd, a7, a8, a4, a5, a6, aw, o⟩ hu hz
    have hlt : d < c := by
      by_contra hc'
      rw [show c - d = 0 by omega] at a7
      rw [a7] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    obtain ⟨r0, r1⟩ := rd d hlt
    have b0 : Holds m1 (S + 3 * d) rs[d].1 :=
      (o _ (by omega) (by unfold InnerWr38; omega)).trans r0
    have b1 : Holds m1 (S + 3 * d + 1) rs[d].2 :=
      (o _ (by omega) (by unfold InnerWr38; omega)).trans r1
    have a3 : Holds m1 (X + 3) i := (o _ (by omega) (by unfold InnerWr38; omega)).trans h3
    obtain ⟨e0, e1⟩ := endpGetD (i := i) hlt
    unfold genInnerBody38
    mstep derefWordCell_spec (p := S + 3 * d) (off := 0) a8 b0
    mstep storeWordDeref_spec (p := P + t0 + 2 * d) (off := 0) (by hread) (by hread)
    mstep storeWordDeref_spec (p := Q + t0 + 2 * d) (off := 0) (by hread) (by hread)
    mstep derefWordCell_spec (p := S + 3 * d) (off := 1) (by hread) (by hread)
    mstep storeWordDeref_spec (p := P + t0 + 2 * d) (off := 1) (by hread) (by hread)
    mstep storeWordDeref_spec (p := Q + t0 + 2 * d) (off := 1) (by hread) (by hread)
    mstep addConstCell_spec (a := P + t0 + 2 * d) (k := 2) (by hread)
    mstep addConstCell_spec (a := Q + t0 + 2 * d) (k := 2) (by hread)
    mstep addConstCell_spec (a := t0 + 2 * d) (k := 2) (by hread)
    mstep addConstCell_spec (a := S + 3 * d) (k := 3) (by hread)
    mlast subConstCell_spec (a := c - d) (k := 1) (by hread)
    refine ⟨d + 1, ⟨by omega, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_⟩, by omega, by omega⟩
    · rw [show c - (d + 1) = c - d - 1 by omega]; hread
    · rw [show S + 3 * (d + 1) = S + 3 * d + 3 by ring]; hread
    · rw [show t0 + 2 * (d + 1) = t0 + 2 * d + 2 by ring]; hread
    · rw [show P + t0 + 2 * (d + 1) = P + t0 + 2 * d + 2 by ring]; hread
    · rw [show Q + t0 + 2 * (d + 1) = Q + t0 + 2 * d + 2 by ring]; hread
    · rcases Nat.lt_or_ge q (2 * d) with h | h
      · obtain ⟨w0, w1⟩ := aw q h
        exact ⟨by hread, by hread⟩
      · rcases (show q = 2 * d ∨ q = 2 * d + 1 by omega) with rfl | rfl
        · rw [e0]; exact ⟨by hread, by hread⟩
        · rw [e1]; exact ⟨by hread, by hread⟩
    · oframe [InnerWr38] o
  · rintro k m' ⟨d, ⟨hd, a7, -, a4, a5, a6, aw, o⟩, hz, hk⟩
    have ed : d = c := by
      by_contra hc'
      rw [a7] at hz
      exact ofNat_word_ne_zero (by omega : 0 < c - d) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ed
    refine ⟨aw, a4, by rw [← Nat.add_assoc]; exact a5, by rw [← Nat.add_assoc]; exact a6, o, ?_⟩
    simp only [Nat.sub_zero] at hk
    omega

@[expose] public def genLoop38 (X : ℕ) : Stmt := whileCell X (genOuterBody38 X)

set_option maxHeartbeats 16000000 in

public theorem genLoop38L_spec {X b F P Q Tc : ℕ} {rows : List (List (ℕ × ℕ))} {sel : ℕ → ℕ}
    {m : Mem w} (hXb : X + 14 ≤ b) (hXF : X + 14 ≤ F)
    (hRL : b + rows.length + 1 + 3 * runsBefore rows rows.length ≤ P)
    (hF : F + rows.length ≤ P) (hPQ : P + Tc ≤ Q) (hQw : Q + Tc < 2 ^ w)
    (hT : 2 * selRuns38 sel rows rows.length ≤ Tc) (rl : RowList74 m b rows)
    (hs : ∀ j < rows.length, sel j ≤ 1 ∧ Holds m (F + j) (sel j))
    (i0 : Holds m X rows.length) (i1 : Holds m (X + 1) b) (i2 : Holds m (X + 2) F)
    (i3 : Holds m (X + 3) 0) (i4 : Holds m (X + 4) 0) (i5 : Holds m (X + 5) P)
    (i6 : Holds m (X + 6) Q) (i12 : Holds m (X + 12) 3)
    (i13 : Holds m (X + 13) (b + rows.length + 1)) :
    MemSpec (genLoop38 X) m fun k m' =>
      (∀ q < 2 * selRuns38 sel rows rows.length,
        Holds m' (P + q) ((rawEv38 (selPre38 sel rows rows.length)).getD q (0, 0)).1 ∧
        Holds m' (Q + q) ((rawEv38 (selPre38 sel rows rows.length)).getD q (0, 0)).2) ∧
      Holds m' (X + 3) (selPre38 sel rows rows.length).length ∧
      Holds m' (X + 4) (2 * selRuns38 sel rows rows.length) ∧
      Only (GenWr38 P Q X Tc) m m' ∧
      k ≤ 81 * rows.length + 77 * selRuns38 sel rows rows.length + 3 := by
  set K := rows.length with hK
  set RT := selRuns38 sel rows K with hRT
  have rbK : ∀ j ≤ K, runsBefore rows j ≤ runsBefore rows K := fun j hj => runsBefore_mono hj
  have z0 : selRuns38 sel rows 0 = 0 := by simp [selRuns38, selPre38]
  have z1 : (selPre38 sel rows 0).length = 0 := by simp [selPre38]
  unfold genLoop38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun j m1 => j ≤ K ∧ Holds m1 X (K - j) ∧ Holds m1 (X + 1) (b + j) ∧
      Holds m1 (X + 2) (F + j) ∧ Holds m1 (X + 3) (selPre38 sel rows j).length ∧
      Holds m1 (X + 4) (2 * selRuns38 sel rows j) ∧
      Holds m1 (X + 5) (P + 2 * selRuns38 sel rows j) ∧
      Holds m1 (X + 6) (Q + 2 * selRuns38 sel rows j) ∧
      Holds m1 (X + 12) 3 ∧ Holds m1 (X + 13) (b + K + 1) ∧
      (∀ q < 2 * selRuns38 sel rows j,
        Holds m1 (P + q) ((rawEv38 (selPre38 sel rows j)).getD q (0, 0)).1 ∧
        Holds m1 (Q + q) ((rawEv38 (selPre38 sel rows j)).getD q (0, 0)).2) ∧
      Only (GenWr38 P Q X Tc) m m1)
    (fun j => K - j) (fun j => 81 * (K - j) + 77 * (RT - selRuns38 sel rows j))
    (by omega) ?_ ?_ (g := 0) ⟨Nat.zero_le _, by simpa using i0, by simpa using i1,
      by simpa using i2, by rw [z1]; exact i3, by rw [z0]; exact i4, by rw [z0]; simpa using i5,
      by rw [z0]; simpa using i6, i12, i13, fun q hq => by rw [z0] at hq; omega,
      Only.refl _ _⟩) ?_
  · rintro j m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro j m1 u ⟨hj, a0, a1, a2, a3, a4, a5, a6, a12, a13, aw, o⟩ hu hz
    have hlt : j < K := by
      by_contra hc'
      rw [show K - j = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    obtain ⟨s01, hsj⟩ := hs j hlt
    set S0 := selRuns38 sel rows j with hS0
    set i0 := (selPre38 sel rows j).length with hi0
    have rs1 := runsBefore_succ (rows := rows) hlt
    have mono1 := selRunsMono sel rows (show j + 1 ≤ K by omega)
    have succR := selRunsSucc sel rows j
    rw [List.getD_eq_getElem _ _ hlt] at succR
    have rb1 := rbK (j + 1) (by omega)
    have fitRL : b + K + 1 + 3 * runsBefore rows K < 2 ^ w := rl.2.1
    have hRL' : b + K + 1 + 3 * runsBefore rows K ≤ P := hRL
    set rsj : List (ℕ × ℕ) := if sel j = 1 then rows[j] else [] with hrsj
    have lenRs : (runsBefore rows (j + 1) - runsBefore rows j) * sel j = rsj.length := by
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [hrsj, e, rs1]
    have rsLe : rsj.length ≤ rows[j].length := by
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [hrsj, e]
    have lenRs' : S0 + rsj.length = selRuns38 sel rows (j + 1) := by
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [hrsj, e] at succR ⊢ <;>
        omega
    have hb0 : Holds m1 (b + j) (runsBefore rows j) :=
      (o _ (by omega) (by unfold GenWr38; omega)).trans (rl.header (by omega))
    have hb1 : Holds m1 (b + j + 1) (runsBefore rows (j + 1)) :=
      (o _ (by omega) (by unfold GenWr38; omega)).trans (by
        have := rl.header (i := j + 1) (by omega); rwa [← Nat.add_assoc] at this)
    have hfj : Holds m1 (F + j) (sel j) := (o _ (by omega) (by unfold GenWr38; omega)).trans hsj
    set Sa := b + K + 1 + 3 * runsBefore rows j with hSa
    have rpw : RunPairWords m1 Sa rsj := by
      by_cases e : sel j = 1
      · simp only [hrsj, e, ite_true]
        exact rpwFrame (rl.row hlt) fun a h1 h2 => o _ (by omega) (by unfold GenWr38; omega)
      · simp only [hrsj, e, ite_false]; trivial
    unfold genOuterBody38
    mstep derefWordCell_spec (p := b + j) (off := 1) a1 hb1
    mstep derefWordCell_spec (p := b + j) (off := 0) (by hread) (by hread)
    mstep subCells_spec (a := runsBefore rows (j + 1)) (b := runsBefore rows j) (by hread)
      (by hread) (bLt := by omega) (le := by omega)
    mstep derefWordCell_spec (p := F + j) (off := 0) (by hread) (by hread)
    mstep mulCells_spec (a := runsBefore rows (j + 1) - runsBefore rows j) (b := sel j)
      (by hread) (by hread)
    mstep mulCells_spec (a := runsBefore rows j) (b := 3) (by hread) (by hread)
    mstep order74AddCells_spec (a := runsBefore rows j * 3) (b := b + K + 1) (by hread) (by hread)
    refine MemSpec.bind (genInner38L_spec (X := X) (P := P) (Q := Q) (T := Tc) (S := Sa)
      (t0 := 2 * S0) (i := i0) (rs := rsj) hPQ hQw (by omega) (by omega) (by omega)
      (rpwFrame rpw fun a h1 h2 => by hread)
      (by hread) (by hread) (by hread) (by rw [← lenRs]; hread)
      (by rw [hSa, show runsBefore rows j * 3 + (b + K + 1) = b + K + 1 + 3 * runsBefore rows j
        by ring]; hread) (by hread)) ?_
    rintro k3 m3 ⟨iw, i4', i5', i6', io, ik⟩
    have r3 : Holds m3 (X + 3) i0 := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r11 : Holds m3 (X + 11) (sel j) :=
      (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r1 : Holds m3 (X + 1) (b + j) := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r2 : Holds m3 (X + 2) (F + j) := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r0 : Holds m3 X (K - j) := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r12 : Holds m3 (X + 12) 3 := (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    have r13 : Holds m3 (X + 13) (b + K + 1) :=
      (io _ (by omega) (by unfold InnerWr38; omega)).trans (by hread)
    mstep order74AddCells_spec (a := i0) (b := sel j) r3 r11
    mstep addConstCell_spec (a := b + j) (k := 1) (by hread)
    mstep addConstCell_spec (a := F + j) (k := 1) (by hread)
    mlast subConstCell_spec (a := K - j) (k := 1) (by hread)
    have hev := rawEvSelSucc sel rows j
    rw [List.getD_eq_getElem _ _ hlt, ← hrsj] at hev
    have hlen : (rawEv38 (selPre38 sel rows j)).length = 2 * S0 := by
      rw [rawEv38_length]; rfl
    have hsucc : (selPre38 sel rows (j + 1)).length = i0 + sel j := by
      rw [selPreSucc]
      rcases (show sel j = 0 ∨ sel j = 1 by omega) with e | e <;> simp [e, hi0]
    refine ⟨j + 1, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by hread, by hread, fun q hq => ?_, ?_⟩,
      by omega, ?_⟩
    · rw [show K - (j + 1) = K - j - 1 by omega]; hread
    · rw [show b + (j + 1) = b + j + 1 by omega]; hread
    · rw [show F + (j + 1) = F + j + 1 by omega]; hread
    · rw [hsucc]; hread
    · rw [← lenRs']; have := i4'; rw [show 2 * (S0 + rsj.length) = 2 * S0 + 2 * rsj.length by ring]
      hread
    · rw [← lenRs', show P + 2 * (S0 + rsj.length) = P + (2 * S0 + 2 * rsj.length) by ring]; hread
    · rw [← lenRs', show Q + 2 * (S0 + rsj.length) = Q + (2 * S0 + 2 * rsj.length) by ring]; hread
    · rw [hev]
      rw [← lenRs'] at hq
      rcases Nat.lt_or_ge q (2 * S0) with h | h
      · rw [List.getD_append _ _ _ _ (by omega)]
        obtain ⟨w0, w1⟩ := aw q h
        have e0 := io (P + q) (by omega) (by unfold InnerWr38; omega)
        have e1 := io (Q + q) (by omega) (by unfold InnerWr38; omega)
        exact ⟨by hrd [e0], by hrd [e1]⟩
      · rw [List.getD_append_right _ _ _ _ (by omega), hlen]
        obtain ⟨w0, w1⟩ := iw (q - 2 * S0) (by omega)
        rw [show P + 2 * S0 + (q - 2 * S0) = P + q by omega] at w0
        rw [show Q + 2 * S0 + (q - 2 * S0) = Q + q by omega] at w1
        exact ⟨by hread, by hread⟩
    · refine Only.upd (Only.upd (Only.upd (Only.upd (Only.trans (Only.upd (Only.upd (Only.upd
        (Only.upd (Only.upd (Only.upd (Only.upd o ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_)
        (io.mono fun x hx => ?_)) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_ <;>
        first | omega | (unfold GenWr38; omega) | (unfold InnerWr38 at hx; unfold GenWr38; omega)
    · have h1 := selRunsMono sel rows (show j + 1 ≤ K by omega)
      have h2 : S0 + rsj.length ≤ RT := by rw [hRT, lenRs']; exact h1
      clear_value RT S0 i0 Sa rsj
      have e1 : RT - S0 = (RT - (S0 + rsj.length)) + rsj.length := by omega
      have e2 : K - j = (K - (j + 1)) + 1 := by omega
      rw [e1, e2]
      omega
  · rintro k m' ⟨j, ⟨hj, a0, -, -, a3, a4, -, -, -, -, aw, o⟩, hz, hk⟩
    have ej : j = K := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < K - j) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst ej
    refine ⟨aw, a3, a4, o, ?_⟩
    simp only [Nat.sub_zero] at hk
    rw [z0] at hk
    omega

set_option maxHeartbeats 8000000 in

public theorem gather38L_spec {Y E P Q out T : ℕ} {ord : List ℕ} {ev : List (ℕ × ℕ)} {m : Mem w}
    (hlen : ord.length = T) (hord : ∀ r (h : r < ord.length), ord[r] < T)
    (hYP : Y + 8 ≤ P) (hYQ : Y + 8 ≤ Q) (hYo : Y + 8 ≤ out)
    (hP : P + T ≤ E) (hQ : Q + T ≤ E) (hO : out + T ≤ E) (hEw : E + 2 * T < 2 ^ w)
    (mo : ∀ r (h : r < ord.length), Holds m (out + r) ord[r])
    (mp : ∀ i < T, Holds m (P + i) (ev.getD i (0, 0)).1 ∧ Holds m (Q + i) (ev.getD i (0, 0)).2)
    (y0 : Holds m Y T) (y1 : Holds m (Y + 1) out) (y2 : Holds m (Y + 2) E)
    (y6 : Holds m (Y + 6) P) (y7 : Holds m (Y + 7) Q) :
    MemSpec (gather38 Y) m fun k m' =>
      EvArr m' E (ord.map fun i => ev.getD i (0, 0)) ∧ Only (GathWr38 E Y T) m m' ∧
      k ≤ 71 * T + 3 := by
  unfold gather38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun r m1 => r ≤ T ∧ Holds m1 Y (T - r) ∧ Holds m1 (Y + 1) (out + r) ∧
      Holds m1 (Y + 2) (E + 2 * r) ∧ Holds m1 (Y + 6) P ∧ Holds m1 (Y + 7) Q ∧
      (∀ r' (h : r' < ord.length), r' < r →
        Holds m1 (E + 2 * r') (ev.getD ord[r'] (0, 0)).1 ∧
        Holds m1 (E + 2 * r' + 1) (ev.getD ord[r'] (0, 0)).2) ∧
      Only (GathWr38 E Y T) m m1)
    (fun r => T - r) (fun r => 71 * (T - r)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using y0, by simpa using y1, by simpa using y2, y6, y7,
      fun r' _ h => by omega, Only.refl _ _⟩) ?_
  · rintro r m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro r m1 u ⟨hr, a0, a1, a2, a6, a7, aw, o⟩ hu hz
    have hlt : r < T := by
      by_contra hc
      rw [show T - r = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    have hr' : r < ord.length := by omega
    have ho := hord r hr'
    have bo : Holds m1 (out + r) ord[r] :=
      (o _ (by omega) (by unfold GathWr38; omega)).trans (mo r hr')
    obtain ⟨p0, q0⟩ := mp ord[r] ho
    have bp : Holds m1 (P + ord[r]) (ev.getD ord[r] (0, 0)).1 :=
      (o _ (by omega) (by unfold GathWr38; omega)).trans p0
    have bq : Holds m1 (Q + ord[r]) (ev.getD ord[r] (0, 0)).2 :=
      (o _ (by omega) (by unfold GathWr38; omega)).trans q0
    unfold gatherBody38
    mstep derefWordCell_spec (p := out + r) (off := 0) a1 bo
    mstep order74AddCells_spec (a := ord[r]) (b := P) (by hread) (by hread)
    mstep derefWordCell_spec (p := ord[r] + P) (off := 0)
      (v := BitVec.ofNat w (ev.getD ord[r] (0, 0)).1) (by hread)
      (by rw [show ord[r] + P + 0 = P + ord[r] by omega]; hread)
    mstep storeWordDeref_spec (p := E + 2 * r) (off := 0) (by hread) (by hread)
    mstep order74AddCells_spec (a := ord[r]) (b := Q) (by hread) (by hread)
    mstep derefWordCell_spec (p := ord[r] + Q) (off := 0)
      (v := BitVec.ofNat w (ev.getD ord[r] (0, 0)).2) (by hread)
      (by rw [show ord[r] + Q + 0 = Q + ord[r] by omega]; hread)
    mstep storeWordDeref_spec (p := E + 2 * r) (off := 1) (by hread) (by hread)
    mstep addConstCell_spec (a := out + r) (k := 1) (by hread)
    mstep addConstCell_spec (a := E + 2 * r) (k := 2) (by hread)
    mlast subConstCell_spec (a := T - r) (k := 1) (by hread)
    refine ⟨r + 1, ⟨by omega, ?_, ?_, ?_, by hread, by hread, fun r' h hr1 => ?_, ?_⟩,
      by omega, by omega⟩
    · rw [show T - (r + 1) = T - r - 1 by omega]; hread
    · rw [show out + (r + 1) = out + r + 1 by omega]; hread
    · rw [show E + 2 * (r + 1) = E + 2 * r + 2 by ring]; hread
    · rcases Nat.lt_or_ge r' r with h' | h'
      · obtain ⟨w0, w1⟩ := aw r' h h'
        exact ⟨by hread, by hread⟩
      · obtain rfl : r' = r := by omega
        exact ⟨by hread, by hread⟩
    · oframe [GathWr38] o
  · rintro k m' ⟨r, ⟨hr, a0, -, -, -, -, aw, o⟩, hz, hk⟩
    have er : r = T := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < T - r) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst er
    refine ⟨fun t ht => ?_, o, by simpa using hk⟩
    rw [List.length_map] at ht
    rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
    exact aw t ht (by omega)

public theorem rowListFrame {m m' : Mem w} {W : ℕ → Prop} {b : ℕ}
    {rows : List (List (ℕ × ℕ))} (h : RowList74 m b rows) (o : Only W m m')
    (off : ∀ x, b ≤ x → x < b + rows.length + 1 + 3 * runsBefore rows rows.length → ¬ W x) :
    RowList74 m' b rows := by
  have fit := h.2.1
  refine ⟨h.1, h.2.1, fun i hi => (o _ (by omega) (off _ (by omega) (by omega))).trans
    (h.header hi), fun i hi => rpwFrame (h.row hi) fun a h1 h2 => ?_⟩
  have e := runsBefore_succ (rows := rows) hi
  have mo := runsBefore_mono (rows := rows) (show i + 1 ≤ rows.length by omega)
  exact o a (by omega) (off a (by omega) (by omega))

end Gen

@[expose] public def EvbW38 (B Tc x : ℕ) : Prop :=
  (1024 ≤ x ∧ x < 1064) ∨ x = 1070 ∨ (B ≤ x ∧ x < B + 9 * Tc + 6)

@[expose] public def evSetC38 : Stmt :=
  .seq (copyWordCell 1064 1024) (.seq (copyWordCell 1065 1025) (.seq (copyWordCell 1066 1026)
  (.seq (storeConstCell 0 1027) (.seq (storeConstCell 0 1028) (.seq (copyWordCell 1067 1029)
  (.seq (storeConstCell 3 1036) (.seq (wordOpCells .add 1037 1065 1064)
  (.seq (addConstCell 1037 1037 1) (.seq (storeConstCell 0 1041) (.seq (copyWordCell 1067 1042)
  (.seq (copyWordCell 1067 1043) (.seq (copyWordCell 1069 1044)
  (.seq (wordOpCells .add 1045 1067 1068) (.seq (addConstCell 1045 1045 1)
  (.seq (wordOpCells .add 1046 1045 1068) (.seq (addConstCell 1046 1046 3)
  (.seq (wordOpCells .add 1047 1046 1068) (.seq (addConstCell 1047 1047 2)
  (.seq (wordOpCells .add 1030 1047 1068) (.seq (wordOpCells .add 1030 1030 1068)
  (.seq (wordOpCells .add 1030 1030 1068) (.seq (wordOpCells .add 1070 1030 1068)
  (.seq (copyWordCell 1047 1057) (.seq (copyWordCell 1070 1058) (.seq (copyWordCell 1067 1062)
  (copyWordCell 1030 1063))))))))))))))))))))))))))

@[expose] public def evBuildC38 : Stmt :=
  .seq evSetC38 (.seq (genLoop38 1024) (.seq (copyWordCell 1028 1040)
    (.seq (order74SortProgram 1040) (.seq (copyWordCell 1028 1056) (gather38 1056)))))

public theorem evBuildC38_realFree : evBuildC38.RealFree = true := rfl

section Build
variable {w : ℕ}

set_option maxHeartbeats 8000000 in

public theorem evSetC38_spec {k b F B Tc R : ℕ} {m : Mem w} (hw : 1071 < 2 ^ w)
    (p0 : Holds m 1064 k) (p1 : Holds m 1065 b) (p2 : Holds m 1066 F) (p3 : Holds m 1067 B)
    (p4 : Holds m 1068 Tc) (p5 : Holds m 1069 R) :
    MemSpec evSetC38 m fun c m' =>
      Holds m' 1024 k ∧ Holds m' 1025 b ∧ Holds m' 1026 F ∧ Holds m' 1027 0 ∧
      Holds m' 1028 0 ∧ Holds m' 1029 B ∧ Holds m' 1030 (B + 6 * Tc + 6) ∧ Holds m' 1036 3 ∧
      Holds m' 1037 (b + k + 1) ∧ Holds m' 1041 0 ∧ Holds m' 1042 B ∧ Holds m' 1043 B ∧
      Holds m' 1044 R ∧ Holds m' 1045 (B + Tc + 1) ∧ Holds m' 1046 (B + 2 * Tc + 4) ∧
      Holds m' 1047 (B + 3 * Tc + 6) ∧ Holds m' 1057 (B + 3 * Tc + 6) ∧
      Holds m' 1058 (B + 7 * Tc + 6) ∧ Holds m' 1062 B ∧ Holds m' 1063 (B + 6 * Tc + 6) ∧
      Holds m' 1070 (B + 7 * Tc + 6) ∧ Only (EvbW38 B Tc) m m' ∧ c ≤ 136 := by
  unfold evSetC38
  mstep copyWordCell_spec p0
  mstep copyWordCell_spec (show Holds _ 1065 b by hread)
  mstep copyWordCell_spec (show Holds _ 1066 F by hread)
  mstep storeConstCell_spec (k := 0) (dst := 1027)
  mstep storeConstCell_spec (k := 0) (dst := 1028)
  mstep copyWordCell_spec (show Holds _ 1067 B by hread)
  mstep storeConstCell_spec (k := 3) (dst := 1036)
  mstep add38 (a := b) (b := k) (v := b + k) (by hread) (by hread) rfl
  mstep addConstCell_spec (a := b + k) (k := 1) (by hread)
  mstep storeConstCell_spec (k := 0) (dst := 1041)
  mstep copyWordCell_spec (show Holds _ 1067 B by hread)
  mstep copyWordCell_spec (show Holds _ 1067 B by hread)
  mstep copyWordCell_spec (show Holds _ 1069 R by hread)
  mstep add38 (a := B) (b := Tc) (v := B + Tc) (by hread) (by hread) rfl
  mstep addConstCell_spec (a := B + Tc) (k := 1) (by hread)
  mstep add38 (a := B + Tc + 1) (b := Tc) (v := B + Tc + 1 + Tc) (by hread) (by hread) rfl
  mstep addConstCell_spec (a := B + Tc + 1 + Tc) (k := 3) (by hread)
  mstep add38 (a := B + Tc + 1 + Tc + 3) (b := Tc) (v := B + Tc + 1 + Tc + 3 + Tc) (by hread)
    (by hread) rfl
  mstep addConstCell_spec (a := B + Tc + 1 + Tc + 3 + Tc) (k := 2) (by hread)
  mstep add38 (a := B + Tc + 1 + Tc + 3 + Tc + 2) (b := Tc) (v := B + 4 * Tc + 6) (by hread)
    (by hread) (by ring)
  mstep add38 (a := B + 4 * Tc + 6) (b := Tc) (v := B + 5 * Tc + 6) (by hread) (by hread)
    (by ring)
  mstep add38 (a := B + 5 * Tc + 6) (b := Tc) (v := B + 6 * Tc + 6) (by hread) (by hread)
    (by ring)
  mstep add38 (a := B + 6 * Tc + 6) (b := Tc) (v := B + 7 * Tc + 6) (by hread) (by hread)
    (by ring)
  mstep copyWordCell_spec (show Holds _ 1047 (B + Tc + 1 + Tc + 3 + Tc + 2) by hread)
  mstep copyWordCell_spec (show Holds _ 1070 (B + 7 * Tc + 6) by hread)
  mstep copyWordCell_spec (show Holds _ 1067 B by hread)
  mlast copyWordCell_spec (show Holds _ 1030 (B + 6 * Tc + 6) by hread)
  have e1 : B + Tc + 1 + Tc + 3 = B + 2 * Tc + 4 := by ring
  have e2 : B + Tc + 1 + Tc + 3 + Tc + 2 = B + 3 * Tc + 6 := by ring
  refine ⟨by hread, by hread, by hread, by hread, by hread, by hread, by hread, by hread,
    by hread, by hread, by hread, by hread, by hread, by hread, by rw [← e1]; hread,
    by rw [← e2]; hread, by rw [← e2]; hread, by hread, by hread, by hread, by hread,
    by oframe [EvbW38] (Only.refl _ m), by omega⟩

set_option maxHeartbeats 32000000 in

public theorem evBuildC38_spec {b F B Tc R N : ℕ} {rows : List (List (ℕ × ℕ))} {sel : ℕ → ℕ}
    {m : Mem w} (hb : 1071 ≤ b) (hF : 1071 ≤ F) (hB : 1071 ≤ B)
    (hRL : b + rows.length + 1 + 3 * runsBefore rows rows.length ≤ B)
    (hFB : F + rows.length ≤ B) (hfit : B + 9 * Tc + 6 < 2 ^ w)
    (rl : RowList74 m b rows) (hs : ∀ j < rows.length, sel j ≤ 1 ∧ Holds m (F + j) (sel j))
    (hc : ∀ r ∈ rows, CanonicalRuns r) (hN : ∀ r ∈ rows, ∀ x ∈ r, x.2 ≤ N)
    (hT : 2 * selRuns38 sel rows rows.length ≤ Tc)
    (hR : (N + 1) * (2 * selRuns38 sel rows rows.length) ≤ 2 ^ R) (hRw : R ≤ w)
    (p0 : Holds m 1064 rows.length) (p1 : Holds m 1065 b) (p2 : Holds m 1066 F)
    (p3 : Holds m 1067 B) (p4 : Holds m 1068 Tc) (p5 : Holds m 1069 R) :
    MemSpec evBuildC38 m fun k m' =>
      EvArr m' (B + 7 * Tc + 6) (evOfRuns38 (selPre38 sel rows rows.length)) ∧
      (evOfRuns38 (selPre38 sel rows rows.length)).length =
        2 * selRuns38 sel rows rows.length ∧
      Holds m' 1070 (B + 7 * Tc + 6) ∧ Holds m' 1027 (selPre38 sel rows rows.length).length ∧
      Holds m' 1028 (2 * selRuns38 sel rows rows.length) ∧
      Only (EvbW38 B Tc) m m' ∧
      k ≤ 81 * rows.length + 77 * selRuns38 sel rows rows.length +
        (20 * (2 * selRuns38 sel rows rows.length) + 23) * R +
        257 * (2 * selRuns38 sel rows rows.length) + 191 := by
  set T := 2 * selRuns38 sel rows rows.length with hTd
  set ev := rawEv38 (selPre38 sel rows rows.length) with hev
  have evlen : ev.length = T := by rw [hev, rawEv38_length]; rfl
  have hw : 1071 < 2 ^ w := by omega
  have hcs : ∀ r ∈ selPre38 sel rows rows.length, CanonicalRuns r := fun r hr => by
    rcases selPreMem hr with h | rfl
    · exact hc r h
    · exact ⟨by simp, List.Pairwise.nil⟩
  have hpos : ∀ i < T, (ev.getD i (0, 0)).1 ≤ N := by
    intro i hi
    have hiv : i < ev.length := by rw [evlen]; exact hi
    rw [List.getD_eq_getElem _ _ hiv]
    obtain ⟨-, x, hx, hx'⟩ := mem_rawEv38 (List.getElem_mem hiv)
    have hm : (selPre38 sel rows rows.length).getD ev[i].2 [] ∈ selPre38 sel rows rows.length ∨
        (selPre38 sel rows rows.length).getD ev[i].2 [] = [] := by
      rcases Nat.lt_or_ge ev[i].2 (selPre38 sel rows rows.length).length with h | h
      · rw [List.getD_eq_getElem _ _ h]; exact Or.inl (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ h]; exact Or.inr rfl
    rcases hm with hm | hm
    · rcases selPreMem hm with h | h
      · have := hN _ h x hx
        have := (hc _ h).1 x hx
        omega
      · rw [h] at hx; simp at hx
    · rw [hm] at hx; simp at hx
  unfold evBuildC38

  refine MemSpec.bind (evSetC38_spec hw p0 p1 p2 p3 p4 p5) ?_
  rintro c0 m0 ⟨x0, x1, x2, x3, x4, x5, x6, x12, x13, c1, c2, c3, c4, c5, c6, c7, y1, y2, y6, y7,
    e70, o0, k0⟩
  have rl0 : RowList74 m0 b rows := rowListFrame rl o0 fun x h1 h2 hw' => by
    unfold EvbW38 at hw'; omega
  have hs0 : ∀ j < rows.length, sel j ≤ 1 ∧ Holds m0 (F + j) (sel j) := fun j hj =>
    ⟨(hs j hj).1, (o0 _ (by omega) (by unfold EvbW38; omega)).trans (hs j hj).2⟩

  refine MemSpec.bind (genLoop38L_spec (X := 1024) (P := B) (Q := B + 6 * Tc + 6) (Tc := Tc)
    (by omega) (by omega) hRL hFB (by omega) (by omega) hT rl0 hs0 x0 x1 x2 x3 x4 x5 x6 x12 x13) ?_
  rintro k1 m1 ⟨gw, g3, g4, go, gk⟩
  have kp (a v : ℕ) (h : Holds m0 a v) (h1 : a < 2 ^ w) (h2 : ¬ GenWr38 B (B + 6 * Tc + 6) 1024 Tc a) :
      Holds m1 a v := (go a h1 h2).trans h
  have c1' := kp _ _ c1 (by omega) (by unfold GenWr38; omega)
  have c2' := kp _ _ c2 (by omega) (by unfold GenWr38; omega)
  have c3' := kp _ _ c3 (by omega) (by unfold GenWr38; omega)
  have c4' := kp _ _ c4 (by omega) (by unfold GenWr38; omega)
  have c5' := kp _ _ c5 (by omega) (by unfold GenWr38; omega)
  have c6' := kp _ _ c6 (by omega) (by unfold GenWr38; omega)
  have c7' := kp _ _ c7 (by omega) (by unfold GenWr38; omega)
  have y1' := kp _ _ y1 (by omega) (by unfold GenWr38; omega)
  have y2' := kp _ _ y2 (by omega) (by unfold GenWr38; omega)
  have y6' := kp _ _ y6 (by omega) (by unfold GenWr38; omega)
  have y7' := kp _ _ y7 (by omega) (by unfold GenWr38; omega)
  have e70' := kp _ _ e70 (by omega) (by unfold GenWr38; omega)

  mstep copyWordCell_spec (src := 1028) (dst := 1040) g4
  refine MemSpec.bind (order74Sort_spec (C := 1040) (k := T) (s := 0) (A := B) (B := B) (R := R)
    (a := B + Tc + 1) (b := B + 2 * Tc + 4) (out := B + 3 * Tc + 6)
    (hi := fun i => (ev.getD i (0, 0)).1) (lo := fun i => (ev.getD i (0, 0)).1) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hRw (keysFit38 hpos hR)
    (by hread) (by hread) (by hread) (by hread) (by hread) (by hread) (by hread) (by hread)
    (fun i hi => by have := (gw i (by omega)).1; hread)
    (fun i hi => by have := (gw i (by omega)).1; hread)) ?_
  rintro k2 m2 ⟨ord, hst, hout, same, frame, k2le⟩
  have fr (i : ℕ) (h1 : i < 2 ^ w) (h2 : 1040 + 14 ≤ i) (h3 : i < B + Tc + 1 - 1 ∨ B + 2 * Tc + 4 + T + 2 ≤ i)
      (h4 : i < B + 3 * Tc + 6 ∨ B + 3 * Tc + 6 + 3 * T ≤ i) := frame i h1 h2 h3 h4
  have m24 : Holds m2 1028 T := (same 1028 (by omega) (by omega) (by omega)).trans (by hread)
  have m27 : Holds m2 1027 (selPre38 sel rows rows.length).length :=
    (same 1027 (by omega) (by omega) (by omega)).trans (by hread)
  have kp2 (a v : ℕ) (h : Holds (cellUpdate m1 1040 (.word (BitVec.ofNat w T))) a v)
      (h1 : a < 2 ^ w) (h2 : 1054 ≤ a) (h3 : a < B) : Holds m2 a v :=
    (fr a h1 h2 (by omega) (by omega)).trans h
  have y1'' : Holds m2 1057 (B + 3 * Tc + 6) := kp2 _ _ (by hread) (by omega) (by omega) (by omega)
  have y2'' : Holds m2 1058 (B + 7 * Tc + 6) := kp2 _ _ (by hread) (by omega) (by omega) (by omega)
  have y6'' : Holds m2 1062 B := kp2 _ _ (by hread) (by omega) (by omega) (by omega)
  have y7'' : Holds m2 1063 (B + 6 * Tc + 6) := kp2 _ _ (by hread) (by omega) (by omega) (by omega)

  mstep copyWordCell_spec (src := 1028) (dst := 1056) m24
  have olen : ord.length = T := hst.length
  refine MemSpec.mono (gather38L_spec (Y := 1056) (E := B + 7 * Tc + 6) (P := B)
    (Q := B + 6 * Tc + 6) (out := B + 3 * Tc + 6) (T := T) (ord := ord) (ev := ev) olen
    (fun r h => List.mem_range.1 (hst.1.mem_iff.1 (List.getElem_mem h))) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun r h => by have := (hout r h).1; hread)
    (fun i hi => ⟨by
        have := (fr (B + i) (by omega) (by omega) (by omega) (by omega)).trans
          (show Holds _ (B + i) _ by have := (gw i hi).1; hread)
        hread,
      by
        have := (fr (B + 6 * Tc + 6 + i) (by omega) (by omega) (by omega) (by omega)).trans
          (show Holds _ (B + 6 * Tc + 6 + i) _ by have := (gw i hi).2; hread)
        hread⟩)
    (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro k3 m3 ⟨ea, ga, gk3⟩
  have key : IsStableOrder (fun i => (ev.getD i (0, 0)).1) ev.length ord := by
    rw [evlen]
    have e : (fun i => (fun i => (ev.getD i (0, 0)).1) i * 0 + (fun i => (ev.getD i (0, 0)).1) i) =
        fun i => (ev.getD i (0, 0)).1 := by funext i; simp
    rw [← e]; exact hst
  rw [hev, stable_eq_evOfRuns38 hcs (by rw [← hev]; exact key)] at ea
  have g70 : Holds m2 1070 (B + 7 * Tc + 6) := kp2 _ _ (by hread) (by omega) (by omega) (by omega)
  refine ⟨ea, by rw [evOfRuns38_length]; rfl,
    (ga _ (by omega) (by unfold GathWr38; omega)).trans (by hread),
    (ga _ (by omega) (by unfold GathWr38; omega)).trans (by hread),
    (ga _ (by omega) (by unfold GathWr38; omega)).trans (by hread), ?_, by omega⟩
  intro i fi ni
  unfold EvbW38 at ni
  have g3' := ga i fi (by unfold GathWr38; omega)
  rw [g3']
  simp (disch := omega) only [cellUpdate_other]
  rcases (show i < 1024 ∨ 1064 ≤ i by omega) with h | h
  · rw [same i fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    rw [go i fi (by unfold GenWr38; omega)]
    exact o0 i fi (by unfold EvbW38; omega)
  · rw [fr i fi (by omega) (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    rw [go i fi (by unfold GenWr38; omega)]
    exact o0 i fi (by unfold EvbW38; omega)

end Build

@[expose] public def midPar38 : Stmt :=
  .seq (addConstCell 1072 227 16) (.seq (addConstCell 1073 193 1)
  (.seq (bumpCell 1064 1072 1073 8) (.seq (order74OpCells .add 1064 1064 178)
  (.seq (derefWordCell 1064 0 1064) (.seq (copyWordCell 238 1065) (.seq (subCells 1066 502 120)
  (.seq (wordOpCells .add 1067 504 120) (.seq (wordOpCells .mul 1068 120 120)
  (.seq (wordOpCells .add 1068 1068 120) (.seq (wordOpCells .add 1069 496 496)
  (wordOpCells .add 1069 1069 496)))))))))))

@[expose] public def mid38 : Stmt :=
  .seq midPar38 (.seq evBuildC38 (.seq (copyWordCell 1070 498) (.seq (copyWordCell 1028 499)
  (.seq (copyWordCell 1027 505) (.seq (wordOpCells .add 1067 1070 1068)
  (.seq (wordOpCells .add 1067 1067 1068) (.seq (copyWordCell 239 1065)
  (.seq evBuildC38 (.seq (copyWordCell 1070 500) (copyWordCell 1028 501))))))))))

public theorem mid38_realFree : mid38.RealFree = true := rfl

@[expose] public def MidW38 (n a : ℕ) : Prop :=
  a = 498 ∨ a = 499 ∨ a = 500 ∨ a = 501 ∨ a = 505 ∨ (1024 ≤ a ∧ a < 1074) ∨
    (wsBase38 n + 4 * n ≤ a ∧ a < 39 * seg n)

section Mid
variable {n : ℕ}

public theorem midW38_head {a : ℕ} (h : MidW38 n a) : HeadW38 n a := by
  obtain ⟨-, e38, e39, -, s256⟩ := seg38_facts n
  have sb := seg_big38 n
  unfold MidW38 at h; unfold HeadW38 InWs38 wsBase38
  rw [e38, e39]
  unfold wsBase38 at h
  rw [e38] at h
  omega

public theorem runsTot_le38 {rows : List (List (ℕ × ℕ))} {N : ℕ}
    (hc : ∀ r ∈ rows, CanonicalRuns r) (hN : ∀ r ∈ rows, ∀ x ∈ r, x.2 ≤ N) (hNn : N ≤ n)
    (hk : rows.length ≤ n) : runsBefore rows rows.length ≤ n * n := by
  rw [runsBefore_length]
  have each : ∀ x ∈ rows.map List.length, x ≤ n := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have := canonicalRuns_length_le (hc r hr) (hN r hr)
    omega
  have := List.sum_le_length_nsmul _ _ each
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ hk)

set_option maxHeartbeats 8000000 in

public theorem midPar38_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {p : Fin L.count}
    (c178 : Holds m 178 p) (h120 : Holds m 120 n) (h496 : Holds m 496 (nsH38 n))
    (h502 : Holds m 502 (wsBase38 n + n)) (h504 : Holds m 504 (wsBase38 n + 3 * n)) :
    MemSpec midPar38 m fun c m' =>
      Holds m' 1064 (L.piece p).card ∧ Holds m' 1065 (slotBase74 n 1) ∧
      Holds m' 1066 (wsBase38 n) ∧ Holds m' 1067 (wsBase38 n + 4 * n) ∧
      Holds m' 1068 (n * n + n) ∧ Holds m' 1069 (3 * nsH38 n) ∧
      Only (fun a => 1064 ≤ a ∧ a < 1074) m m' ∧ c ≤ 100 := by
  obtain ⟨-, e38, e39, w39, s256⟩ := seg38_facts n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have hbig := word_big n
  have sb := seg_big38 n
  obtain ⟨cN, bN, gN⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have r8 := st.pSize p
  have ws1 : wsBase38 n = 38 * seg n := by unfold wsBase38; rw [e38]
  have a8 : regionBase n .staticData + 16 + 8 * (n + 1) + (p : ℕ) + 0 =
      regionBase n .staticData + stVec n 8 + p := by rw [sv]; ring
  rw [← a8] at r8
  have nn : n * (n + 1) ≤ n * n + 4 * n + 4 := by nlinarith
  unfold midPar38
  mstep addConstCell_spec (a := regionBase n .staticData) (k := 16) (by hread)
  mstep addConstCell_spec (a := n) (k := 1) (by hread)
  mstep bumpCell_spec (mult := 8) (a := regionBase n .staticData + 16) (b := n + 1) (by hread)
    (by hread)
  mstep order74AddCells_spec (a := regionBase n .staticData + 16 + 8 * (n + 1)) (b := p)
    (by hread) (by hread)
  mstep derefWordCell_spec (off := 0) (p := regionBase n .staticData + 16 + 8 * (n + 1) + p)
    (v := BitVec.ofNat _ (L.piece p).card) (by hread) (by hread)
  mstep copyWordCell_spec (src := 238) (dst := 1065) (by hread)
  mstep subCells_spec (a := wsBase38 n + n) (b := n) (by hread) (by hread)
  mstep add38 (a := wsBase38 n + 3 * n) (b := n) (v := wsBase38 n + 4 * n) (by hread) (by hread)
    (by ring)
  mstep mul38 (a := n) (b := n) (v := n * n) (by hread) (by hread) rfl
  mstep add38 (a := n * n) (b := n) (v := n * n + n) (by hread) (by hread) rfl
  mstep add38 (a := nsH38 n) (b := nsH38 n) (v := nsH38 n + nsH38 n) (by hread) (by hread) rfl
  mlast add38 (a := nsH38 n + nsH38 n) (b := nsH38 n) (v := 3 * nsH38 n) (by hread) (by hread)
    (by ring)
  refine ⟨by hread, by hread, by hread, by hread, by hread, by hread,
    by oframe [Nat.lt] (Only.refl _ m), by omega⟩

public theorem midCost38 {ℓ n K LA LB cP kA kB : ℕ} (hK : K ≤ n) (hP : cP ≤ 100)
    (hA : kA ≤ 81 * K + 77 * LA + (20 * (2 * LA) + 23) * (3 * ℓ) + 257 * (2 * LA) + 191)
    (hB : kB ≤ 81 * K + 77 * LB + (20 * (2 * LB) + 23) * (3 * ℓ) + 257 * (2 * LB) + 191) :
    cP + kA + kB + 38 ≤ 2000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB) := by
  have E1 : ℓ + 1 ≤ (ℓ + 1) ^ 2 := by nlinarith
  have hX : ℓ * (LA + LB) ≤ (ℓ + 1) ^ 2 * (1 + n + LA + LB) := Nat.mul_le_mul (by omega) (by omega)
  have X1 : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 2 * (1 + n + LA + LB) := Nat.le_mul_of_pos_right _ (by omega)
  have X2 : 1 + n + LA + LB ≤ (ℓ + 1) ^ 2 * (1 + n + LA + LB) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have eA : (20 * (2 * LA) + 23) * (3 * ℓ) = 120 * (ℓ * LA) + 69 * ℓ := by ring
  have eB : (20 * (2 * LB) + 23) * (3 * ℓ) = 120 * (ℓ * LB) + 69 * ℓ := by ring
  have eX : ℓ * (LA + LB) = ℓ * LA + ℓ * LB := by ring
  have b : 2000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB) = 2000 * ((ℓ + 1) ^ 2 * (1 + n + LA + LB)) := by
    ring
  rw [eA] at hA; rw [eB] at hB; rw [b]; rw [eX] at hX
  generalize (ℓ + 1) ^ 2 * (1 + n + LA + LB) = X at *
  generalize (ℓ + 1) ^ 2 = E at *
  generalize ℓ * LA = a at *
  generalize ℓ * LB = c at *
  omega

end Mid

set_option maxHeartbeats 64000000 in

public theorem mid38_spec : DenseMidSpec38 (fun _ => mid38) 2000 := by
  intro Ready bfs T hbfs n ctx L padS u j t p crow rowB g F m₀ m pre ho
  obtain ⟨b1, w1, ca, h181, h120, h121, h122, h496, h497, h502, h503, h504, oA, oB, oU, fl⟩ := ho
  show MemSpec mid38 m _
  have hn := ca.n32
  have st := b1.cur.keep.static
  have hv := st.valid
  obtain ⟨-, e38, e39, w39, s256⟩ := seg38_facts n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have sb := seg_big38 n
  have SL := ty33_slots n
  have ws1 : wsBase38 n = 38 * seg n := by unfold wsBase38; rw [e38]
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have hPn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hGn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have kA : (L.pieceRows74 p crow).length = (L.piece p).card := L.pieceRows74_length p crow
  have kB : (L.pieceRows74 p rowB).length = (L.piece p).card := L.pieceRows74_length p rowB
  have brA : selPre38 (selG38 L p g) (L.pieceRows74 p crow) (L.pieceRows74 p crow).length =
      grpSrc38 L p g crow := by rw [kA]; exact selPre38_grpSrc38 hv crow
  have brB : selPre38 (selG38 L p g) (L.pieceRows74 p rowB) (L.pieceRows74 p rowB).length =
      grpSrc38 L p g rowB := by rw [kB]; exact selPre38_grpSrc38 hv rowB
  have evA := evA38_spec ctx hn g pre.src
  have evB := evB38_spec ctx hn g pre.src
  have lenA := evLen_le38 (g := g) pre.src.1
  have lenB := evLen_le38 (g := g) pre.src.2
  have nn : n * (n + 1) = n * n + n := by ring
  have canA : ∀ r ∈ L.pieceRows74 p crow, CanonicalRuns r := fun r hr => by
    obtain ⟨v, hv', rfl⟩ := (mem_pieceRows74_iff hv p crow).1 hr; exact (b1.canon1 v hv').1
  have NA : ∀ r ∈ L.pieceRows74 p crow, ∀ x ∈ r, x.2 ≤ (pieceGround74 ctx L p).card :=
    fun r hr => by
      obtain ⟨v, hv', rfl⟩ := (mem_pieceRows74_iff hv p crow).1 hr; exact (b1.canon1 v hv').2
  have canB : ∀ r ∈ L.pieceRows74 p rowB, CanonicalRuns r := fun r hr => by
    obtain ⟨v, hv', rfl⟩ := (mem_pieceRows74_iff hv p rowB).1 hr; exact (b1.canon2 v hv').1
  have NB : ∀ r ∈ L.pieceRows74 p rowB, ∀ x ∈ r, x.2 ≤ (pieceGround74 ctx L p).card :=
    fun r hr => by
      obtain ⟨v, hv', rfl⟩ := (mem_pieceRows74_iff hv p rowB).1 hr; exact (b1.canon2 v hv').2
  have rbA := runsTot_le38 canA NA hGn (by rw [kA]; exact hPn)
  have rbB := runsTot_le38 canB NB hGn (by rw [kB]; exact hPn)
  have selA : 2 * selRuns38 (selG38 L p g) (L.pieceRows74 p crow) (L.pieceRows74 p crow).length =
      (evOfRuns38 (grpSrc38 L p g crow)).length := by rw [← brA, evOfRuns38_length]; rfl
  have selB : 2 * selRuns38 (selG38 L p g) (L.pieceRows74 p rowB) (L.pieceRows74 p rowB).length =
      (evOfRuns38 (grpSrc38 L p g rowB)).length := by rw [← brB, evOfRuns38_length]; rfl
  have hw3 : 3 * nsH38 n ≤ wordWidth 96 n := by
    obtain ⟨-, -, -, -, ew, -⟩ := zz38_facts hn; rw [ew]; unfold nsH38; omega
  have hsel : ∀ d, selG38 L p g d ≤ 1 := selG38_le L p g

  unfold mid38
  refine MemSpec.bind (midPar38_spec st b1.c178 h120 h496 h502 h504) ?_
  rintro c1 m1 ⟨p0, p1, p2, p3, p4, p5, o1, k1⟩

  have rlA : RowList74 m1 (slotBase74 n 1) (L.pieceRows74 p crow) :=
    rowListFrame b1.l1 o1 fun x h1 h2 hw => by rw [SL.1] at h1 h2; omega
  refine MemSpec.bind (evBuildC38_spec (b := slotBase74 n 1) (F := wsBase38 n)
    (B := wsBase38 n + 4 * n) (Tc := n * n + n) (R := 3 * nsH38 n)
    (N := (pieceGround74 ctx L p).card) (rows := L.pieceRows74 p crow) (sel := selG38 L p g)
    (by rw [SL.1]; omega) (by omega) (by omega) (by rw [SL.1]; omega) (by omega) (by omega) rlA
    (fun j hj => ⟨hsel j, (o1 _ (by omega) (by omega)).trans (fl j (by omega))⟩) canA NA
    (by omega) (by rw [selA]; exact evKeys38_fit (g := g) pre.src.1) hw3 (by rw [kA]; exact p0)
    p1 p2 p3 p4 p5) ?_
  rintro kA' m2 ⟨eaA, -, e70A, e27A, e28A, oA', kAc⟩
  rw [brA] at eaA e27A
  rw [selA] at e28A
  simp only [grpSrc38, List.length_map] at e27A
  have o02 : Only (MidW38 n) m m2 :=
    (o1.mono fun a ha => by unfold MidW38; omega).trans
      (oA'.mono fun a ha => by unfold EvbW38 at ha; unfold MidW38; omega)
  have kp (a v : ℕ) (h : Holds m1 a v) (h1 : a < 2 ^ wordWidth 96 n)
      (h2 : ¬ EvbW38 (wsBase38 n + 4 * n) (n * n + n) a) : Holds m2 a v := (oA' a h1 h2).trans h
  have p0' := kp _ _ p0 (by omega) (by unfold EvbW38; omega)
  have p2' := kp _ _ p2 (by omega) (by unfold EvbW38; omega)
  have p4' := kp _ _ p4 (by omega) (by unfold EvbW38; omega)
  have p5' := kp _ _ p5 (by omega) (by unfold EvbW38; omega)
  have d239' : Holds m2 239 (slotBase74 n 2) :=
    kp _ _ ((o1 _ (by omega) (by omega)).trans d239) (by omega) (by unfold EvbW38; omega)

  mstep copyWordCell_spec (src := 1070) (dst := 498) e70A
  mstep copyWordCell_spec (src := 1028) (dst := 499)
    (show Holds _ 1028 (evOfRuns38 (grpSrc38 L p g crow)).length by hread)
  mstep copyWordCell_spec (src := 1027) (dst := 505)
    (show Holds _ 1027 (groupRows L p g).length by hread)
  mstep add38 (a := wsBase38 n + 4 * n + 7 * (n * n + n) + 6) (b := n * n + n)
    (v := wsBase38 n + 4 * n + 7 * (n * n + n) + 6 + (n * n + n)) (by hread) (by hread) rfl
  mstep add38 (a := wsBase38 n + 4 * n + 7 * (n * n + n) + 6 + (n * n + n)) (b := n * n + n)
    (v := wsBase38 n + 4 * n + 9 * (n * n + n) + 6) (by hread) (by hread) (by ring)
  mstep copyWordCell_spec (src := 239) (dst := 1065) (show Holds _ 239 (slotBase74 n 2) by hread)

  refine MemSpec.bind (evBuildC38_spec (b := slotBase74 n 2) (F := wsBase38 n)
    (B := wsBase38 n + 4 * n + 9 * (n * n + n) + 6) (Tc := n * n + n) (R := 3 * nsH38 n)
    (N := (pieceGround74 ctx L p).card) (rows := L.pieceRows74 p rowB) (sel := selG38 L p g)
    (by rw [SL.2.1]; omega) (by omega) (by omega) (by rw [SL.2.1]; omega) (by omega) (by omega)
    (rowListFrame (W := MidW38 n) b1.l2 (by oframe [MidW38] o02) fun x h1 h2 hw => by
      rw [SL.2.1] at h1 h2; unfold MidW38 at hw; omega)
    (fun j hj => ⟨hsel j, by
      have := (o02 _ (by omega) (by unfold MidW38; omega)).trans (fl j (by omega)); hread⟩)
    canB NB (by omega) (by rw [selB]; exact evKeys38_fit (g := g) pre.src.2) hw3
    (by rw [kB]; hread) (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  rintro kB' m3 ⟨eaB, -, e70B, -, e28B, oB', kBc⟩
  rw [brB] at eaB
  rw [selB] at e28B
  mstep copyWordCell_spec (src := 1070) (dst := 500) e70B
  mlast copyWordCell_spec (src := 1028) (dst := 501)
    (show Holds _ 1028 (evOfRuns38 (grpSrc38 L p g rowB)).length by hread)

  have o2m : Only (fun a => a = 498 ∨ a = 499 ∨ a = 505 ∨ a = 1067 ∨ a = 1065 ∨ a = 500 ∨
      a = 501 ∨ EvbW38 (wsBase38 n + 4 * n + 9 * (n * n + n) + 6) (n * n + n) a) m2
      (cellUpdate (cellUpdate m3 500 (.word (BitVec.ofNat _ (wsBase38 n + 4 * n +
        9 * (n * n + n) + 6 + 7 * (n * n + n) + 6)))) 501
        (.word (BitVec.ofNat _ (evOfRuns38 (grpSrc38 L p g rowB)).length))) := by
    refine Only.trans (Only.trans ?_ (oB'.mono fun a ha => ?_)) ?_
    · oframe [EvbW38] (Only.refl _ m2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha))))))
    · oframe [EvbW38] (Only.refl _ m3)
  have Ft : Only (MidW38 n) m _ := o02.trans (o2m.mono fun a ha => by
    unfold EvbW38 at ha; unfold MidW38; omega)
  have hsub : ∀ a, MidW38 n a → DuW38 n a := fun a ha => (headW38_sub (t := 0) (g := 0)
    (midW38_head ha)).1
  have kq (a v : ℕ) (h : Holds m3 a v) (h1 : a ≠ 500 ∧ a ≠ 501) (h2 : a < 2 ^ wordWidth 96 n) :
      Holds (cellUpdate (cellUpdate m3 500 (.word (BitVec.ofNat _ (wsBase38 n + 4 * n +
        9 * (n * n + n) + 6 + 7 * (n * n + n) + 6)))) 501
        (.word (BitVec.ofNat _ (evOfRuns38 (grpSrc38 L p g rowB)).length))) a v := by hread
  have kr (a v : ℕ) (h : Holds (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate
      (cellUpdate m2 498 (.word (BitVec.ofNat _ (wsBase38 n + 4 * n + 7 * (n * n + n) + 6))))
      499 (.word (BitVec.ofNat _ (evOfRuns38 (grpSrc38 L p g crow)).length))) 505
      (.word (BitVec.ofNat _ (groupRows L p g).length))) 1067
      (.word (BitVec.ofNat _ (wsBase38 n + 4 * n + 7 * (n * n + n) + 6 + (n * n + n))))) 1067
      (.word (BitVec.ofNat _ (wsBase38 n + 4 * n + 9 * (n * n + n) + 6)))) 1065
      (.word (BitVec.ofNat _ (slotBase74 n 2)))) a v) (h1 : a < 1024)
      (h2 : a < 2 ^ wordWidth 96 n) : Holds m3 a v :=
    (oB' a h2 (by unfold EvbW38; omega)).trans h
  have lOA : (prepReq38 ctx L u j t p g crow rowB).ordA.length = (pieceGround74 ctx L p).card :=
    tgtRanks38_length _ _ _
  have lOB : (prepReq38 ctx L u j t p g crow rowB).ordB.length = (pieceGround74 ctx L p).card :=
    tgtRanks38_length _ _ _
  have lOU : (prepReq38 ctx L u j t p g crow rowB).ordU.length = (pieceGround74 ctx L p).card :=
    List.length_range
  refine ⟨wsBase38 n + 4 * n + 7 * (n * n + n) + 6,
    wsBase38 n + 4 * n + 9 * (n * n + n) + 6 + 7 * (n * n + n) + 6, ⟨?_, pre.src, ?_, pre.hg,
    pre.own, batchWords36_frame38 w1 Ft hsub,
    cacheFamilyOK38_frame_ns ca Ft fun a ha => (headW38_sub (t := t) (g := g) (midW38_head ha)).2.2,
    pre.calls, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, Ft.mono fun a ha => midW38_head ha, ?_⟩
  · exact batchPre37_frame38 hbfs b1 Ft hsub
  · exact holds_frame Ft h181 (by omega) (by unfold MidW38; omega)
  · exact holds_frame Ft h120 (by omega) (by unfold MidW38; omega)
  · exact holds_frame Ft h121 (by omega) (by unfold MidW38; omega)
  · exact holds_frame Ft h122 (by omega) (by unfold MidW38; omega)
  · exact holds_frame Ft h496 (by omega) (by unfold MidW38; omega)
  · exact holds_frame Ft h497 (by omega) (by unfold MidW38; omega)
  · exact kq _ _ (kr _ _ (by hread) (by omega) (by omega)) (by omega) (by omega)
  · exact kq _ _ (kr _ _ (by hread) (by omega) (by omega)) (by omega) (by omega)
  · hread
  · hread
  · exact holds_frame Ft h502 (by omega) (by unfold MidW38; omega)
  · exact holds_frame Ft h503 (by omega) (by unfold MidW38; omega)
  · exact holds_frame Ft h504 (by omega) (by unfold MidW38; omega)
  · exact kq _ _ (kr _ _ (by hread) (by omega) (by omega)) (by omega) (by omega)
  · exact evArr_frame38 eaA o2m (by omega) fun k hk => by unfold EvbW38; omega
  · exact evArr_frame38 (W := fun a => a = 500 ∨ a = 501) eaB
      (by oframe [EvbW38] (Only.refl _ m3)) (by omega) fun k hk => by omega
  · exact ordArr_frame38 oA Ft (by rw [lOA]; omega) fun k hk => by
      rw [lOA] at hk; unfold MidW38; omega
  · exact ordArr_frame38 oB Ft (by rw [lOB]; omega) fun k hk => by
      rw [lOB] at hk; unfold MidW38; omega
  · exact ordArr_frame38 oU Ft (by rw [lOU]; omega) fun k hk => by
      rw [lOU] at hk; unfold MidW38; omega
  · unfold InWsR38; rw [e39, ws1]; constructor <;> omega
  · unfold InWsR38; rw [e39, ws1]; constructor <;> omega
  · unfold InWsR38; rw [e39, ws1]; constructor <;> omega
  · unfold InWsR38; rw [e39, ws1]; constructor <;> omega
  · unfold InWsR38; rw [e39, ws1]; constructor <;> omega
  ·
    have sA : selRuns38 (selG38 L p g) (L.pieceRows74 p crow) (L.pieceRows74 p crow).length =
        denseLA38 ctx L u j t p g := by have := evA.2.2.2; omega
    have sB : selRuns38 (selG38 L p g) (L.pieceRows74 p rowB) (L.pieceRows74 p rowB).length =
        denseLB38 ctx L u j t p g := by have := evB.2.2.2; omega
    rw [sA, kA] at kAc
    rw [sB, kB] at kBc
    have := midCost38 (ℓ := nsH38 n) hPn k1 kAc kBc
    omega

section Head
variable {n : ℕ}

@[expose] public def flagSetupC38 (Y : ℕ) (rest : Stmt) : Stmt :=
  .seq (addConstCell (Y + 7) 227 16) (.seq (addConstCell (Y + 8) 193 1)
  (.seq (bumpCell (Y + 9) (Y + 7) (Y + 8) 7) (.seq (order74OpCells .add (Y + 9) (Y + 9) 178)
  (.seq (derefWordCell (Y + 9) 0 (Y + 9))
  (.seq (bumpCell Y (Y + 7) (Y + 8) 8) (.seq (order74OpCells .add Y Y 178)
  (.seq (derefWordCell Y 0 Y)
  (.seq (bumpCell (Y + 1) (Y + 7) (Y + 8) 3) (.seq (order74OpCells .add (Y + 1) (Y + 1) (Y + 9))
  (.seq (copyWordCell 132 (Y + 2))
  (.seq (bumpCell (Y + 3) (Y + 7) (Y + 8) 5) (.seq (bumpCell (Y + 4) (Y + 7) (Y + 8) 2)
  (.seq (copyWordCell 181 (Y + 5)) (.seq (storeConstCell 0 (Y + 6)) rest))))))))))))))

@[expose] public def flagWrite38C (Y : ℕ) : Stmt := flagSetupC38 Y (flagLoop38 Y)

public theorem flagWrite38C_realFree (Y : ℕ) : (flagWrite38C Y).RealFree = true := rfl

set_option maxHeartbeats 16000000 in

public theorem flagWrite38C_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {p : Fin L.count} {g : Fin L.G}
    (c178 : Holds m 178 p) (c181 : Holds m 181 g) {Y F : ℕ} (c132 : Holds m 132 F) (hY : 256 ≤ Y)
    (hYs : Y + 10 ≤ seg n) (hF : wsBase38 n ≤ F) (hFs : F + n < segBase n (wsSeg38 + 1)) :
    MemSpec (flagWrite38C Y) m fun k m' =>
      (∀ d < (L.piece p).card, Holds m' (F + d) (selG38 L p g d)) ∧
      FrameOn (FlagWr38 F Y (L.piece p).card) m m' ∧ k ≤ 85 * (L.piece p).card + 121 := by
  obtain ⟨-, e38, e39, w39, s256⟩ := seg38_facts n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have hbig := word_big n
  obtain ⟨cN, bN, gN⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have gLt : (g : ℕ) < n := g.isLt.trans_le gN
  have PS := L.pieceStart_add_card_le p
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have r7 := st.pStart p
  have r8 := st.pSize p
  unfold wsBase38 at hF
  rw [e38] at hF
  rw [e39] at hFs
  set S := regionBase n .staticData with hS
  set ps := L.pieceStart p with hps
  set K := (L.piece p).card with hK
  have a7 : S + 16 + 7 * (n + 1) + (p : ℕ) + 0 = S + stVec n 7 + p := by rw [sv]; ring
  have a8 : S + 16 + 8 * (n + 1) + (p : ℕ) + 0 = S + stVec n 8 + p := by rw [sv]; ring
  rw [← a7] at r7
  rw [← a8] at r8
  have nn : n * (n + 1) ≤ n * n + 4 * n + 4 := by nlinarith
  unfold flagWrite38C flagSetupC38
  mstep addConstCell_spec (a := S) (k := 16) (by hread)
  mstep addConstCell_spec (a := n) (k := 1) (by hread)
  mstep bumpCell_spec (mult := 7) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep order74AddCells_spec (a := S + 16 + 7 * (n + 1)) (b := p) (by hread) (by hread)
  mstep derefWordCell_spec (off := 0) (p := S + 16 + 7 * (n + 1) + p) (v := BitVec.ofNat _ ps)
    (by hread) (by hread)
  mstep bumpCell_spec (mult := 8) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep order74AddCells_spec (a := S + 16 + 8 * (n + 1)) (b := p) (by hread) (by hread)
  mstep derefWordCell_spec (off := 0) (p := S + 16 + 8 * (n + 1) + p) (v := BitVec.ofNat _ K)
    (by hread) (by hread)
  mstep bumpCell_spec (mult := 3) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep order74AddCells_spec (a := S + 16 + 3 * (n + 1)) (b := ps) (by hread) (by hread)
  mstep copyWordCell_spec (src := 132) (dst := Y + 2) (show Holds _ 132 F by hread)
  mstep bumpCell_spec (mult := 5) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep bumpCell_spec (mult := 2) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep copyWordCell_spec (src := 181) (dst := Y + 5) (by hread)
  mstep storeConstCell_spec (k := 0) (dst := Y + 6)

  obtain ⟨xs, hxs⟩ : ∃ f : ℕ → ℕ,
      f = fun d ↦ if h : ps + d < n then (L.member ⟨ps + d, h⟩ : ℕ) else 0 := ⟨_, rfl⟩
  obtain ⟨gv, hgv⟩ : ∃ f : ℕ → ℕ,
      f = fun d ↦ if h : ps + d < n then (L.grpOf (L.member ⟨ps + d, h⟩) : ℕ) else 0 := ⟨_, rfl⟩
  obtain ⟨bv, hbv⟩ : ∃ f : ℕ → ℕ,
      f = fun d ↦ if h : ps + d < n then L.bdIndexSucc (L.member ⟨ps + d, h⟩) else 0 := ⟨_, rfl⟩
  have ex : ∀ d (h : ps + d < n), xs d = (L.member ⟨ps + d, h⟩ : ℕ) := fun d h ↦ by
    rw [hxs]; simp only [h, ↓reduceDIte]
  have eg : ∀ d (h : ps + d < n), gv d = (L.grpOf (L.member ⟨ps + d, h⟩) : ℕ) := fun d h ↦ by
    rw [hgv]; simp only [h, ↓reduceDIte]
  have eb : ∀ d (h : ps + d < n), bv d = L.bdIndexSucc (L.member ⟨ps + d, h⟩) := fun d h ↦ by
    rw [hbv]; simp only [h, ↓reduceDIte]
  have xsLt' : ∀ d < K, xs d < n := fun d hd ↦ by
    simp only [hxs, show ps + d < n by omega, ↓reduceDIte]; exact Fin.isLt _
  have bvLe : ∀ d, bv d ≤ n := fun d ↦ by
    simp only [hbv]; split_ifs
    · exact (bdIndexSucc_le74 L _).trans bN
    · omega
  have gvLt : ∀ d, gv d < n ∨ gv d = 0 := fun d ↦ by
    simp only [hgv]; split_ifs
    · exact Or.inl ((Fin.isLt _).trans_le gN)
    · exact Or.inr rfl
  have W1 : ∀ x, S ≤ x → x < S + seg n → ¬ FlagWr38 F Y K x := fun x h1 h2 hw ↦ by
    unfold FlagWr38 at hw; omega
  refine MemSpec.mono (flagLoop38_spec (Y := Y) (A := S + 16 + 3 * (n + 1) + ps) (F := F)
    (GB := S + 16 + 5 * (n + 1)) (BB := S + 16 + 2 * (n + 1)) (g := g) (K := K) (xs := xs)
    (gv := gv) (bv := bv) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    (by hread) (by hread) (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  · intro d hd
    have h : ps + d < n := by omega
    have := st.member ⟨ps + d, h⟩
    have e : S + 16 + 3 * (n + 1) + ps + d = S + stVec n 3 + (ps + d) := by rw [sv]; ring
    rw [ex d h, e]
    hread
  · intro d hd
    have h : ps + d < n := by omega
    have := st.grpOf (L.member ⟨ps + d, h⟩)
    have e : S + 16 + 5 * (n + 1) + (L.member ⟨ps + d, h⟩ : ℕ) =
      S + stVec n 5 + L.member ⟨ps + d, h⟩ := by rw [sv]; ring
    rw [ex d h, eg d h, e]
    hread
  · intro d hd
    have h : ps + d < n := by omega
    have := st.bdIdx (L.member ⟨ps + d, h⟩)
    have e : S + 16 + 2 * (n + 1) + (L.member ⟨ps + d, h⟩ : ℕ) =
      S + stVec n 2 + L.member ⟨ps + d, h⟩ := by rw [sv]; ring
    rw [ex d h, eb d h, e]
    hread
  · intro d hd
    have := xsLt' d hd
    have := bvLe d
    rcases gvLt d with h | h <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro d hd
    have := xsLt' d hd
    exact ⟨W1 _ (by omega) (by omega), W1 _ (by omega) (by omega), W1 _ (by omega) (by omega)⟩
  rintro k m' ⟨fl, o, hk⟩
  refine ⟨fun d hd ↦ ?_, ?_, by omega⟩
  · have h : ps + d < n := by omega
    have hvP : L.member ⟨ps + d, h⟩ ∈ L.piece p :=
      L.mem_piece.2 ((st.valid.member_pieceOf_eq_iff p _).2 ⟨by simp only; omega, by simp only; omega⟩)
    have e := slTest38_val (g := g) hvP
    have fd := fl d hd
    rw [eg d h, eb d h] at fd
    simp only [Fin.val_inj] at fd
    rw [e] at fd
    unfold selG38
    have hh : L.pieceStart p + d < n := by omega
    simp only [hh, ↓reduceDIte]
    exact fd
  · refine FrameOn.trans ?_ o
    intro i fi wi
    unfold FlagWr38 at wi
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def denseHead38C : Stmt :=
  .seq headPre38 (.seq (ordBuild38 676) (.seq headMid38 (.seq (subCells 132 502 120)
    (flagWrite38C 684))))

public theorem denseHead38C_realFree : denseHead38C.RealFree = true := rfl

set_option maxHeartbeats 16000000 in

public theorem denseHead38C_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m) :
    MemSpec denseHead38C m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchWords36 L p (hB38 ctx L j t p g) m' ∧ CacheFamilyOK38 ctx L F m' ∧ Holds m' 181 g ∧
      Holds m' 120 n ∧ Holds m' 121 t ∧ Holds m' 122 g ∧ Holds m' 496 (nsH38 n) ∧
      Holds m' 497 (pieceGround74 ctx L p).card ∧ Holds m' 502 (wsBase38 n + n) ∧
      Holds m' 503 (wsBase38 n + 2 * n) ∧ Holds m' 504 (wsBase38 n + 3 * n) ∧
      OrdArr m' (wsBase38 n + n) (prepReq38 ctx L u j t p g crow rowB).ordA ∧
      OrdArr m' (wsBase38 n + 2 * n) (prepReq38 ctx L u j t p g crow rowB).ordB ∧
      OrdArr m' (wsBase38 n + 3 * n) (prepReq38 ctx L u j t p g crow rowB).ordU ∧
      (∀ d < (L.piece p).card, Holds m' (wsBase38 n + d) (selG38 L p g d)) ∧
      FrameOn (HeadW38 n) m m' ∧ k ≤ 24 * nsH38 n + 815 * n + 1351 := by
  have hn := pre.cache.n32
  have st := pre.pre.cur.keep.static
  obtain ⟨dN0, -, -, -, -⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have c182 : Holds m 182 ((t : ℕ) + 1) := pre.pre.c182
  obtain ⟨e37, e38, e39, big, s256⟩ := seg38_facts n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have sb := seg_big38 n
  have hPn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hGn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have ws1 : wsBase38 n = 38 * seg n := by unfold wsBase38; rw [e38]
  have ePc : regionBase n .piece = 11 * seg n := by simp [regionBase, segBase, Region74.index]
  have lenA : (prepReq38 ctx L u j t p g crow rowB).ordA.length ≤ n := by
    show (tgtRanks38 _ _ (pieceGround74 ctx L p)).length ≤ n
    rw [tgtRanks38_length]; exact hGn
  have lenB : (prepReq38 ctx L u j t p g crow rowB).ordB.length ≤ n := by
    show (tgtRanks38 _ _ (pieceGround74 ctx L p)).length ≤ n
    rw [tgtRanks38_length]; exact hGn
  have lenU : (prepReq38 ctx L u j t p g crow rowB).ordU.length ≤ n := by
    show (List.range (pieceGround74 ctx L p).card).length ≤ n
    rw [List.length_range]; exact hGn
  have hsub : ∀ a, HeadW38 n a → DuW38 n a := fun a ha ↦ (headW38_sub (t := 0) (g := 0) ha).1
  unfold denseHead38C

  refine MemSpec.bind (headPre38_spec (t := t) (g := g) dN c182 pre.c181) ?_
  rintro c1 m1 ⟨h496, h502, h503, h504, o1, k1⟩
  have F1 : FrameOn (HeadW38 n) m m1 := o1.mono fun a ha ↦ by
    unfold HeadW38; rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have pre1 := batchPre37_frame38 hbfs pre.pre F1 hsub

  refine MemSpec.bind (ordBuild38_spec (Y := 676) pre1.cur.keep.static pre.hp pre1.c178
    pre1.cur.keep.dir pre1.cur.keep.orders pre1.stS pre1.c182 pre.ht (by norm_num) (by omega)
    h502 h503 h504 (by omega) (by omega) (by omega) (by rw [e39]; omega)) ?_
  rintro c2 m2 ⟨oA, oB, oU, h175, st2, F2, k2⟩
  have F2' : FrameOn (HeadW38 n) m1 m2 := F2.mono fun a ha ↦ by
    unfold OrdBuildW38 c31PrepW at ha; unfold HeadW38 InWs38
    rcases ha with (ha | ha) | ha | ha | ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    all_goals exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold wsBase38 at *; omega,
      by rw [e39]; omega⟩))))
  have F12 := F1.trans F2'
  have pre2 := batchPre37_frame38 hbfs pre.pre F12 hsub
  have dN2 : Holds m2 193 n := holds_frame F12 dN (by omega) (by
    unfold HeadW38 InWs38 wsBase38; rw [e38]; omega)
  have c181' : Holds m2 181 g := holds_frame F12 pre.c181 (by omega) (by
    unfold HeadW38 InWs38 wsBase38; rw [e38]; omega)

  refine MemSpec.bind (headMid38_spec (t := t) (g := g) dN2 pre2.c182 c181' h175) ?_
  rintro c3 m3 ⟨h120, h121, h122, h497, o3, rfl⟩
  have F3 : FrameOn (HeadW38 n) m2 m3 := o3.mono fun a ha ↦ by
    unfold HeadW38; rcases ha with ha | ha
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have F13 := F12.trans F3
  have pre3 := batchPre37_frame38 hbfs pre.pre F13 hsub
  have c181'' : Holds m3 181 g := holds_frame F13 pre.c181 (by omega) (by
    unfold HeadW38 InWs38 wsBase38; rw [e38]; omega)

  have h502m : Holds m3 502 (wsBase38 n + n) := holds_frame o3 (holds_frame F2 h502 (by omega)
    (by unfold OrdBuildW38 c31PrepW; omega)) (by omega) (by omega)
  have h503m : Holds m3 503 (wsBase38 n + 2 * n) := holds_frame o3 (holds_frame F2 h503 (by omega)
    (by unfold OrdBuildW38 c31PrepW; omega)) (by omega) (by omega)
  have h504m : Holds m3 504 (wsBase38 n + 3 * n) := holds_frame o3 (holds_frame F2 h504 (by omega)
    (by unfold OrdBuildW38 c31PrepW; omega)) (by omega) (by omega)
  have h496m : Holds m3 496 (nsH38 n) := holds_frame o3 (holds_frame F2 h496 (by omega)
    (by unfold OrdBuildW38 c31PrepW; omega)) (by omega) (by omega)
  refine MemSpec.bind (subCells_spec (dst := 132) h502m h120) ?_
  intro c5 m5 hw5
  obtain ⟨hc5, hm5⟩ := hw5
  have F5 : Only (fun a ↦ a = 132) m3 m5 := by rw [hm5]; exact Only.upd (Only.refl _ m3) rfl (by omega)
  have kp (a v : ℕ) (h : Holds m3 a v) (ha : a ≠ 132) (fa : a < 2 ^ wordWidth 96 n) : Holds m5 a v :=
    (F5 a fa ha).trans h
  have F35 : FrameOn (HeadW38 n) m3 m5 := F5.mono fun a ha ↦ by unfold HeadW38; omega
  have F15 := F13.trans F35
  have pre5 := batchPre37_frame38 hbfs pre.pre F15 hsub
  have c132 : Holds m5 132 (wsBase38 n) := by rw [hm5]; hread

  refine MemSpec.mono (flagWrite38C_spec pre5.cur.keep.static pre5.c178
    (kp _ _ c181'' (by omega) (by omega)) (Y := 684) (F := wsBase38 n) c132 (by norm_num) (by omega)
    le_rfl (by rw [ws1, e39]; omega)) ?_
  rintro c4 m4 ⟨fl, F4, k4⟩
  have h120 := kp _ _ h120 (by omega) (by omega)
  have h121 := kp _ _ h121 (by omega) (by omega)
  have h122 := kp _ _ h122 (by omega) (by omega)
  have h497 := kp _ _ h497 (by omega) (by omega)
  have c181'' := kp _ _ c181'' (by omega) (by omega)
  have h496m := kp _ _ h496m (by omega) (by omega)
  have h502m := kp _ _ h502m (by omega) (by omega)
  have h503m := kp _ _ h503m (by omega) (by omega)
  have h504m := kp _ _ h504m (by omega) (by omega)
  have F4' : FrameOn (HeadW38 n) m5 m4 := F4.mono fun a ha ↦ by
    unfold FlagWr38 at ha; unfold HeadW38 InWs38
    rcases ha with ha | ha
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha.1, by rw [e39]; omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have F14 := F15.trans F4'
  have off4 : ∀ a, (wsBase38 n + (L.piece p).card ≤ a ∨ a < wsBase38 n) → (a < 684 ∨ 694 ≤ a) →
      ¬ FlagWr38 (wsBase38 n) 684 (L.piece p).card a := fun a h1 h2 hw ↦ by
    unfold FlagWr38 at hw; omega
  refine ⟨batchPre37_frame38 hbfs pre.pre F14 hsub,
    batchWords36_frame38 pre.scan.1 F14 hsub,
    cacheFamilyOK38_frame_ns pre.cache F14 fun a ha ↦ (headW38_sub (t := t) (g := g) ha).2.2,
    holds_frame F4 c181'' (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    holds_frame F4 h120 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    holds_frame F4 h121 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    holds_frame F4 h122 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    ?_, holds_frame F4 h497 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    ?_, ?_, ?_, ?_, ?_, ?_, fl, F14, ?_⟩
  · exact holds_frame F4 h496m (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · exact holds_frame F4 h502m (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · exact holds_frame F4 h503m (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · exact holds_frame F4 h504m (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · have := ordArr_frame38 oA o3 (by rw [tgtRanks38_length]; omega) fun k hk ↦ by
      rw [tgtRanks38_length] at hk; unfold wsBase38; rw [e38]; omega
    have := ordArr_frame38 this F5 (by rw [tgtRanks38_length]; omega) fun k hk ↦ by
      rw [tgtRanks38_length] at hk; unfold wsBase38; rw [e38]; omega
    exact ordArr_frame38 this F4 (by omega) fun k hk ↦
      off4 _ (Or.inl (by omega)) (Or.inr (by rw [ws1]; omega))
  · have := ordArr_frame38 oB o3 (by rw [tgtRanks38_length]; omega) fun k hk ↦ by
      rw [tgtRanks38_length] at hk; unfold wsBase38; rw [e38]; omega
    have := ordArr_frame38 this F5 (by rw [tgtRanks38_length]; omega) fun k hk ↦ by
      rw [tgtRanks38_length] at hk; unfold wsBase38; rw [e38]; omega
    exact ordArr_frame38 this F4 (by omega) fun k hk ↦
      off4 _ (Or.inl (by omega)) (Or.inr (by rw [ws1]; omega))
  · have := ordArr_frame38 oU o3 (by rw [List.length_range]; omega) fun k hk ↦ by
      rw [List.length_range] at hk; unfold wsBase38; rw [e38]; omega
    have := ordArr_frame38 this F5 (by rw [List.length_range]; omega) fun k hk ↦ by
      rw [List.length_range] at hk; unfold wsBase38; rw [e38]; omega
    exact ordArr_frame38 this F4 (by omega) fun k hk ↦
      off4 _ (Or.inl (by omega)) (Or.inr (by rw [ws1]; omega))
  · omega

end Head

@[expose] public def denseUnion38C : Stmt := .seq denseHead38C (.seq mid38 denseTail38)

public theorem denseUnion38C_realFree : denseUnion38C.RealFree = true := rfl

public theorem unionCostC38 {ℓ n LA LB LU cm P Φ Φ' kh km kt : ℕ}
    (hh : kh ≤ 24 * ℓ + 815 * n + 1351) (hm : km ≤ cm * (ℓ + 1) ^ 2 * (1 + n + LA + LB))
    (ht : kt + P * Φ ≤ 1004000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) + P * Φ') :
    kh + (km + kt) + P * Φ ≤
      (1006190 + cm) * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) + P * Φ' := by
  have E1 : ℓ + 1 ≤ (ℓ + 1) ^ 2 := by nlinarith
  have X1 : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) := Nat.le_mul_of_pos_right _ (by omega)
  have X2 : 1 + n + LA + LB + LU ≤ (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hm' : km ≤ cm * ((ℓ + 1) ^ 2 * (1 + n + LA + LB + LU)) := by
    refine hm.trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have b1 : 1004000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) =
      1004000 * ((ℓ + 1) ^ 2 * (1 + n + LA + LB + LU)) := by ring
  have b2 : (1006190 + cm) * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) =
      1006190 * ((ℓ + 1) ^ 2 * (1 + n + LA + LB + LU)) +
        cm * ((ℓ + 1) ^ 2 * (1 + n + LA + LB + LU)) := by ring
  rw [b1] at ht
  rw [b2]
  generalize (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) = X at *
  generalize (ℓ + 1) ^ 2 = E at *
  generalize cm * X = Y at *
  generalize P * Φ = u at *
  omega

set_option maxHeartbeats 4000000 in

public theorem denseUnion38C_spec : DenseUnionSpec38 denseUnion38C 1008190 62640 1 := by
  intro Ready bfs T hbfs n ctx L padS u j t p crow rowB g F m pre
  unfold denseUnion38C
  refine MemSpec.bind (denseHead38C_spec hbfs pre) ?_
  rintro kh m1 ⟨b1, w1, c1, h181, h120, h121, h122, h496, h497, h502, h503, h504, oA, oB, oU, fl,
    F1, k1⟩
  refine MemSpec.bind (mid38_spec hbfs pre ⟨b1, w1, c1, h181, h120, h121, h122, h496, h497, h502,
    h503, h504, oA, oB, oU, fl⟩) ?_
  rintro km m2 ⟨EA, EB, tp, F2, k2⟩
  refine MemSpec.mono (denseTail38_spec hbfs tp) ?_
  rintro kt m3 ⟨F', ext, ok, un, rows, b3, c3, -, F3, cost⟩
  refine ⟨F', ext, ok, un, rows, b3, c3, ?_, ?_⟩
  · exact ((F1.trans F2).mono fun a ha ↦ (headW38_sub (t := t) (g := g) ha).2.1).trans F3
  · unfold denseBase38 at cost ⊢
    exact unionCostC38 k1 k2 cost

public theorem denseUnionTarget38_holds : DenseUnionTarget38 1008190 62640 1 :=
  ⟨denseUnion38C, denseUnion38C_realFree, denseUnion38C_spec⟩

public theorem denseUnion38C_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {n : ℕ} (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m) :
    SafeAtG U denseUnion38C m :=
  SafeAtG.of_realFree_memSpec denseUnion38C_realFree (denseUnion38C_spec hbfs pre)

public theorem mid38_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {n : ℕ} (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m₀ m : Mem (wordWidth 96 n)}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m₀)
    (ho : HeadOut38 Ready ctx L padS u j t p crow rowB g F m) :
    SafeAtG U mid38 m :=
  SafeAtG.of_realFree_memSpec mid38_realFree (mid38_spec hbfs pre ho)

end BeyondImp038DenseMid

#print axioms BeyondImp038DenseMid.genInner38L_spec
#print axioms BeyondImp038DenseMid.genLoop38L_spec
#print axioms BeyondImp038DenseMid.gather38L_spec
#print axioms BeyondImp038DenseMid.rowListFrame
#print axioms BeyondImp038DenseMid.evSetC38_spec
#print axioms BeyondImp038DenseMid.evBuildC38_spec
#print axioms BeyondImp038DenseMid.midW38_head
#print axioms BeyondImp038DenseMid.runsTot_le38
#print axioms BeyondImp038DenseMid.midPar38_spec
#print axioms BeyondImp038DenseMid.midCost38
#print axioms BeyondImp038DenseMid.mid38_spec
#print axioms BeyondImp038DenseMid.mid38_realFree
#print axioms BeyondImp038DenseMid.evBuildC38_realFree
#print axioms BeyondImp038DenseMid.flagWrite38C_spec
#print axioms BeyondImp038DenseMid.denseHead38C_realFree
#print axioms BeyondImp038DenseMid.denseHead38C_spec
#print axioms BeyondImp038DenseMid.denseUnion38C_realFree
#print axioms BeyondImp038DenseMid.unionCostC38
#print axioms BeyondImp038DenseMid.denseUnion38C_spec
#print axioms BeyondImp038DenseMid.denseUnionTarget38_holds
#print axioms BeyondImp038DenseMid.denseUnion38C_safe
#print axioms BeyondImp038DenseMid.mid38_safe
