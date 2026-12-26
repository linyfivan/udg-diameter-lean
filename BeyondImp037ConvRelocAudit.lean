module

public import BeyondImp037ConvChargeAudit
public import Imp13ConvSelScAudit
public import BeyondImp033NPCriterionAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037ConvReloc

open BaselineAudit UDG.Ram ImproveAudit Finset BeyondImp033Conv BeyondImp037ConvMath
  BeyondImp037ConvEnd BeyondImp037ConvCharge BeyondImp037Ledger
open BeyondImp037Decode (tRows)

section Endpoints

public theorem canonical_endpoints_le37 {runs : List (ℕ × ℕ)} (hc : CanonicalRuns runs) {N : ℕ}
    (hN : ∀ r ∈ runs, r.2 ≤ N) : 2 * runs.length ≤ N + 1 := by
  have h := length_le_of_strictPos (leafEv_strictPos hc) (leafEv_pos_le hc hN)
  rwa [leafEv_length] at h

public theorem Ls_endpoints_le37 {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) {N : ℕ}
    (hN : ∀ i, ∀ r ∈ R i, r.2 ≤ N) (m : ℕ) : 2 * Ls R m ≤ m * (N + 1) := by
  unfold Ls
  rw [mul_sum]
  calc ∑ i ∈ range m, 2 * (R i).length ≤ ∑ _i ∈ range m, (N + 1) :=
        sum_le_sum fun i _ ↦ canonical_endpoints_le37 (hR i) (hN i)
    _ = m * (N + 1) := by simp

public theorem Lt_endpoints_le37 {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i)) (m : ℕ)
    (μ : List ℕ) : 2 * Lt R m μ ≤ m * (μ.length + 1) := by
  unfold Lt
  rw [mul_sum]
  calc ∑ i ∈ range m, 2 * rowRuns (bit R i) μ ≤ ∑ _i ∈ range m, (μ.length + 1) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hi' : i < 2 ^ m := lt_of_lt_of_le (mem_range.mp hi) Nat.lt_two_pow_self.le
        obtain ⟨-, -, -, hc, -, hlen, hstop⟩ := targetRuns_exact hR (H := m) (i := i) hi' μ
        rw [← hlen]
        exact canonical_endpoints_le37 hc hstop
    _ = m * (μ.length + 1) := by simp

variable {n : ℕ}

public theorem conv37_endpoints_sel (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) (I : Finset (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ))
    (hcan : ∀ v ∈ I, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (hloc : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) :
    2 * ∑ v ∈ I, ch31Runs ctx L j p f so v ≤ n * (n + 1) ∧
      2 * ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤ n * (n + 1) := by
  classical
  have cardI : I.card ≤ n := by simpa using Finset.card_le_univ I
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have hlen : (cs33 L I).length = I.card := BeyondImp033Conv.cs33_length L I
  have hH : I.card ≤ 2 ^ I.card := Nat.lt_two_pow_self.le
  obtain ⟨-, hLs, hLt, -, -, -, -⟩ := conv37_math ctx L j p f so ta I rowIn I.card hH hcan hloc
  have hR : ∀ i, CanonicalRuns (selRows (cs33 L I) rowIn i) :=
    selRows_canonical fun v hv ↦ (hcan v ((mem_cs33 L I v).mp hv)).1
  have hN : ∀ i, ∀ r ∈ selRows (cs33 L I) rowIn i, r.2 ≤ (pieceGround74 ctx L p).card := by
    intro i r hr
    by_cases hi : i < (cs33 L I).length
    · rw [selRows_of_lt _ _ hi] at hr
      exact (hcan _ ((mem_cs33 L I _).mp (List.getElem_mem hi))).2 r hr
    · rw [selRows_pad _ _ i (by omega)] at hr
      simp at hr
  have a := Ls_endpoints_le37 hR hN (cs33 L I).length
  have b := Lt_endpoints_le37 hR (cs33 L I).length (tgtList so ta (pieceGround74 ctx L p))
  rw [hLs, hlen] at a
  rw [hLt, hlen, tgtList_length] at b
  have m1 : I.card * ((pieceGround74 ctx L p).card + 1) ≤ n * (n + 1) :=
    Nat.mul_le_mul cardI (by omega)
  exact ⟨a.trans m1, b.trans m1⟩

end Endpoints

section Widths

public theorem cube_le_word6 (n : ℕ) : (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 ≤
    2 ^ wordWidth 6 n := by
  have hP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have e : 2 ^ wordWidth 6 n = (2 ^ Nat.clog 2 (n + 2)) ^ 6 := by
    unfold wordWidth; rw [← pow_mul, mul_comm]
  rw [e, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_left hP 6

public theorem conv37_source_target_widths {n mr Ls Lt : ℕ} (hmr : mr ≤ n)
    (hLs : 2 * Ls ≤ n * (n + 1)) (hLt : 2 * Lt ≤ n * (n + 1)) :
    2 * Ls + 1 ≤ (n + 2) ^ 2 ∧ 2 * Ls + 2 ≤ (n + 2) ^ 2 ∧ 2 * Lt ≤ (n + 2) ^ 2 ∧
      (n + 2) ^ 2 * (n + 2) ^ 2 * (2 * Ls + 1) ≤ 2 ^ wordWidth 6 n ∧
      (mr + 1) * (2 * Lt + 1) ≤ 2 ^ wordWidth 6 n ∧ wordWidth 6 n ≤ wordWidth 96 n := by
  have sq : (n + 2) ^ 2 = n * (n + 1) + 3 * n + 4 := by ring
  have c := cube_le_word6 n
  have u1 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hs : 2 * Ls + 2 ≤ (n + 2) ^ 2 := by omega
  have ht : 2 * Lt + 1 ≤ (n + 2) ^ 2 := by omega
  have hm : mr + 1 ≤ (n + 2) ^ 2 := by omega
  refine ⟨by omega, hs, by omega, ?_, ?_, ?_⟩
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) c
  · calc (mr + 1) * (2 * Lt + 1) ≤ (n + 2) ^ 2 * (n + 2) ^ 2 := Nat.mul_le_mul hm ht
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ 2 ^ wordWidth 6 n := c
  · unfold wordWidth; exact Nat.mul_le_mul_right _ (by norm_num)

variable {n : ℕ}

public theorem conv37Core_runs_widths (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) (I : Finset (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ))
    (hcan : ∀ v ∈ I, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (hloc : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) :
    2 * ∑ v ∈ I, ch31Runs ctx L j p f so v + 1 ≤ (n + 2) ^ 2 ∧
      2 * ∑ v ∈ I, ch31Runs ctx L j p f so v + 2 ≤ (n + 2) ^ 2 ∧
      (n + 2) ^ 2 * (n + 2) ^ 2 * (2 * ∑ v ∈ I, ch31Runs ctx L j p f so v + 1) ≤
        2 ^ wordWidth 6 n ∧
      2 * ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤ (n + 2) ^ 2 ∧
      (I.card + 1) * (2 * ∑ v ∈ I, ch31Runs ctx L j p f ta v + 1) ≤ 2 ^ wordWidth 6 n := by
  classical
  obtain ⟨a, b⟩ := conv37_endpoints_sel ctx L j p f so ta I rowIn hcan hloc
  have cardI : I.card ≤ n := by simpa using Finset.card_le_univ I
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := conv37_source_target_widths cardI a b
  exact ⟨w1, w2, w4, w3, w5⟩

end Widths

section GlTot

public theorem tRows_eq_glRows37 (R : ℕ → List (ℕ × ℕ)) (H : ℕ) (μ : List ℕ) (mr : ℕ) :
    tRows R H μ mr = glRows (targetRuns R H μ) mr := rfl

public theorem glTot_targetRuns37 {R : ℕ → List (ℕ × ℕ)} (hR : ∀ i, CanonicalRuns (R i))
    {H mr : ℕ} (hm : mr ≤ 2 ^ H) (μ : List ℕ) :
    glTot (targetRuns R H μ) mr = Lt R mr μ := by
  induction mr with
  | zero => simp [glTot, Lt]
  | succ k ih =>
    rw [glTot_succ, ih (by omega), Lt, Lt, sum_range_succ]
    congr 1
    exact (targetRuns_exact hR (H := H) (i := k) (by omega) μ).2.2.2.2.2.1

public theorem rowListCells_glRows37 (row : ℕ → List (ℕ × ℕ)) (mr : ℕ) :
    rowListCells (glRows row mr) = mr + 1 + 3 * glTot row mr := by
  unfold rowListCells
  rw [glRows_length, ss31_runsBefore_gl row mr le_rfl]

variable {n : ℕ}

public theorem glTot_targetRuns37_sel (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (so ta : Fin n ≃ Fin n) (I : Finset (Fin n))
    (rowIn : Fin n → List (ℕ × ℕ)) (H : ℕ) (hH : I.card ≤ 2 ^ H)
    (hcan : ∀ v ∈ I, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (hloc : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v)) :
    glTot (targetRuns (selRows (cs33 L I) rowIn) H (tgtList so ta (pieceGround74 ctx L p)))
        (cs33 L I).length = ∑ v ∈ I, ch31Runs ctx L j p f ta v := by
  obtain ⟨-, -, hLt, -, -, -, -⟩ := conv37_math ctx L j p f so ta I rowIn H hH hcan hloc
  have hR : ∀ i, CanonicalRuns (selRows (cs33 L I) rowIn i) :=
    selRows_canonical fun v hv ↦ (hcan v ((mem_cs33 L I v).mp hv)).1
  rw [glTot_targetRuns37 hR (by rw [BeyondImp033Conv.cs33_length]; exact hH), hLt]

end GlTot

section Reloc

variable {w : ℕ}

@[expose] public def relocateRows37 (C aM aS aD : ℕ) : Stmt :=
  .seq (addConstCell C aM 1)
  (.seq (copyWordCell aS (C + 1))
  (.seq (copyWordCell aD (C + 2))
  (.seq (moveWordsDown C)
  (.seq (bumpCell (C + 3) aD aM 1)
  (.seq (derefWordCell (C + 3) 0 C)
  (.seq (addConstCell (C + 2) (C + 3) 1)
  (.seq (bumpCell (C + 1) aS aM 1)
  (.seq (addConstCell (C + 1) (C + 1) 1) (copyRuns C)))))))))

public theorem runPairWords_flat37 {D M : ℕ} {m : Mem w} {row : ℕ → List (ℕ × ℕ)}
    (rl : RowList74 m D (glRows row M)) : RunPairWords m (D + M + 1) (ss31Flat row M) := by
  refine runPairWords_iff.mpr fun j hj ↦ ?_
  have hj' : j < glTot row M := by rwa [ss31Flat_length] at hj
  obtain ⟨b1, b2, w1, w2⟩ := ss31_oldWords rl j hj'
  have e : (ss31Flat row M).getD j (0, 0) = (ss31Flat row M)[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [e] at b1 b2 w1 w2
  exact ⟨b1, b2, w1, w2⟩

set_option maxHeartbeats 400000 in

public theorem relocateRows37_spec {C aM aS aD Sout Dst mr : ℕ} {row : ℕ → List (ℕ × ℕ)}
    {m : Mem w} (rl : RowList74 m Sout (glRows row mr)) (hdown : Dst ≤ Sout)
    (hctl : C + 4 ≤ Dst) (haM : aM < C) (haS : aS < C) (haD : aD < C)
    (cM : Holds m aM mr) (cS : Holds m aS Sout) (cD : Holds m aD Dst) :
    MemSpec (relocateRows37 C aM aS aD) m fun k m' ↦
      RowList74 m' Dst (glRows row mr) ∧
      Keeps (C + 4) Dst (Dst + mr + 1 + 3 * glTot row mr) m m' ∧ Same 0 C m m' ∧
      k ≤ 36 * (mr + 1) + 50 * glTot row mr + 55 := by
  have fit := rl.2.1
  rw [glRows_length, ss31_runsBefore_gl row mr le_rfl] at fit
  have hdr : ∀ j, j ≤ mr → Holds m (Sout + j) (runsBefore (glRows row mr) j) :=
    fun j hj ↦ rl.2.2.1 j (by rw [glRows_length]; exact hj)
  have flat := runPairWords_flat37 rl
  have flen : (ss31Flat row mr).length = glTot row mr := ss31Flat_length row mr
  have hTot : runsBefore (glRows row mr) mr = (ss31Flat row mr).length := by
    rw [flen, ss31_runsBefore_gl row mr le_rfl]
  unfold relocateRows37
  mstep addConstCell_spec (dst := C) (k := 1) cM
  mstep copyWordCell_spec (dst := C + 1) (by cell_read)
  mstep copyWordCell_spec (dst := C + 2) (by cell_read)
  refine MemSpec.bind (moveWordsDown_spec (C := C) (src := Sout) (dst := Dst) (len := mr + 1)
    (v := fun j ↦ BitVec.ofNat w (runsBefore (glRows row mr) j)) hctl hdown (by omega)
    (by cell_read) (by cell_read) (by cell_read) (fun j hj ↦ by
      have h := hdr j (by omega)
      cell_read)) ?_
  rintro k₄ m₄ ⟨mv, kp₄, sm₄, hk₄⟩
  have dM : m₄ (BitVec.ofNat w aM) = some (.word (BitVec.ofNat w mr)) := by
    rw [sm₄.read (by omega) (by omega) haM]; cell_read
  have dS : m₄ (BitVec.ofNat w aS) = some (.word (BitVec.ofNat w Sout)) := by
    rw [sm₄.read (by omega) (by omega) haS]; cell_read
  have dD : m₄ (BitVec.ofNat w aD) = some (.word (BitVec.ofNat w Dst)) := by
    rw [sm₄.read (by omega) (by omega) haD]; cell_read
  have dT : m₄ (BitVec.ofNat w (Dst + mr)) =
      some (.word (BitVec.ofNat w (ss31Flat row mr).length)) := by
    rw [← hTot]; exact mv mr (by omega)
  mstep bumpCell_spec (dst := C + 3) (mult := 1) dD dM
  mstep derefWordCell_spec (dst := C) (off := 0) (p := Dst + mr) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 2) (k := 1) (a := Dst + mr) (by cell_read)
  mstep bumpCell_spec (dst := C + 1) (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := C + 1) (k := 1) (a := Sout + mr) (by cell_read)
  refine MemSpec.mono (copyRuns_spec_down (C := C) (src := Sout + mr + 1) (dst := Dst + mr + 1)
    (by omega) (by omega) (by omega) (by cell_read) (by cell_read) (by cell_read)
    (runPairWords_of_same flat ?_ (by omega))) ?_
  · intro i fi li ui
    simp (disch := omega) only [cellUpdate_other]
    rw [kp₄.read fi (by omega) (Or.inr (by omega))]
    simp (disch := omega) only [cellUpdate_other]
  rintro k₁₀ m₁₀ ⟨words', -, -, kp₁₀, sm₁₀, hk₁₀⟩
  rw [flen] at kp₁₀ hk₁₀
  have vals := runPairWords_iff.mp flat
  have vals' := runPairWords_iff.mp words'
  refine ⟨?_, ?_, ?_, by omega⟩
  · refine BeyondImp037Decode.rowList74_of_flat ?_ ?_ ?_ ?_
    · rw [glRows_length, ss31_runsBefore_gl row mr le_rfl]; omega
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hx
      exact ⟨(vals s hs).1, (vals s hs).2.1⟩
    · intro i hi
      rw [glRows_length] at hi
      have h := mv i (by omega)
      show m₁₀ (BitVec.ofNat w (Dst + i)) = _
      rw [kp₁₀.read (by omega) (by omega) (Or.inl (by omega))]
      cell_read
    · intro s hs
      rw [glRows_length, hTot] at hs
      rw [glRows_length]
      have e : (glRows row mr).flatten.getD s (0, 0) = (ss31Flat row mr)[s] := by
        rw [List.getD_eq_getElem?_getD, show (glRows row mr).flatten = ss31Flat row mr from rfl,
          List.getElem?_eq_getElem hs, Option.getD_some]
      rw [e]
      obtain ⟨-, -, r1, r2⟩ := vals' s (by rw [flen] at hs ⊢; exact hs)
      exact ⟨r1, r2⟩
  · intro i fi ci wi
    rw [kp₁₀.read fi ci (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    rw [kp₄.read fi ci (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi li ui
    rw [sm₁₀.read fi li ui]
    simp (disch := omega) only [cellUpdate_other]
    rw [sm₄.read fi li ui]
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def relocW37 (C Dst cells : ℕ) (x : ℕ) : Prop :=
  (C ≤ x ∧ x < C + 4) ∨ (Dst ≤ x ∧ x < Dst + cells)

public theorem relocateRows37_frameOn {C aM aS aD Sout Dst mr : ℕ} {row : ℕ → List (ℕ × ℕ)}
    {m : Mem w} (rl : RowList74 m Sout (glRows row mr)) (hdown : Dst ≤ Sout)
    (hctl : C + 4 ≤ Dst) (haM : aM < C) (haS : aS < C) (haD : aD < C)
    (cM : Holds m aM mr) (cS : Holds m aS Sout) (cD : Holds m aD Dst) :
    MemSpec (relocateRows37 C aM aS aD) m fun k m' ↦
      RowList74 m' Dst (glRows row mr) ∧
      FrameOn (relocW37 C Dst (rowListCells (glRows row mr))) m m' ∧
      k ≤ 36 * (mr + 1) + 50 * glTot row mr + 55 := by
  refine MemSpec.mono (relocateRows37_spec rl hdown hctl haM haS haD cM cS cD) ?_
  rintro k m' ⟨r, kp, sm, hk⟩
  refine ⟨r, fun i fi hW ↦ ?_, hk⟩
  rw [rowListCells_glRows37] at hW
  unfold relocW37 at hW
  rcases Nat.lt_or_ge i C with h | h
  · exact sm.read fi (Nat.zero_le _) h
  · exact kp.read fi (by omega) (by omega)

public theorem relocateRows37_tRows {C aM aS aD Sout Dst mr H : ℕ} {R : ℕ → List (ℕ × ℕ)}
    {μ : List ℕ} {m : Mem w} (hR : ∀ i, CanonicalRuns (R i)) (hm : mr ≤ 2 ^ H)
    (rl : RowList74 m Sout (tRows R H μ mr)) (hdown : Dst ≤ Sout)
    (hctl : C + 4 ≤ Dst) (haM : aM < C) (haS : aS < C) (haD : aD < C)
    (cM : Holds m aM mr) (cS : Holds m aS Sout) (cD : Holds m aD Dst) :
    MemSpec (relocateRows37 C aM aS aD) m fun k m' ↦
      RowList74 m' Dst (tRows R H μ mr) ∧
      FrameOn (relocW37 C Dst (mr + 1 + 3 * Lt R mr μ)) m m' ∧
      k ≤ 36 * (mr + 1) + 50 * Lt R mr μ + 55 := by
  rw [tRows_eq_glRows37] at rl ⊢
  refine MemSpec.mono (relocateRows37_frameOn rl hdown hctl haM haS haD cM cS cD) ?_
  rintro k m' ⟨r, fr, hk⟩
  rw [rowListCells_glRows37, glTot_targetRuns37 hR hm] at fr
  rw [glTot_targetRuns37 hR hm] at hk
  exact ⟨r, fr, hk⟩

public theorem relocateRows37_realFree (C aM aS aD : ℕ) :
    (relocateRows37 C aM aS aD).RealFree = true := rfl

end Reloc

section Instance

variable {n : ℕ}

public theorem reloc37_addr (dst : Fin 10) {Sout : ℕ} (hS : segBase n 32 ≤ Sout) :
    439 + 4 ≤ slotBase74 n dst ∧ slotBase74 n dst + seg n ≤ segBase n 32 ∧
      slotBase74 n dst ≤ Sout := by
  have hseg := segBase_le (n := n) (r := 13 + dst.val) (s := 32) (by omega)
  have hlow := low_le_seg n
  have e : slotBase74 n dst = segBase n (13 + dst.val) := rfl
  have h13 : 13 * seg n ≤ segBase n (13 + dst.val) := by
    unfold segBase; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> omega

public theorem reloc37_slot_fit {row : ℕ → List (ℕ × ℕ)} {mr : ℕ} (hmr : mr ≤ n)
    (hT : 2 * glTot row mr ≤ n * (n + 1)) :
    rowListCells (glRows row mr) + n + 1 ≤ seg n := by
  rw [rowListCells_glRows37]
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * (n + 1) + 3 * n + 4 := by ring
  omega

public theorem relocW37_sub_conv31Writes (dst : Fin 10) {C cells : ℕ} (hC : 256 ≤ C)
    (hC' : C + 4 ≤ 469) (hc : cells ≤ seg n) (x : ℕ)
    (hx : relocW37 C (slotBase74 n dst) cells x) : conv31Writes n dst x := by
  unfold relocW37 at hx
  unfold conv31Writes
  rcases hx with h | h
  · right; left; unfold cstackBase; omega
  · right; right; right; left; omega

end Instance

section Cost

@[expose] public def relocCost37 (mr Lt : ℕ) : ℕ := 36 * (mr + 1) + 50 * Lt + 55

@[expose] public def convCallCost37Full (n N mr Ls Lt g : ℕ) : ℕ :=
  (308 * n + 400) + (300 * n + 450 + (44 * N + 43)) + convCore37 n Ls Lt + relocCost37 mr Lt +
    300 * (n + 1 + Lt) + (44 * N + 43) + g

public theorem four_le_lg31_sq (n : ℕ) : 4 ≤ (lg31 n + 1) ^ 2 := by
  have hpos : 0 < lg31 n := by rw [lg31_eq_clog]; exact Nat.clog_pos (by norm_num) (by omega)
  nlinarith

public theorem convCallCost37Full_le {n N mr Ls Lt g : ℕ} (hmr : mr ≤ n) (hg : g ≤ 10000) :
    convCallCost37Full n N mr Ls Lt g ≤
      convCoef37 * (lg31 n + 1) ^ 2 * (1 + n + N + Ls + Lt) := by
  have hQ := four_le_lg31_sq n
  unfold convCallCost37Full convCore37 relocCost37 convCoef37
  generalize (lg31 n + 1) ^ 2 = Q at *
  have e1 : 36100 * Q * (1 + n + N + Ls + Lt) =
      36100 * Q + 36100 * (Q * n) + 36100 * (Q * N) + 36100 * (Q * Ls) + 36100 * (Q * Lt) := by
    ring
  have e2 : Q * (1 + Ls + Lt) = Q + Q * Ls + Q * Lt := by ring
  have a1 : n ≤ Q * n := Nat.le_mul_of_pos_left _ (by omega)
  have a2 : N ≤ Q * N := Nat.le_mul_of_pos_left _ (by omega)
  have a3 : Lt ≤ Q * Lt := Nat.le_mul_of_pos_left _ (by omega)
  rw [e1, e2]
  generalize Q * n = A at *
  generalize Q * N = B at *
  generalize Q * Ls = D at *
  generalize Q * Lt = E at *
  omega

variable {n : ℕ}

public theorem convCall37Full_le_charge (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) {g : ℕ} (hg : g ≤ 10000) :
    convCallCost37Full n (pieceGround74 ctx L p).card (cs33 L I).length
        (∑ v ∈ I, ch31Runs ctx L j p f so v) (∑ v ∈ I, ch31Runs ctx L j p f ta v) g ≤
      conv37Charge convCoef37 2 ctx L j p f I so ta := by
  classical
  have hmr : (cs33 L I).length ≤ n := by
    rw [BeyondImp033Conv.cs33_length]; simpa using Finset.card_le_univ I
  refine (convCallCost37Full_le hmr hg).trans (le_of_eq ?_)
  unfold conv37Charge legPieceCost37
  ring

public theorem convCall37FullRuns_le_charge (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) {k₁ k₂ k₃ k₄ k₅ k₆ g : ℕ}
    (h₁ : k₁ ≤ 308 * n + 400)
    (h₂ : k₂ ≤ 300 * n + 450 + (44 * (pieceGround74 ctx L p).card + 43))
    (h₃ : k₃ ≤ 16400 * ((n + 1) + (Nat.clog 2 (n + 2) + 1) ^ 2 *
      (1 + ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v)))
    (h₄ : k₄ ≤ 36 * ((cs33 L I).length + 1) + 50 * ∑ v ∈ I, ch31Runs ctx L j p f ta v + 55)
    (h₅ : k₅ ≤ 300 * (n + 1 + ∑ v ∈ I, ch31Runs ctx L j p f ta v))
    (h₆ : k₆ ≤ 44 * (pieceGround74 ctx L p).card + 43) (hg : g ≤ 10000) :
    k₁ + k₂ + k₃ + k₄ + k₅ + k₆ + g ≤ conv37Charge convCoef37 2 ctx L j p f I so ta := by
  refine le_trans ?_ (convCall37Full_le_charge ctx L j p f I so ta hg)
  unfold convCallCost37Full convCore37 relocCost37
  rw [lg31_eq_clog]
  omega

end Cost

end BeyondImp037ConvReloc

#print axioms BeyondImp037ConvReloc.canonical_endpoints_le37
#print axioms BeyondImp037ConvReloc.Ls_endpoints_le37
#print axioms BeyondImp037ConvReloc.Lt_endpoints_le37
#print axioms BeyondImp037ConvReloc.conv37_endpoints_sel
#print axioms BeyondImp037ConvReloc.cube_le_word6
#print axioms BeyondImp037ConvReloc.conv37_source_target_widths
#print axioms BeyondImp037ConvReloc.conv37Core_runs_widths
#print axioms BeyondImp037ConvReloc.tRows_eq_glRows37
#print axioms BeyondImp037ConvReloc.glTot_targetRuns37
#print axioms BeyondImp037ConvReloc.rowListCells_glRows37
#print axioms BeyondImp037ConvReloc.glTot_targetRuns37_sel
#print axioms BeyondImp037ConvReloc.runPairWords_flat37
#print axioms BeyondImp037ConvReloc.relocateRows37_spec
#print axioms BeyondImp037ConvReloc.relocateRows37_frameOn
#print axioms BeyondImp037ConvReloc.relocateRows37_tRows
#print axioms BeyondImp037ConvReloc.relocateRows37_realFree
#print axioms BeyondImp037ConvReloc.reloc37_addr
#print axioms BeyondImp037ConvReloc.reloc37_slot_fit
#print axioms BeyondImp037ConvReloc.relocW37_sub_conv31Writes
#print axioms BeyondImp037ConvReloc.four_le_lg31_sq
#print axioms BeyondImp037ConvReloc.convCallCost37Full_le
#print axioms BeyondImp037ConvReloc.convCall37Full_le_charge
#print axioms BeyondImp037ConvReloc.convCall37FullRuns_le_charge
