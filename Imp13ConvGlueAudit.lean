module

public import Imp12ConvEventsRamAudit
public import Imp12CanonTreeRamAudit
public import RowList74Audit
public import Imp13LayoutAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

public theorem gl_countdown_pot {w : ℕ} {slot : ℕ} {body : Stmt}
    (Inv : ℕ → Mem w → Prop) (Φ : ℕ → ℕ) (fits : slot < 2 ^ w)
    (cell : ∀ i m, Inv i m → i < 2 ^ w ∧ m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w i)))
    (step : ∀ i m, Inv (i + 1) m → MemSpec body m (fun k m' ↦ Inv i m' ∧ k + 4 + Φ i ≤ Φ (i + 1)))
    {N : ℕ} {m : Mem w} (start : Inv N m) :
    MemSpec (BaselineAudit.whileCell slot body) m (fun k m' ↦ Inv 0 m' ∧ k ≤ Φ N + 3) := by
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ) Inv id Φ fits
    (fun g m hI ↦ ⟨_, (cell g m hI).2⟩) ?_ start) ?_
  · intro g m v hI hv hz
    obtain ⟨gFits, gCell⟩ := cell g m hI
    cases g with
    | zero =>
      rw [gCell] at hv
      exact absurd (Value.word.inj (Option.some.inj hv)).symm hz
    | succ i =>
      refine MemSpec.mono (step i m hI) ?_
      intro k m' ⟨hI', hk⟩
      exact ⟨i, hI', Nat.lt_succ_self i, hk⟩
  · intro k m' ⟨g', hI', hzero, hk⟩
    obtain ⟨gFits, gCell⟩ := cell g' m' hI'
    have g0 : g' = 0 := by
      by_contra pos
      rw [gCell] at hzero
      exact ofNat_word_ne_zero (Nat.pos_of_ne_zero pos) gFits
        (Value.word.inj (Option.some.inj hzero))
    subst g0
    exact ⟨hI', hk⟩

@[expose] public def glHi (xs : List ℕ) (W i : ℕ) : ℕ := xs.getD i 0 / W

@[expose] public def glLo (xs : List ℕ) (W i : ℕ) : ℕ := xs.getD i 0 % W

public theorem gl_split_keys_eq (xs : List ℕ) (W : ℕ) :
    (List.range xs.length).map (fun i ↦ glHi xs W i * W + glLo xs W i) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, glHi, glLo]
  rw [List.getD_eq_getElem _ _ h2, Nat.mul_comm, Nat.div_add_mod]

@[expose] public def glSplitBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 5))
  (.seq (order74OpCells .div (C + 6) (C + 5) (C + 4))
  (.seq (storeWordDeref (C + 6) (C + 2) 0)
  (.seq (order74OpCells .rem (C + 6) (C + 5) (C + 4))
  (.seq (storeWordDeref (C + 6) (C + 3) 0)
  (.seq (addConstCell (C + 1) (C + 1) 1)
  (.seq (addConstCell (C + 2) (C + 2) 1)
  (.seq (addConstCell (C + 3) (C + 3) 1) (subConstCell C C 1))))))))

@[expose] public def glSplitKeysProgram (C : ℕ) : Stmt := whileCell C (glSplitBody C)

@[expose] public def GlSplitInv {w : ℕ} (C X A B k W : ℕ) (xs : List ℕ) (m : Mem w) (j : ℕ)
    (m' : Mem w) : Prop :=
  j ≤ k ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w j)) ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (X + (k - j)))) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (A + (k - j)))) ∧
  m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (B + (k - j)))) ∧
  m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w W)) ∧
  (∀ i, i < k - j →
    m' (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (glHi xs W i))) ∧
    m' (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (glLo xs W i)))) ∧
  Keeps (C + 7) A (B + k) m m' ∧ Same 0 C m m'

public theorem glSplitKeys_spec {w C X A B k W : ℕ} {xs : List ℕ} {m : Mem w}
    (ctrlA : C + 7 ≤ A) (ctrlX : C + 7 ≤ X) (hiLo : A + k ≤ B) (sep : B + k ≤ X ∨ X + k ≤ A)
    (fitX : X + k < 2 ^ w) (fitB : B + k < 2 ^ w) (Wpos : 0 < W) (WLt : W < 2 ^ w)
    (len : xs.length = k) (xsLt : ∀ x ∈ xs, x < 2 ^ w)
    (keys : PositionWords X xs m)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w X)))
    (hiCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (loCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (WCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w W))) :
    MemSpec (glSplitKeysProgram C) m fun c m' ↦
      (∀ i, i < k → m' (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (glHi xs W i)))) ∧
      (∀ i, i < k → m' (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (glLo xs W i)))) ∧
      Keeps (C + 7) A (B + k) m m' ∧ Same 0 C m m' ∧ c ≤ 63 * k + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 59)
    (GlSplitInv C X A B k W xs m) (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hs, ha, hb, hw, done, f, same⟩
    have tk : k - (j + 1) < k := by omega
    have tl : k - (j + 1) < xs.length := by omega
    have xv : xs.getD (k - (j + 1)) 0 = xs[k - (j + 1)] := List.getD_eq_getElem _ _ tl
    have xLt : xs.getD (k - (j + 1)) 0 < 2 ^ w := by rw [xv]; exact xsLt _ (List.getElem_mem tl)
    have rd : m₁ (BitVec.ofNat w (X + (k - (j + 1)) + 0)) =
        some (.word (BitVec.ofNat w (xs.getD (k - (j + 1)) 0))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (by omega), xv]
      exact keys _ tl
    unfold glSplitBody
    mstep derefWordCell_spec hs rd
    mstep order74DivCells_spec (a := xs.getD (k - (j + 1)) 0) (b := W) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := A + (k - (j + 1))) (by cell_read) (by cell_read)
    mstep order74RemCells_spec (a := xs.getD (k - (j + 1)) 0) (b := W) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := B + (k - (j + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, by cell_read, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show X + (k - (j + 1)) + 1 = X + (k - j) by omega]
    · cell_read [show A + (k - (j + 1)) + 1 = A + (k - j) by omega]
    · cell_read [show B + (k - (j + 1)) + 1 = B + (k - j) by omega]
    · intro i hi
      by_cases hit : i = k - (j + 1)
      · subst hit
        exact ⟨by cell_read [glHi], by cell_read [glLo]⟩
      · obtain ⟨d0, d1⟩ := done i (by omega)
        exact ⟨by cell_read, by cell_read⟩
    · rl_keeps
    · rl_same
  · exact ⟨le_rfl, kCell, by simpa using srcCell, by simpa using hiCell, by simpa using loCell,
      WCell, fun i hi ↦ by omega, Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, -, done, f, same⟩, hc⟩
    exact ⟨fun i hi ↦ (done i (by omega)).1, fun i hi ↦ (done i (by omega)).2, f, same,
      by omega⟩

@[expose] public def glSplitSortOddProgram (C D : ℕ) : Stmt :=
  .seq (glSplitKeysProgram C) (evSortOddProgram D)

public theorem glSplitSortOdd_spec {w C D X A B k W R a b out OB : ℕ} {xs : List ℕ} {m : Mem w}
    (ctrlCD : C + 7 ≤ D) (ctrlA : D + 25 ≤ A) (ctrlX : C + 7 ≤ X) (hiLo : A + k ≤ B)
    (sep : B + k ≤ X ∨ X + k ≤ A) (fitX : X + k < 2 ^ w)
    (hiBelow : A + k + 1 ≤ a) (loBelow : B + k + 1 ≤ a) (bufs : a + k + 3 ≤ b)
    (outAbove : b + k + 2 ≤ out) (oddAbove : out + 3 * k ≤ OB) (fits : OB + k + 1 < 2 ^ w)
    (digits : R ≤ w) (Wpos : 0 < W) (WLt : W < 2 ^ w)
    (len : xs.length = k) (keysFit : ∀ i (h : i < xs.length), xs[i] * k + i < 2 ^ R)
    (keys : PositionWords X xs m)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w X)))
    (hiCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (loCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (WCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w W)))
    (dk : m (BitVec.ofNat w D) = some (.word (BitVec.ofNat w k)))
    (ds : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w W)))
    (dA : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w A)))
    (dB : m (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w B)))
    (dR : m (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w R)))
    (da : m (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w a)))
    (db : m (BitVec.ofNat w (D + 6)) = some (.word (BitVec.ofNat w b)))
    (dout : m (BitVec.ofNat w (D + 7)) = some (.word (BitVec.ofNat w out)))
    (d14 : m (BitVec.ofNat w (D + 14)) = some (.word (BitVec.ofNat w k)))
    (d15 : m (BitVec.ofNat w (D + 15)) = some (.word (BitVec.ofNat w (out + 2 * k))))
    (d16 : m (BitVec.ofNat w (D + 16)) = some (.word (BitVec.ofNat w OB))) :
    MemSpec (glSplitSortOddProgram C D) m fun c m' ↦
      ∃ O : List ℕ, O = (oddPart xs).sort ∧ O.Pairwise (· < ·) ∧
        (∀ y, y ∈ O ↔ y ∈ oddPart xs) ∧ PositionWords OB O m' ∧
        m' (BitVec.ofNat w (D + 24)) = some (.word (BitVec.ofNat w O.length)) ∧
        (∀ i, i < 2 ^ w → C + 7 ≤ i → (i < D ∨ D + 25 ≤ i) → (i < A ∨ OB + k + 1 ≤ i) →
          m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
        Same 0 C m m' ∧ c ≤ 63 * k + (20 * k + 23) * R + 255 * k + 89 := by
  have pow : 2 ^ R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  have xsLt : ∀ x ∈ xs, x < 2 ^ w := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := keysFit i hi
    have : xs[i] ≤ xs[i] * k + i := by
      rcases Nat.eq_zero_or_pos k with h | h
      · omega
      · exact le_trans (Nat.le_mul_of_pos_right _ h) (Nat.le_add_right _ _)
    omega
  unfold glSplitSortOddProgram
  refine MemSpec.bind (glSplitKeys_spec (by omega) ctrlX hiLo sep fitX (by omega) Wpos WLt len
    xsLt keys kCell srcCell hiCell loCell WCell) ?_
  rintro c₁ m₁ ⟨his, los, f1, s1, cost1⟩
  have rd : ∀ i, D ≤ i → i < D + 25 → m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i h1 h2 ↦ f1.read (by omega) (by omega) (Or.inl (by omega))
  have kf : ∀ i, i < k → (glHi xs W i * W + glLo xs W i) * k + i < 2 ^ R := by
    intro i hi
    have e : glHi xs W i * W + glLo xs W i = xs[i]'(by omega) := by
      simp only [glHi, glLo]
      rw [List.getD_eq_getElem _ _ (by omega), Nat.mul_comm, Nat.div_add_mod]
    rw [e]
    exact keysFit i (by omega)
  refine MemSpec.mono (evSortOdd_spec (C := D) (s := W) (hi := glHi xs W) (lo := glLo xs W)
    ctrlA (by omega) hiBelow loBelow bufs outAbove oddAbove fits digits kf
    ((rd D le_rfl (by omega)).trans dk) ((rd _ (by omega) (by omega)).trans ds)
    ((rd _ (by omega) (by omega)).trans dA) ((rd _ (by omega) (by omega)).trans dB)
    ((rd _ (by omega) (by omega)).trans dR) ((rd _ (by omega) (by omega)).trans da)
    ((rd _ (by omega) (by omega)).trans db) ((rd _ (by omega) (by omega)).trans dout)
    ((rd _ (by omega) (by omega)).trans d14) ((rd _ (by omega) (by omega)).trans d15)
    ((rd _ (by omega) (by omega)).trans d16) his los) ?_
  rintro c₂ m₂ ⟨O, hO, ps, hm, pw, lenC, f2, s2, cost2⟩
  have e : (List.range k).map (fun i ↦ glHi xs W i * W + glLo xs W i) = xs := by
    rw [← len]; exact gl_split_keys_eq xs W
  rw [e] at hO hm
  refine ⟨O, hO, ps, hm, pw, lenC, ?_, ?_, ?_⟩
  · intro i fi ci di wi
    rcases di with di | di
    · rw [s2.read fi (by omega) (by omega)]
      exact f1.read fi ci (by omega)
    · rw [f2.read fi di (by omega)]
      exact f1.read fi ci (by omega)
  · exact s1.trans (s2.mono (by omega) (by omega))
  · generalize (20 * k + 23) * R = Y at cost2 ⊢
    omega

@[expose] public def glRows (row : ℕ → List (ℕ × ℕ)) (d : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range d).map row

@[expose] public def glTot (row : ℕ → List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  ((List.range d).map (fun s ↦ (row s).length)).sum

public theorem glRows_length (row : ℕ → List (ℕ × ℕ)) (d : ℕ) : (glRows row d).length = d := by
  simp [glRows]

public theorem glRows_succ (row : ℕ → List (ℕ × ℕ)) (d : ℕ) :
    glRows row (d + 1) = glRows row d ++ [row d] := by
  simp [glRows, List.range_succ]

public theorem glRows_getElem (row : ℕ → List (ℕ × ℕ)) {d s : ℕ} (h : s < (glRows row d).length) :
    (glRows row d)[s] = row s := by
  simp [glRows]

public theorem glTot_succ (row : ℕ → List (ℕ × ℕ)) (d : ℕ) :
    glTot row (d + 1) = glTot row d + (row d).length := by
  simp [glTot, List.range_succ]

public theorem glTot_mono (row : ℕ → List (ℕ × ℕ)) {d e : ℕ} (h : d ≤ e) :
    glTot row d ≤ glTot row e := by
  induction e with
  | zero => obtain rfl : d = 0 := by omega
            exact le_rfl
  | succ e ih =>
    rcases Nat.lt_or_ge d (e + 1) with lt | ge
    · have := ih (by omega); rw [glTot_succ]; omega
    · obtain rfl : d = e + 1 := by omega
      exact le_rfl

public theorem glRows_runsBefore (row : ℕ → List (ℕ × ℕ)) (d : ℕ) :
    runsBefore (glRows row d) (glRows row d).length = glTot row d := by
  rw [runsBefore_length]
  simp [glRows, glTot, List.map_map, Function.comp_def]

public theorem glRows_cells (row : ℕ → List (ℕ × ℕ)) (M : ℕ) :
    rowListCells (glRows row M) = M + 1 + 3 * glTot row M := by
  unfold rowListCells
  rw [glRows_runsBefore, glRows_length]

@[expose] public def glCopyBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 13) 0 (C + 7))
  (.seq (derefWordCell (C + 13) 1 (C + 8))
  (.seq (rowListAppend C)
  (.seq (addConstCell (C + 13) (C + 13) 2) (subConstCell (C + 12) (C + 12) 1))))

@[expose] public def glCopyRowsProgram (C : ℕ) : Stmt :=
  .seq (rowListInit C) (.seq (copyWordCell (C + 5) (C + 12)) (whileCell (C + 12) (glCopyBody C)))

@[expose] public def GlCopyInv {w : ℕ} (C D HD M DE : ℕ) (row : ℕ → List (ℕ × ℕ)) (m : Mem w)
    (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ M ∧
  m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (HD + 2 * (M - i)))) ∧
  m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w D)) ∧
  m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w M)) ∧
  m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (M - i))) ∧
  RowListBuild74 m' D M (glRows row (M - i)) ∧ Keeps (C + 14) D DE m m' ∧ Same 0 C m m'

public theorem glCopyRows_spec {w C D HD M : ℕ} {ptr : ℕ → ℕ} {row : ℕ → List (ℕ × ℕ)}
    {m : Mem w}
    (ctrlD : C + 14 ≤ D) (ctrlH : C + 14 ≤ HD)
    (fitD : D + M + 1 + 3 * glTot row M < 2 ^ w) (fitH : HD + 2 * M < 2 ^ w)
    (headSep : D + M + 1 + 3 * glTot row M ≤ HD ∨ HD + 2 * M ≤ D)
    (rowAt : ∀ s, s < M → C + 14 ≤ ptr s ∧
      (D + M + 1 + 3 * glTot row M ≤ ptr s ∨ ptr s + 3 * (row s).length ≤ D) ∧
      ptr s + 3 * (row s).length < 2 ^ w)
    (heads : ∀ s, s < M →
      m (BitVec.ofNat w (HD + 2 * s)) = some (.word (BitVec.ofNat w (ptr s))) ∧
      m (BitVec.ofNat w (HD + 2 * s + 1)) = some (.word (BitVec.ofNat w (row s).length)))
    (data : ∀ s, s < M → RunPairWords m (ptr s) (row s))
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w D)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w M)))
    (hCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w HD))) :
    MemSpec (glCopyRowsProgram C) m fun c m' ↦
      RowList74 m' D (glRows row M) ∧
      Keeps (C + 14) D (D + rowListCells (glRows row M)) m m' ∧ Same 0 C m m' ∧
      c ≤ 50 * glTot row M + 101 * M + 25 := by
  set DE := D + M + 1 + 3 * glTot row M with hDE
  unfold glCopyRowsProgram
  refine MemSpec.bind (rowListInit_spec (k := M) (by omega) (by omega) bCell kCell) ?_
  rintro c₀ m₀ ⟨list0, b0, k0, i0, f0, s0, hc0⟩
  subst hc0
  mstep copyWordCell_spec k0
  have keep0 : Keeps (C + 14) D DE m (cellUpdate m₀ (C + 12) (.word (BitVec.ofNat w M))) := by
    have := f0.mono (c' := C + 14) (lo' := D) (hi' := DE) (by omega) le_rfl (by omega)
    rl_keeps
  have hc13 : m₀ (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w HD)) := by
    rw [f0.read (by omega) (by omega) (Or.inl (by omega))]; exact hCell
  refine MemSpec.mono (gl_countdown_pot (GlCopyInv C D HD M DE row m)
    (fun i ↦ 101 * i + 50 * (glTot row M - glTot row (M - i))) (by omega) ?_ ?_ (N := M) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, c12, c13, c4, c5, c6, list, f, same⟩
    set d := M - (i + 1) with hd
    have dM : d < M := by omega
    have hdi : M - i = d + 1 := by omega
    obtain ⟨pLo, pSep, pFit⟩ := rowAt d dM
    obtain ⟨h0, h1⟩ := heads d dM
    have tot1 := glTot_succ row d
    have totM := glTot_mono row (show d + 1 ≤ M by omega)
    have r0 : m₁ (BitVec.ofNat w (HD + 2 * d + 0)) = some (.word (BitVec.ofNat w (ptr d))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (by omega)]; exact h0
    have r1 : m₁ (BitVec.ofNat w (HD + 2 * d + 1)) =
        some (.word (BitVec.ofNat w (row d).length)) := by
      rw [f.read (by omega) (by omega) (by omega)]; exact h1
    rw [show HD + 2 * (M - (i + 1)) = HD + 2 * d by rfl] at c13
    unfold glCopyBody
    mstep derefWordCell_spec c13 r0
    mstep derefWordCell_spec (p := HD + 2 * d) (by cell_read) (by have := r1; cell_read)

    have srcSame : Same (ptr d) (ptr d + 3 * (row d).length) m
        (cellUpdate (cellUpdate m₁ (C + 7) (.word (BitVec.ofNat w (ptr d)))) (C + 8)
          (.word (BitVec.ofNat w (row d).length))) := by
      have := f.same (a := ptr d) (b := ptr d + 3 * (row d).length) (by omega) (by omega)
      rl_same
    have src := runPairWords_of_same (data d dM) srcSame (by omega)
    have listD : RowListBuild74 (cellUpdate (cellUpdate m₁ (C + 7)
        (.word (BitVec.ofNat w (ptr d)))) (C + 8) (.word (BitVec.ofNat w (row d).length)))
        D M (glRows row d) := by
      exact list.of_same (by rl_same)
    have rb := glRows_runsBefore row d
    have rl := glRows_length row d
    have room : (glRows row d).length < M := by omega
    have appSpec : MemSpec (rowListAppend C) (cellUpdate (cellUpdate m₁ (C + 7)
        (.word (BitVec.ofNat w (ptr d)))) (C + 8) (.word (BitVec.ofNat w (row d).length)))
        fun c m' ↦
      RowListBuild74 m' D M (glRows row d ++ [row d]) ∧ RunPairWords m' (ptr d) (row d) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w D)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w M)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w ((glRows row d).length + 1))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (ptr d))) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (row d).length)) ∧
      Keeps (C + 12) (D + (glRows row d).length + 1)
        (D + M + 1 + 3 * (runsBefore (glRows row d) (glRows row d).length + (row d).length))
        (cellUpdate (cellUpdate m₁ (C + 7) (.word (BitVec.ofNat w (ptr d)))) (C + 8)
          (.word (BitVec.ofNat w (row d).length))) m' ∧
      Same 0 C (cellUpdate (cellUpdate m₁ (C + 7) (.word (BitVec.ofNat w (ptr d)))) (C + 8)
          (.word (BitVec.ofNat w (row d).length))) m' ∧
      c ≤ 50 * (row d).length + 71 := by
      rcases pSep with above | below
      · exact rowListAppend_spec_above (by omega) (by rw [rb]; omega) room pFit listD src
          (by cell_read) (by cell_read) (by rw [rl]; cell_read) (by cell_read)
          (by cell_read)
      · exact rowListAppend_spec_below (by omega) below room (by rw [rb]; omega) listD src
          (by cell_read) (by cell_read) (by rw [rl]; cell_read) (by cell_read)
          (by cell_read)
    refine MemSpec.bind appSpec ?_
    rintro c₃ m₃ ⟨list3, -, a4, a5, a6, -, -, f3, s3, hc3⟩
    have k12 : m₃ (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w (i + 1))) := by
      rw [f3.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
    have k13 : m₃ (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (HD + 2 * d))) := by
      rw [f3.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
    mstep addConstCell_spec k13
    mlast subConstCell_spec (by cell_read)
    have eTot : glTot row (M - i) = glTot row d + (row d).length := by rw [hdi, tot1]
    have mTot : glTot row (M - i) ≤ glTot row M := glTot_mono row (by omega)
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, by cell_read, by cell_read, ?_, ?_,
      ?_, ?_⟩, ?_⟩
    · cell_read [show HD + 2 * d + 2 = HD + 2 * (M - i) by omega]
    · rw [hdi]; have := a6; rw [rl] at this; cell_read
    · rw [hdi, glRows_succ]
      exact list3.of_same (by rl_same)
    · have f3' := f3.mono (c' := C + 14) (lo' := D) (hi' := DE) (by omega) (by omega)
        (by rw [rb]; omega)
      have fA : Keeps (C + 14) D DE m (cellUpdate (cellUpdate m₁ (C + 7)
          (.word (BitVec.ofNat w (ptr d)))) (C + 8) (.word (BitVec.ofNat w (row d).length))) := by
        rl_keeps
      have := fA.trans f3'
      rl_keeps
    · have sA : Same 0 C m (cellUpdate (cellUpdate m₁ (C + 7)
          (.word (BitVec.ofNat w (ptr d)))) (C + 8) (.word (BitVec.ofNat w (row d).length))) := by
        rl_same
      have := sA.trans s3
      rl_same
    · omega
  · refine ⟨le_rfl, by cell_read, ?_, by cell_read, by cell_read, ?_, ?_, keep0, ?_⟩
    · cell_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    · cell_read [Nat.sub_self]
    · rw [Nat.sub_self]
      exact list0.of_same (by rl_same)
    · have := s0
      rl_same
  · rintro c m' ⟨⟨-, -, -, -, -, -, list, f, same⟩, hc⟩
    rw [Nat.sub_zero] at list
    refine ⟨?_, f.mono le_rfl le_rfl (by rw [glRows_cells]; omega), same, ?_⟩
    · show RowListBuild74 m' D (glRows row M).length (glRows row M)
      rw [glRows_length]; exact list
    · simp only [Nat.sub_self] at hc
      have : glTot row 0 = 0 := by simp [glTot]
      omega

@[expose] public noncomputable def glDecRow (T : ℕ → Finset ℕ) (s : ℕ) : List (ℕ × ℕ) :=
  (starts (T s)).sort.map (fun p => (p, gapAfter (T s) p))

public theorem gl_evRowStart_mono (key : ℕ → ℕ) (W P : ℕ) {a b : ℕ} (h : a ≤ b) :
    evRowStart key W P a ≤ evRowStart key W P b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with lt | ge
    · have := ih (by omega); rw [evRowStart_succ]; omega
    · obtain rfl : a = b + 1 := by omega
      exact le_rfl

public theorem glTot_eq_evRowStart {row : ℕ → List (ℕ × ℕ)} {key : ℕ → ℕ} {W P M : ℕ}
    (cnt : ∀ s, s < M → (row s).length = evRowCount key W P s) :
    ∀ d, d ≤ M → glTot row d = evRowStart key W P d := by
  intro d
  induction d with
  | zero => intro _; simp [glTot, evRowStart]
  | succ d ih =>
    intro hd
    rw [glTot_succ, evRowStart_succ, ih (by omega), cnt d (by omega)]

@[expose] public def glDecodeCopyProgram (E C : ℕ) : Stmt :=
  .seq (decodeRowsProgram E) (glCopyRowsProgram C)

public theorem glDecodeCopy_spec {w C E K L HD OR M W D : ℕ} {key : ℕ → ℕ} {m : Mem w}
    {l : List ℕ} {T : ℕ → Finset ℕ}
    (ctrlCE : C + 14 ≤ E) (ctrl : E + 13 ≤ K) (keysBelow : K + L ≤ HD)
    (headBelow : HD + 2 * M ≤ OR) (fits : OR + 3 * (L / 2) < 2 ^ w) (Wpos : 0 < W)
    (WLt : W < 2 ^ w) (keyLt : ∀ r, r < L → key r < 2 ^ w)
    (sorted : ((List.range L).map key).Pairwise (· < ·))
    (members : ∀ x, x ∈ (List.range L).map key ↔ x ∈ oddPart l)
    (rowLt : ∀ r, r < L → key r / W < M)
    (rows : ∀ s, s < M → rowSlice W s (oddPart l) = bd (T s))
    (keys : ∀ r, r < L → m (BitVec.ofNat w (K + r)) = some (.word (BitVec.ofNat w (key r))))
    (ctrlD : C + 14 ≤ D) (fitD : D + M + 1 + 3 * (L / 2) < 2 ^ w)
    (sep : D + M + 1 + 3 * (L / 2) ≤ HD ∨ OR + 3 * (L / 2) ≤ D)
    (MCell : m (BitVec.ofNat w (E + 1)) = some (.word (BitVec.ofNat w M)))
    (LCell : m (BitVec.ofNat w (E + 2)) = some (.word (BitVec.ofNat w L)))
    (KCell : m (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w K)))
    (WCell : m (BitVec.ofNat w (E + 4)) = some (.word (BitVec.ofNat w W)))
    (HDCell : m (BitVec.ofNat w (E + 5)) = some (.word (BitVec.ofNat w HD)))
    (ORCell : m (BitVec.ofNat w (E + 6)) = some (.word (BitVec.ofNat w OR)))
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w D)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w M)))
    (hCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w HD))) :
    MemSpec (glDecodeCopyProgram E C) m fun c m' ↦
      RowList74 m' D (glRows (glDecRow T) M) ∧
      (∀ s, s < M → CanonicalRuns (glDecRow T s) ∧ runSet (glDecRow T s) = (T s : Set ℕ)) ∧
      rowListCells (glRows (glDecRow T) M) ≤ M + 1 + 3 * (L / 2) ∧
      (∀ i, i < 2 ^ w → C + 14 ≤ i → (i < E ∨ E + 13 ≤ i) → (i < HD ∨ OR + 3 * (L / 2) ≤ i) →
        (i < D ∨ D + rowListCells (glRows (glDecRow T) M) ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      Same 0 C m m' ∧ c ≤ 164 * M + 155 * (L / 2) + 75 := by
  unfold glDecodeCopyProgram
  refine MemSpec.bind (decodeRowsProgram_spec ctrl keysBelow headBelow fits Wpos WLt keyLt
    (fun u hu => rowLt (2 * u) (by omega)) keys MCell LCell KCell WCell HDCell ORCell) ?_
  rintro c₁ m₁ ⟨runsOut, heads, f1, s1, cost1⟩
  have dec : ∀ s, s < M →
      RunPairWords m₁ (OR + 3 * evRowStart key W (L / 2) s) (glDecRow T s) ∧
        evRowCount key W (L / 2) s = (starts (T s)).card ∧
        CanonicalRuns (glDecRow T s) ∧ runSet (glDecRow T s) = (T s : Set ℕ) :=
    fun s hs ↦ evDecode_bd Wpos WLt sorted members rowLt rows runsOut hs
  have lenRow : ∀ s, s < M → (glDecRow T s).length = evRowCount key W (L / 2) s := by
    intro s hs
    rw [(dec s hs).2.1, glDecRow, List.length_map, Finset.length_sort]
  have tot := glTot_eq_evRowStart lenRow M le_rfl
  have startM := evRowStart_le key W (L / 2) M
  have cellsLe : rowListCells (glRows (glDecRow T) M) ≤ M + 1 + 3 * (L / 2) := by
    rw [glRows_cells, tot]; omega
  have rd : ∀ i, C ≤ i → i < C + 14 → m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i h1 h2 ↦ s1.read (by omega) (by omega) (by omega)
  refine MemSpec.mono (glCopyRows_spec (D := D) (HD := HD) (M := M)
    (ptr := fun s ↦ OR + 3 * evRowStart key W (L / 2) s) (row := glDecRow T)
    ctrlD (by omega) (by rw [tot]; omega) (by omega) (by rw [tot]; omega) ?_ ?_
    (fun s hs ↦ (dec s hs).1) ((rd _ (by omega) (by omega)).trans bCell)
    ((rd _ (by omega) (by omega)).trans kCell) ((rd _ (by omega) (by omega)).trans hCell)) ?_
  · intro s hs
    have e1 := evRowStart_succ key W (L / 2) s
    have e2 := gl_evRowStart_mono key W (L / 2) (show s + 1 ≤ M by omega)
    have e3 := lenRow s hs
    refine ⟨by omega, ?_, by omega⟩
    rcases sep with h | h
    · left; rw [tot]; omega
    · right; omega
  · intro s hs
    obtain ⟨h0, h1⟩ := heads s hs
    exact ⟨h0, by rw [lenRow s hs]; exact h1⟩
  · rintro c₂ m₂ ⟨list, f2, s2, cost2⟩
    refine ⟨list, fun s hs ↦ ⟨(dec s hs).2.2.1, (dec s hs).2.2.2⟩, cellsLe, ?_,
      (s1.mono le_rfl (by omega)).trans s2, ?_⟩
    · intro i fi ci ei hi di
      rw [f2.read fi ci di]
      rcases ei with ei | ei
      · exact s1.read fi (by omega) ei
      · exact f1.read fi ei hi
    · rw [tot] at cost2
      omega

@[expose] public def glInnerBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 3) 0 (C + 5))
  (.seq (order74OpCells .add (C + 6) (C + 2) (C + 5))
  (.seq (derefWordCell (C + 6) 0 (C + 7))
  (.seq (storeWordDeref (C + 7) (C + 4) 0)
  (.seq (addConstCell (C + 4) (C + 4) 1)
  (.seq (addConstCell (C + 3) (C + 3) 1) (subConstCell (C + 1) (C + 1) 1))))))

@[expose] public def glOuterBody (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 9) (C + 1))
  (.seq (copyWordCell (C + 12) (C + 3))
  (.seq (whileCell (C + 1) (glInnerBody C))
  (.seq (bumpCell (C + 2) (C + 2) (C + 10) 1) (subConstCell C C 1))))

@[expose] public def glTableGatherProgram (C : ℕ) : Stmt :=
  iteCell (C + 9) (.prim (.wordConst 7 0))
    (.seq (copyWordCell (C + 8) C)
    (.seq (copyWordCell (C + 11) (C + 2))
    (.seq (copyWordCell (C + 13) (C + 4)) (whileCell C (glOuterBody C)))))

@[expose] public def GlInnerInv {w : ℕ} (C P CA Tb n M q a : ℕ) (val : ℕ → ℕ → ℕ)
    (cen : ℕ → ℕ) (m₁ : Mem w) (j : ℕ) (m' : Mem w) : Prop :=
  j ≤ M ∧
  m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w j)) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (P + a * n))) ∧
  m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (CA + (M - j)))) ∧
  m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (Tb + (a * M + (M - j))))) ∧
  (∀ s, s < M - j →
    m' (BitVec.ofNat w (Tb + (a * M + s))) = some (.word (BitVec.ofNat w (val a (cen s))))) ∧
  Keeps (C + 14) (Tb + a * M) (Tb + q * M) m₁ m' ∧ Same 0 (C + 1) m₁ m' ∧
  Same (C + 8) (C + 14) m₁ m'

private theorem gl_row_le {a q M : ℕ} (ha : a < q) : a * M + M ≤ q * M := by
  have := Nat.mul_le_mul_right M (show a + 1 ≤ q by omega)
  rwa [Nat.succ_mul] at this

private theorem gl_entry_lt {a q n c : ℕ} (ha : a < q) (hc : c < n) : a * n + c < q * n := by
  have := gl_row_le (M := n) ha
  omega

public theorem glInnerBody_spec {w C P CA Tb n M q a j : ℕ} {val : ℕ → ℕ → ℕ} {cen : ℕ → ℕ}
    {m₁ m₂ : Mem w}
    (ctrlP : C + 14 ≤ P) (ctrlA : C + 14 ≤ CA) (ctrlT : C + 14 ≤ Tb)
    (fitP : P + q * n < 2 ^ w) (fitA : CA + M < 2 ^ w) (fitT : Tb + q * M < 2 ^ w)
    (sepP : Tb + q * M ≤ P ∨ P + q * n ≤ Tb) (sepA : Tb + q * M ≤ CA ∨ CA + M ≤ Tb)
    (ha : a < q) (cenLt : ∀ s, s < M → cen s < n)
    (tab : ∀ c, c < n →
      m₁ (BitVec.ofNat w (P + a * n + c)) = some (.word (BitVec.ofNat w (val a c))))
    (cens : ∀ s, s < M → m₁ (BitVec.ofNat w (CA + s)) = some (.word (BitVec.ofNat w (cen s))))
    (inv : GlInnerInv C P CA Tb n M q a val cen m₁ (j + 1) m₂) :
    MemSpec (glInnerBody C) m₂ fun k m' ↦
      GlInnerInv C P CA Tb n M q a val cen m₁ j m' ∧ k ≤ 46 := by
  obtain ⟨hj, c1, c2, c3, c4, done, f, s0, s8⟩ := inv
  set s := M - (j + 1) with hs
  have sM : s < M := by omega
  have row := gl_row_le (M := M) ha
  have cs := cenLt s sM
  have ent := gl_entry_lt (n := n) ha cs
  have rc : m₂ (BitVec.ofNat w (CA + s + 0)) = some (.word (BitVec.ofNat w (cen s))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega) (by omega)]; exact cens s sM
  have rt : m₂ (BitVec.ofNat w (P + a * n + cen s + 0)) =
      some (.word (BitVec.ofNat w (val a (cen s)))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega) (by omega)]; exact tab _ cs
  unfold glInnerBody
  mstep derefWordCell_spec c3 rc
  mstep order74AddCells_spec (a := P + a * n) (b := cen s) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P + a * n + cen s) (by cell_read) (by have := rt; cell_read)
  mstep storeWordDeref_spec (p := Tb + (a * M + s)) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], by cell_read, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by omega⟩
  · cell_read [show CA + s + 1 = CA + (M - j) by omega]
  · cell_read [show Tb + (a * M + s) + 1 = Tb + (a * M + (M - j)) by omega]
  · intro t ht
    by_cases hts : t = s
    · subst hts; cell_read
    · have := done t (by omega)
      cell_read
  · rl_keeps
  · rl_same
  · rl_same

public theorem glInner_spec {w C P CA Tb n M q a : ℕ} {val : ℕ → ℕ → ℕ} {cen : ℕ → ℕ}
    {m₁ : Mem w}
    (ctrlP : C + 14 ≤ P) (ctrlA : C + 14 ≤ CA) (ctrlT : C + 14 ≤ Tb)
    (fitP : P + q * n < 2 ^ w) (fitA : CA + M < 2 ^ w) (fitT : Tb + q * M < 2 ^ w)
    (sepP : Tb + q * M ≤ P ∨ P + q * n ≤ Tb) (sepA : Tb + q * M ≤ CA ∨ CA + M ≤ Tb)
    (ha : a < q) (cenLt : ∀ s, s < M → cen s < n)
    (tab : ∀ c, c < n →
      m₁ (BitVec.ofNat w (P + a * n + c)) = some (.word (BitVec.ofNat w (val a c))))
    (cens : ∀ s, s < M → m₁ (BitVec.ofNat w (CA + s)) = some (.word (BitVec.ofNat w (cen s))))
    (start : GlInnerInv C P CA Tb n M q a val cen m₁ M m₁) :
    MemSpec (whileCell (C + 1) (glInnerBody C)) m₁ fun k m' ↦
      GlInnerInv C P CA Tb n M q a val cen m₁ 0 m' ∧ k ≤ 50 * M + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 46)
    (GlInnerInv C P CA Tb n M q a val cen m₁) (by omega) ?_ ?_ (N := M) start) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · intro j m₂ inv
    exact glInnerBody_spec ctrlP ctrlA ctrlT fitP fitA fitT sepP sepA ha cenLt tab cens inv
  · rintro k m' ⟨inv, hk⟩
    exact ⟨inv, by omega⟩

@[expose] public def GlOuterInv {w : ℕ} (C P Tb n M q : ℕ) (val : ℕ → ℕ → ℕ) (cen : ℕ → ℕ)
    (m : Mem w) (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ q ∧
  m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (P + (q - i) * n))) ∧
  m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (Tb + (q - i) * M))) ∧
  (∀ a, a < q - i → ∀ s, s < M →
    m' (BitVec.ofNat w (Tb + (a * M + s))) = some (.word (BitVec.ofNat w (val a (cen s))))) ∧
  Keeps (C + 14) Tb (Tb + q * M) m m' ∧ Same 0 C m m' ∧ Same (C + 8) (C + 14) m m'

public theorem glOuterBody_spec {w C P CA Tb n M q i : ℕ} {val : ℕ → ℕ → ℕ} {cen : ℕ → ℕ}
    {m m₁ : Mem w}
    (ctrlP : C + 14 ≤ P) (ctrlA : C + 14 ≤ CA) (ctrlT : C + 14 ≤ Tb)
    (fitP : P + q * n < 2 ^ w) (fitA : CA + M < 2 ^ w) (fitT : Tb + q * M < 2 ^ w)
    (sepP : Tb + q * M ≤ P ∨ P + q * n ≤ Tb) (sepA : Tb + q * M ≤ CA ∨ CA + M ≤ Tb)
    (cenLt : ∀ s, s < M → cen s < n)
    (tab : ∀ a, a < q → ∀ c, c < n →
      m (BitVec.ofNat w (P + a * n + c)) = some (.word (BitVec.ofNat w (val a c))))
    (cens : ∀ s, s < M → m (BitVec.ofNat w (CA + s)) = some (.word (BitVec.ofNat w (cen s))))
    (MCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w M)))
    (nCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w n)))
    (CACell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w CA)))
    (inv : GlOuterInv C P Tb n M q val cen m (i + 1) m₁) :
    MemSpec (glOuterBody C) m₁ fun k m' ↦
      GlOuterInv C P Tb n M q val cen m i m' ∧ k ≤ 50 * M + 25 := by
  obtain ⟨hi, c0, c2, c4, done, f, s0, s8⟩ := inv
  set a := q - (i + 1) with hA
  have ha : a < q := by omega
  have hqi : q - i = a + 1 := by omega
  have row := gl_row_le (M := M) ha
  have r9 : m₁ (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w M)) := by
    rw [s8.read (by omega) (by omega) (by omega)]; exact MCell
  have r12 : m₁ (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w CA)) := by
    rw [s8.read (by omega) (by omega) (by omega)]; exact CACell
  unfold glOuterBody
  mstep copyWordCell_spec r9
  mstep copyWordCell_spec (by cell_read)
  set m₂ := cellUpdate (cellUpdate m₁ (C + 1) (.word (BitVec.ofNat w M))) (C + 3)
    (.word (BitVec.ofNat w CA)) with hm₂
  have tab₂ : ∀ c, c < n →
      m₂ (BitVec.ofNat w (P + a * n + c)) = some (.word (BitVec.ofNat w (val a c))) := by
    intro c hc
    have ent := gl_entry_lt (n := n) ha hc
    have := (f.read (i := P + a * n + c) (by omega) (by omega) (by omega)).trans (tab a ha c hc)
    rw [hm₂]; cell_read
  have cens₂ : ∀ s, s < M →
      m₂ (BitVec.ofNat w (CA + s)) = some (.word (BitVec.ofNat w (cen s))) := by
    intro s hs
    have := (f.read (i := CA + s) (by omega) (by omega) (by omega)).trans (cens s hs)
    rw [hm₂]; cell_read
  have start : GlInnerInv C P CA Tb n M q a val cen m₂ M m₂ := by
    refine ⟨le_rfl, by rw [hm₂]; cell_read, ?_, ?_, ?_, fun s hs ↦ by omega,
      Keeps.refl _ _ _ _, Same.refl _ _ _, Same.refl _ _ _⟩
    · rw [hm₂]; cell_read
    · rw [hm₂]; cell_read [Nat.sub_self]
    · rw [hm₂]; cell_read [Nat.sub_self, show (q - (i + 1)) * M = a * M by rfl]
  refine MemSpec.bind (glInner_spec ctrlP ctrlA ctrlT fitP fitA fitT sepP sepA ha cenLt tab₂ cens₂
    start) ?_
  rintro k₃ m₃ ⟨⟨-, i1, i2, -, i4, idone, if3, is0, is8⟩, hk₃⟩
  have r10 : m₃ (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w n)) := by
    rw [is8.read (by omega) (by omega) (by omega), hm₂]
    have := (s8.read (i := C + 10) (by omega) (by omega) (by omega)).trans nCell
    cell_read
  have r0 : m₃ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (i + 1))) := by
    rw [is0.read (by omega) (by omega) (by omega), hm₂]; cell_read
  mstep bumpCell_spec (mult := 1) i2 r10
  mlast subConstCell_spec (by cell_read)
  refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [show P + (q - i) * n = P + a * n + 1 * n by rw [hqi]; ring]; cell_read
  · rw [show Tb + (q - i) * M = Tb + (a * M + (M - 0)) by rw [hqi, Nat.sub_zero]; ring]
    cell_read
  · intro a' ha' s hs
    by_cases haa : a' = a
    · subst haa
      have := idone s (by omega)
      cell_read
    · have lt : a' < a := by omega
      have row' := gl_row_le (M := M) lt
      have e := done a' (by omega) s hs
      have k3 := if3.read (i := Tb + (a' * M + s)) (by omega) (by omega) (Or.inl (by omega))
      have k2 : m₂ (BitVec.ofNat w (Tb + (a' * M + s))) =
          m₁ (BitVec.ofNat w (Tb + (a' * M + s))) := by
        rw [hm₂]; cell_read
      have := k3.trans (k2.trans e)
      cell_read
  · have f2 : Keeps (C + 14) Tb (Tb + q * M) m m₂ := by rw [hm₂]; rl_keeps
    have := f2.trans (if3.mono le_rfl (by omega) le_rfl)
    rl_keeps
  · have s2 : Same 0 C m m₂ := by rw [hm₂]; rl_same
    have := s2.trans (is0.mono le_rfl (by omega))
    rl_same
  · have s2 : Same (C + 8) (C + 14) m m₂ := by rw [hm₂]; rl_same
    have := s2.trans is8
    rl_same

public theorem glTableGather_spec {w C P CA Tb n M q : ℕ} {val : ℕ → ℕ → ℕ} {cen : ℕ → ℕ}
    {m : Mem w}
    (ctrlP : C + 14 ≤ P) (ctrlA : C + 14 ≤ CA) (ctrlT : C + 14 ≤ Tb)
    (fitP : P + q * n < 2 ^ w) (fitA : CA + M < 2 ^ w) (fitT : Tb + q * M < 2 ^ w)
    (sepP : Tb + q * M ≤ P ∨ P + q * n ≤ Tb) (sepA : Tb + q * M ≤ CA ∨ CA + M ≤ Tb)
    (qFits : q < 2 ^ w) (cenLt : ∀ s, s < M → cen s < n)
    (tab : ∀ a, a < q → ∀ c, c < n →
      m (BitVec.ofNat w (P + a * n + c)) = some (.word (BitVec.ofNat w (val a c))))
    (cens : ∀ s, s < M → m (BitVec.ofNat w (CA + s)) = some (.word (BitVec.ofNat w (cen s))))
    (qCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w q)))
    (MCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w M)))
    (nCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w n)))
    (PCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w P)))
    (CACell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w CA)))
    (TbCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w Tb))) :
    MemSpec (glTableGatherProgram C) m fun k m' ↦
      (∀ a, a < q → ∀ s, s < M →
        m' (BitVec.ofNat w (Tb + (a * M + s))) = some (.word (BitVec.ofNat w (val a (cen s))))) ∧
      Keeps (C + 14) Tb (Tb + q * M) m m' ∧ Same 0 C m m' ∧ k ≤ 79 * (q * M) + 18 := by
  unfold glTableGatherProgram
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    refine MemSpec.iteCell_zero (by simpa using MCell) ?_ (by omega)
    refine MemSpec.mono (wordConst_spec 7 (by omega)) ?_
    rintro k m' ⟨hk, rfl⟩
    exact ⟨fun a _ s hs ↦ absurd hs (by omega), Keeps.refl _ _ _ _, Same.refl _ _ _, by omega⟩
  · have Mfits : M < 2 ^ w := by
      have : M ≤ q * M ∨ q = 0 := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact Or.inr h
        · exact Or.inl (Nat.le_mul_of_pos_left M h)
      omega
    refine MemSpec.iteCell_nonzero MCell (ofNat_word_ne_zero hM Mfits) ?_ (by omega)
    mstep copyWordCell_spec qCell
    mstep copyWordCell_spec (by cell_read)
    mstep copyWordCell_spec (by cell_read)
    refine MemSpec.mono (MemSpec.countdown_const (c := 50 * M + 25)
      (GlOuterInv C P Tb n M q val cen m) (by omega) ?_ ?_ (N := q) ?_) ?_
    · rintro i m' ⟨hi, hc, -⟩
      exact ⟨by omega, hc⟩
    · intro i m₁ inv
      exact glOuterBody_spec ctrlP ctrlA ctrlT fitP fitA fitT sepP sepA cenLt tab cens MCell nCell
        CACell inv
    · refine ⟨le_rfl, by cell_read, ?_, ?_, fun a ha ↦ by omega, by rl_keeps, by rl_same,
        by rl_same⟩
      · cell_read [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      · cell_read [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · rintro k m' ⟨⟨-, -, -, -, done, f, s0, -⟩, hk⟩
      refine ⟨fun a ha s hs ↦ done a (by omega) s hs, f, s0, ?_⟩
      have e : (50 * M + 25 + 4) * q = 50 * (q * M) + 29 * q := by ring
      have hq : q ≤ q * M := Nat.le_mul_of_pos_right q hM
      omega

@[expose] public def glBitN {q n : ℕ} (bit : Fin q → Fin n → Bool) (a c : ℕ) : Bool :=
  if h : a < q ∧ c < n then bit ⟨a, h.1⟩ ⟨c, h.2⟩ else false

@[expose] public def glGatherT (M : ℕ) (bit : ℕ → ℕ → Bool) (cen : ℕ → ℕ) (t : ℕ) : Bool :=
  bit (t / M) (cen (t % M))

public theorem glGatherT_entry {M a s : ℕ} (bit : ℕ → ℕ → Bool) (cen : ℕ → ℕ) (hs : s < M) :
    glGatherT M bit cen (a * M + s) = bit a (cen s) := by
  have hM : 0 < M := by omega
  unfold glGatherT
  rw [show a * M + s = s + M * a by ring, Nat.add_mul_div_left _ _ hM, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, Nat.zero_add]

public theorem glGatherT_repTableOk {α : Type*} [DecidableEq α] {q n M : ℕ}
    {bit : ℕ → ℕ → Bool} {cen : ℕ → ℕ} {rv : ℕ → α} {G : ℕ → Finset α}
    (cenLt : ∀ s, s < M → cen s < n)
    (hsem : ∀ a, a < q → ∀ c, c < n → bit a c = decide (rv a ∈ G c)) :
    RepTableOk (glGatherT M bit cen) M q rv (fun s ↦ G (cen s)) := by
  intro a ha s hs
  rw [glGatherT_entry bit cen hs, hsem a ha _ (cenLt s hs)]

public theorem glTableGather_bits_spec {w C P CA Tb n M q : ℕ} {bit : Fin q → Fin n → Bool}
    {cen : ℕ → ℕ} {m : Mem w}
    (ctrlP : C + 14 ≤ P) (ctrlA : C + 14 ≤ CA) (ctrlT : C + 14 ≤ Tb)
    (fitP : P + q * n < 2 ^ w) (fitA : CA + M < 2 ^ w) (fitT : Tb + q * M < 2 ^ w)
    (sepP : Tb + q * M ≤ P ∨ P + q * n ≤ Tb) (sepA : Tb + q * M ≤ CA ∨ CA + M ≤ Tb)
    (qFits : q < 2 ^ w) (cenLt : ∀ s, s < M → cen s < n)
    (src : ∀ (ℓ : Fin q) (s : Fin n), Holds m (P + ℓ * n + s) (bit ℓ s).toNat)
    (cens : ∀ s, s < M → m (BitVec.ofNat w (CA + s)) = some (.word (BitVec.ofNat w (cen s))))
    (qCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w q)))
    (MCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w M)))
    (nCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w n)))
    (PCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w P)))
    (CACell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w CA)))
    (TbCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w Tb))) :
    MemSpec (glTableGatherProgram C) m fun k m' ↦
      (∀ t, t < q * M → m' (BitVec.ofNat w (Tb + t)) =
        some (.word (BitVec.ofNat w (glGatherT M (glBitN bit) cen t).toNat))) ∧
      Keeps (C + 14) Tb (Tb + q * M) m m' ∧ Same 0 C m m' ∧ k ≤ 79 * (q * M) + 18 := by
  refine MemSpec.mono (glTableGather_spec (val := fun a c ↦ (glBitN bit a c).toNat) ctrlP ctrlA
    ctrlT fitP fitA fitT sepP sepA qFits cenLt ?_ cens qCell MCell nCell PCell CACell TbCell) ?_
  · intro a ha c hc
    have := src ⟨a, ha⟩ ⟨c, hc⟩
    simp only [glBitN, ha, hc, and_self, dite_true]
    exact this
  · rintro k m' ⟨cells, f, s0, hk⟩
    refine ⟨fun t ht ↦ ?_, f, s0, hk⟩
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · subst h; simp at ht
      · exact h
    have ha : t / M < q := (Nat.div_lt_iff_lt_mul hM).mpr ht
    have hs : t % M < M := Nat.mod_lt _ hM
    have e : t = t / M * M + t % M := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t M).symm
    have := cells (t / M) ha (t % M) hs
    rw [← e] at this
    have key : glGatherT M (glBitN bit) cen t = glBitN bit (t / M) (cen (t % M)) := by
      conv_lhs => rw [e]
      exact glGatherT_entry _ _ hs
    rw [key]; exact this

@[expose] public def glGatherTreeProgram (C E : ℕ) : Stmt :=
  .seq (glTableGatherProgram C) (canonTreeProgram E)

public theorem glGatherTree_spec {w C E P CA Tb n M q L0 H s R HA LA a b out K : ℕ}
    {bit : Fin q → Fin n → Bool} {cen : ℕ → ℕ} {m : Mem w}
    (hM : 0 < M) (hH : H = Nat.clog 2 M) (hK : K = (q + 1) * 2 ^ H)
    (ctrlCE : C + 14 ≤ E) (ctrl : E + 37 ≤ Tb) (ctrlP : C + 14 ≤ P) (ctrlA : C + 14 ≤ CA)
    (fitP : P + q * n < 2 ^ w) (fitA : CA + M < 2 ^ w)
    (sepP : Tb + q * M ≤ P ∨ P + q * n ≤ Tb) (sepA : Tb + q * M ≤ CA ∨ CA + M ≤ Tb)
    (qFits : q < 2 ^ w) (cenLt : ∀ s, s < M → cen s < n)
    (tab : Tb + q * M ≤ L0) (tree : L0 + 2 * K ≤ HA)
    (hiLo : HA + K + 1 ≤ LA) (loA : LA + K + 1 ≤ a) (bufs : a + K + 3 ≤ b)
    (outAbove : b + K + 2 ≤ out) (fits : out + 3 * K < 2 ^ w) (digits : R ≤ w)
    (sTwo : 2 ≤ s) (sBig : K ≤ s) (keyRoom : s * s * K ≤ 2 ^ R)
    (src : ∀ (ℓ : Fin q) (c : Fin n), Holds m (P + ℓ * n + c) (bit ℓ c).toNat)
    (cens : ∀ s, s < M → m (BitVec.ofNat w (CA + s)) = some (.word (BitVec.ofNat w (cen s))))
    (qCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w q)))
    (MCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w M)))
    (nCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w n)))
    (PCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w P)))
    (CACell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w CA)))
    (TbCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w Tb)))
    (sCell : m (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w s)))
    (RCell : m (BitVec.ofNat w (E + 4)) = some (.word (BitVec.ofNat w R)))
    (HACell : m (BitVec.ofNat w (E + 5)) = some (.word (BitVec.ofNat w HA)))
    (LACell : m (BitVec.ofNat w (E + 6)) = some (.word (BitVec.ofNat w LA)))
    (aCell : m (BitVec.ofNat w (E + 7)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (E + 8)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (E + 9)) = some (.word (BitVec.ofNat w out)))
    (c24 : m (BitVec.ofNat w (E + 24)) = some (.word (BitVec.ofNat w K)))
    (c25 : m (BitVec.ofNat w (E + 25)) = some (.word (BitVec.ofNat w L0)))
    (c26 : m (BitVec.ofNat w (E + 26)) = some (.word (BitVec.ofNat w 0)))
    (c27 : m (BitVec.ofNat w (E + 27)) = some (.word (BitVec.ofNat w (q * M))))
    (c28 : m (BitVec.ofNat w (E + 28)) = some (.word (BitVec.ofNat w Tb)))
    (c29 : m (BitVec.ofNat w (E + 29)) = some (.word (BitVec.ofNat w M)))
    (c30 : m (BitVec.ofNat w (E + 30)) = some (.word (BitVec.ofNat w (2 ^ H))))
    (c31 : m (BitVec.ofNat w (E + 31)) = some (.word (BitVec.ofNat w L0)))
    (c36 : m (BitVec.ofNat w (E + 36)) = some (.word (BitVec.ofNat w H))) :
    MemSpec (glGatherTreeProgram C E) m fun c m' ↦
      ∃ ids : ℕ → ℕ → ℕ,
        (∀ t, t < K → ids 0 t =
          (tableVec (glGatherT M (glBitN bit) cen) M q (t / 2 ^ H) (t % 2 ^ H)).toNat) ∧
        (∀ h, h ≤ H →
          (∀ t, t < (q + 1) * 2 ^ (H - h) →
            m' (BitVec.ofNat w (levelBase L0 (q + 1) H h + t)) =
              some (.word (BitVec.ofNat w (ids h t))) ∧ ids h t < s) ∧
          CanonicalAt (fun j : Fin (q + 1) ↦ tableVec (glGatherT M (glBitN bit) cen) M q j.val) H h
            (fun j o ↦ ids h (j.val * 2 ^ (H - h) + o))) ∧
        (∀ i, i < 2 ^ w → C + 14 ≤ i → (i < E ∨ E + 37 ≤ i) → (i < Tb ∨ out + 3 * K ≤ i) →
          m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
        Same 0 C m m' ∧ c ≤ 79 * (q * M) + 18 + (86 * R + 1103) * (M + M * q) := by
  unfold glGatherTreeProgram
  refine MemSpec.bind (glTableGather_bits_spec ctrlP ctrlA (by omega) fitP fitA (by omega) sepP
    sepA qFits cenLt src cens qCell MCell nCell PCell CACell TbCell) ?_
  rintro c₁ m₁ ⟨cells, f1, s1, cost1⟩
  have rd : ∀ i, E ≤ i → i < E + 37 → m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i h1 h2 ↦ f1.read (by omega) (by omega) (Or.inl (by omega))
  refine MemSpec.mono (canonTree_spec (C := E) hM hH hK ctrl tab tree hiLo loA bufs outAbove fits
    digits sTwo sBig keyRoom ((rd _ (by omega) (by omega)).trans sCell)
    ((rd _ (by omega) (by omega)).trans RCell) ((rd _ (by omega) (by omega)).trans HACell)
    ((rd _ (by omega) (by omega)).trans LACell) ((rd _ (by omega) (by omega)).trans aCell)
    ((rd _ (by omega) (by omega)).trans bCell) ((rd _ (by omega) (by omega)).trans outCell)
    ((rd _ (by omega) (by omega)).trans c24) ((rd _ (by omega) (by omega)).trans c25)
    ((rd _ (by omega) (by omega)).trans c26) ((rd _ (by omega) (by omega)).trans c27)
    ((rd _ (by omega) (by omega)).trans c28) ((rd _ (by omega) (by omega)).trans c29)
    ((rd _ (by omega) (by omega)).trans c30) ((rd _ (by omega) (by omega)).trans c31)
    ((rd _ (by omega) (by omega)).trans c36) cells) ?_
  rintro c₂ m₂ ⟨ids, leaf, levels, f2, s2, cost2⟩
  refine ⟨ids, leaf, levels, ?_, s1.trans (s2.mono le_rfl (by omega)), by omega⟩
  intro i fi ci ei wi
  rcases ei with ei | ei
  · rw [s2.read fi (by omega) ei]
    exact f1.read fi ci (Or.inl (by omega))
  · have hK0 : q * M ≤ K := by
      have : M ≤ 2 ^ H := by rw [hH]; exact Nat.le_pow_clog (by norm_num) M
      rw [hK]
      exact (Nat.mul_le_mul_left _ this).trans (Nat.mul_le_mul_right _ (by omega))
    rw [f2.read fi ei (by omega)]
    exact f1.read fi ci (by omega)

public theorem lay31_glDecodeCopy_hyps {n D M L : ℕ}
    (hD : D + M + 1 + 3 * (L / 2) ≤ segBase n 27) :
    D + M + 1 + 3 * (L / 2) ≤ lay31DecHead n ∧ D + M + 1 + 3 * (L / 2) < 2 ^ wordWidth 96 n := by
  have g : segBase n 27 ≤ segBase n 36 := lay31_ge_27 n .convEvt
  have fit : segBase n 36 < 2 ^ wordWidth 96 n := by
    simpa using segBase_lt (n := n) (r := 36) (a := 0) (by decide) (lay31_seg_pos n)
  unfold lay31DecHead lay31ConvEvt
  omega

public theorem lay31_glSplit_hyps {n C k X : ℕ} (hC : C + 25 ≤ cstackBase)
    (hk : 8 * k + 8 ≤ seg n) (hX : lay31Events n ≤ X) (hXk : X + k ≤ lay31Events n + lay31Half n) :
    C + 7 ≤ lay31SortHi n k ∧ C + 7 ≤ X ∧ lay31SortHi n k + k ≤ lay31SortLo n k ∧
    lay31SortLo n k + k ≤ X ∧ X + k < 2 ^ wordWidth 96 n ∧
    lay31SortLo n k + k < 2 ^ wordWidth 96 n := by
  have low := low_le_seg n
  have ab : seg n ≤ segBase n 34 := lay31_above_low n .convSort
  have e := lay31_sort_end (n := n) hk
  have b35 : segBase n 35 + seg n ≤ segBase n 36 := segBase_le (by decide)
  have half := lay31_half_cap n
  have fit : segBase n 36 + lay31Half n < 2 ^ wordWidth 96 n :=
    lay31_addr_lt (n := n) .convEvt (by have := lay31_seg_pos n; omega)
  unfold cstackBase at hC
  unfold lay31SortOdd lay31ConvSort at e
  unfold lay31Events lay31ConvEvt at hX hXk
  unfold lay31SortHi lay31SortLo lay31ConvSort
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

#print axioms gl_countdown_pot
#print axioms gl_split_keys_eq
#print axioms glSplitKeys_spec
#print axioms glSplitSortOdd_spec
#print axioms glRows_length
#print axioms glRows_succ
#print axioms glRows_getElem
#print axioms glTot_succ
#print axioms glTot_mono
#print axioms glRows_runsBefore
#print axioms glRows_cells
#print axioms glCopyRows_spec
#print axioms gl_evRowStart_mono
#print axioms glTot_eq_evRowStart
#print axioms glDecodeCopy_spec
#print axioms glInnerBody_spec
#print axioms glInner_spec
#print axioms glOuterBody_spec
#print axioms glTableGather_spec
#print axioms glGatherT_entry
#print axioms glGatherT_repTableOk
#print axioms glTableGather_bits_spec
#print axioms glGatherTree_spec
#print axioms lay31_glDecodeCopy_hyps
#print axioms lay31_glSplit_hyps

end ImproveAudit
