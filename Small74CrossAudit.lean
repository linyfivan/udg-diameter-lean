module

public import Small74InsideAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def ccMin (c : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => min (ccMin c f j) (f j)

@[expose] public def ccMax (o : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => o
  | j + 1 => max (ccMax o f j) (f j)

@[expose] public def ccIter (o : ℕ) (g : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => o
  | a + 1 => g a (ccIter o g a)

public theorem le_ccMin {c d : ℕ} {f : ℕ → ℕ} :
    ∀ {j : ℕ}, d ≤ ccMin c f j ↔ d ≤ c ∧ ∀ i < j, d ≤ f i
  | 0 => by simp [ccMin]
  | j + 1 => by
    rw [ccMin, le_min_iff, le_ccMin]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · exact h ▸ h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun i hi ↦ h2 i (by omega)⟩, h2 j (by omega)⟩

public theorem ccMax_le {o d : ℕ} {f : ℕ → ℕ} :
    ∀ {j : ℕ}, ccMax o f j ≤ d ↔ o ≤ d ∧ ∀ i < j, f i ≤ d
  | 0 => by simp [ccMax]
  | j + 1 => by
    rw [ccMax, max_le_iff, ccMax_le]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · exact h ▸ h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun i hi ↦ h2 i (by omega)⟩, h2 j (by omega)⟩

public theorem ccMin_le_cap (c : ℕ) (f : ℕ → ℕ) (j : ℕ) : ccMin c f j ≤ c :=
  (le_ccMin.mp le_rfl).1

public theorem ccMin_succ_ite (c : ℕ) (f : ℕ → ℕ) (j x : ℕ) (hx : x = f j) :
    (if decide (x < ccMin c f j) = true then x else ccMin c f j) = ccMin c f (j + 1) := by
  rw [ccMin, hx]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h; omega

public theorem ccMax_succ_ite (o : ℕ) (f : ℕ → ℕ) (j x : ℕ) (hx : x = f j) :
    (if decide (ccMax o f j < x) = true then x else ccMax o f j) = ccMax o f (j + 1) := by
  rw [ccMax, hx]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h; omega

public theorem cc_min_ite (a b : ℕ) : (if decide (a < b) = true then a else b) = min a b := by
  split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h; omega

@[expose] public def ccV (dd : ℕ → ℕ → ℕ) (mB c s t : ℕ) : ℕ :=
  ccMin c (fun j ↦ dd j s + dd j t) mB

@[expose] public def ccStep (r k : ℕ) (fR fP : ℕ → ℕ → ℕ) (a o : ℕ) : ℕ :=
  ccMax (ccMax o (fR a) r) (fP a) k

public theorem ccIter_le {r k o d : ℕ} {fR fP : ℕ → ℕ → ℕ} :
    ∀ {j : ℕ}, ccIter o (ccStep r k fR fP) j ≤ d ↔
      o ≤ d ∧ ∀ a < j, (∀ i < r, fR a i ≤ d) ∧ ∀ b < k, fP a b ≤ d
  | 0 => by simp [ccIter]
  | j + 1 => by
    rw [ccIter, ccStep, ccMax_le, ccMax_le, ccIter_le]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, fun a ha ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
      · exact h2 a h
      · exact h ▸ ⟨h3, h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨⟨h1, fun a ha ↦ h2 a (by omega)⟩, (h2 j (by omega)).1⟩, (h2 j (by omega)).2⟩

@[expose] public def ccOut (dd : ℕ → ℕ → ℕ) (n k r mB : ℕ) (vert rv : ℕ → ℕ)
    (xb : ℕ → ℕ → ℕ) : ℕ :=
  ccIter 0 (ccStep r k (fun a j ↦ ccV dd mB n (vert a) (rv j))
    (fun a b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b)))) k

@[expose] public def ccSel (e src dst : ℕ) : Stmt := iteCell e skipStmt (copyWordCell src dst)

public theorem ccSel_spec {w e src dst a c : ℕ} {b : Bool} {m : Mem w}
    (eCell : m (BitVec.ofNat w e) = some (.word (bitWord w b)))
    (sCell : Holds m src a) (dCell : Holds m dst c)
    (oneFits : 1 < 2 ^ w := by omega) (eFits : e < 2 ^ w := by omega)
    (srcFits : src < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (ccSel e src dst) m fun k m' ↦
      m' = cellUpdate m dst (.word (BitVec.ofNat w (if b then a else c))) ∧ k ≤ 7 := by
  unfold ccSel
  cases b
  · refine MemSpec.iteCell_zero eCell (MemSpec.mono (skipStmt_spec m) ?_)
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨?_, by omega⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    funext x
    unfold cellUpdate
    split_ifs with h
    · rw [h]
      exact dCell
    · rfl
  · refine MemSpec.iteCell_nonzero eCell (one_ne_zero_bitvec oneFits)
      (MemSpec.mono (copyWordCell_spec sCell) ?_)
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp, by omega⟩

@[expose] public def ccBdBody : Stmt :=
  .seq (derefWordCell 161 0 164)
  (.seq (derefWordCell 162 0 165)
  (.seq (bumpCell 165 164 165 1)
  (.seq (wordOpCell .lt 166 165 163)
  (.seq (ccSel 166 165 163)
  (.seq (bumpCell 161 161 dir74N 1)
  (.seq (bumpCell 162 162 dir74N 1) (subConstCell 160 160 1)))))))

@[expose] public def ccBdLoop : Stmt := whileCell 160 ccBdBody

public theorem ccBdLoop_spec {w n mB DBs s t top : ℕ} {dd : ℕ → ℕ → ℕ} {m : Mem w}
    (nCell : Holds m dir74N n)
    (ddc : ∀ j < mB, ∀ x < n, Holds m (DBs + j * n + x) (dd j x))
    (ddLe : ∀ j < mB, ∀ x < n, dd j x ≤ n) (hs : s < n) (ht : t < n)
    (lo : 256 ≤ DBs) (hi : DBs + mB * n + n ≤ top) (nTop : 2 * n + 1 ≤ top) (hmB : mB ≤ top)
    (fit : top < 2 ^ w)
    (cnt : Holds m 160 mB) (ps : Holds m 161 (DBs + s)) (pt : Holds m 162 (DBs + t))
    (cur : Holds m 163 n) :
    MemSpec ccBdLoop m fun c m' ↦
      Holds m' 163 (ccV dd mB n s t) ∧
      FrameOn (fun a ↦ 160 ≤ a ∧ a < 167) m m' ∧ c ≤ 62 * mB + 3 := by
  have hN : dir74N = 193 := rfl
  refine MemSpec.mono (MemSpec.countdown_const (c := 58)
    (fun i m' ↦ i ≤ mB ∧ Holds m' 160 i ∧ Holds m' 161 (DBs + (mB - i) * n + s) ∧
      Holds m' 162 (DBs + (mB - i) * n + t) ∧
      Holds m' 163 (ccMin n (fun j ↦ dd j s + dd j t) (mB - i)) ∧
      FrameOn (fun a ↦ 160 ≤ a ∧ a < 167) m m')
    (by omega) ?_ ?_ (N := mB) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hps, hpt, hcur, f⟩
    have hj : mB - (i + 1) < mB := by omega
    have e1 : (mB - i) * n = (mB - (i + 1)) * n + n := by
      rw [show mB - i = mB - (i + 1) + 1 by omega, add_mul, one_mul]
    have jle : (mB - (i + 1)) * n + n ≤ mB * n := by
      have := Nat.mul_le_mul_right n (show mB - (i + 1) + 1 ≤ mB by omega)
      rwa [add_mul, one_mul] at this
    have rS : Holds m₁ (DBs + (mB - (i + 1)) * n + s + 0) (dd (mB - (i + 1)) s) := by
      rw [Holds, Nat.add_zero, f.read (by omega) (by omega)]
      exact ddc _ hj s hs
    have rT : Holds m₁ (DBs + (mB - (i + 1)) * n + t) (dd (mB - (i + 1)) t) := by
      rw [Holds, f.read (by omega) (by omega)]
      exact ddc _ hj t ht
    have rN : Holds m₁ dir74N n := by rw [Holds, f.read (by omega) (by omega)]; exact nCell
    have dS := ddLe _ hj s hs
    have dT := ddLe _ hj t ht
    have cm := ccMin_le_cap n (fun j ↦ dd j s + dd j t) (mB - (i + 1))
    have key : (if decide (dd (mB - (i + 1)) s + dd (mB - (i + 1)) t <
          ccMin n (fun j ↦ dd j s + dd j t) (mB - (i + 1))) = true
        then dd (mB - (i + 1)) s + dd (mB - (i + 1)) t
        else ccMin n (fun j ↦ dd j s + dd j t) (mB - (i + 1))) =
        ccMin n (fun j ↦ dd j s + dd j t) (mB - i) := by
      rw [show mB - i = mB - (i + 1) + 1 by omega]
      exact ccMin_succ_ite _ _ _ _ (by simp)
    unfold ccBdBody
    mstep derefWordCell_spec hps rS
    mstep derefWordCell_spec (by cell_read) (by vr_read rT)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by vr_read hcur)
      (evalWordBinary_lt_ofNat (w := w)
        (a := dd (mB - (i + 1)) s + dd (mB - (i + 1)) t)
        (b := ccMin n (fun j ↦ dd j s + dd j t) (mB - (i + 1))) (by omega) (by omega))
    refine MemSpec.bind (ccSel_spec (a := dd (mB - (i + 1)) s + dd (mB - (i + 1)) t)
      (c := ccMin n (fun j ↦ dd j s + dd j t) (mB - (i + 1)))
      (by cell_read) (by vr_read) (by vr_read hcur)) ?_
    rintro k₅ _ ⟨rfl, hk₅⟩
    mstep bumpCell_spec (mult := 1) (by vr_read hps) (by vr_read rN)
    mstep bumpCell_spec (mult := 1) (by vr_read hpt) (by vr_read rN)
    mlast subConstCell_spec (by vr_read hcnt)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, by vr_frame⟩, by omega⟩
    simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    exact holds_word_congr key
  · exact ⟨le_rfl, cnt, by simpa using ps, by simpa using pt, by simpa [ccMin] using cur,
      FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, hcur, f⟩, hc⟩
    exact ⟨by simpa [ccV] using hcur, f, by omega⟩

public structure CcEnv {w : ℕ} (m : Mem w) (n k r mB DBs MS Rb X : ℕ)
    (dd : ℕ → ℕ → ℕ) (vert rv : ℕ → ℕ) (xb : ℕ → ℕ → ℕ) : Prop where
  nCell : Holds m dir74N n
  rbCell : Holds m 153 Rb
  rCell : Holds m 154 r
  kCell : Holds m 156 k
  msCell : Holds m 157 MS
  dCell : Holds m 158 DBs
  mCell : Holds m 159 mB
  ddc : ∀ j < mB, ∀ x < n, Holds m (DBs + j * n + x) (dd j x)
  vc : ∀ a < k, Holds m (MS + a) (vert a)
  rc : ∀ j < r, Holds m (Rb + j) (rv j)
  xc : ∀ a < k, ∀ b < k, Holds m (X + a * k + b) (xb a b)

public structure CcLay (w n k r mB DBs MS Rb X top : ℕ) (dd : ℕ → ℕ → ℕ) (vert rv : ℕ → ℕ)
    (xb : ℕ → ℕ → ℕ) : Prop where
  dLo : 256 ≤ DBs
  dHi : DBs + mB * n + n ≤ top
  mLo : 256 ≤ MS
  mHi : MS + k ≤ top
  rLo : 256 ≤ Rb
  rHi : Rb + r ≤ top
  xLo : 256 ≤ X
  xHi : X + k * k ≤ top
  nTop : 2 * n + 1 ≤ top
  mbTop : mB ≤ top
  fit : top < 2 ^ w
  ddLe : ∀ j < mB, ∀ x < n, dd j x ≤ n
  vLt : ∀ a < k, vert a < n
  rLt : ∀ j < r, rv j < n
  xbLe : ∀ a < k, ∀ b < k, xb a b ≤ n

public theorem cc_row_lt {a b k : ℕ} (ha : a < k) (hb : b < k) : a * k + b + 1 ≤ k * k := by
  have := Nat.mul_le_mul_right k (show a + 1 ≤ k by omega)
  rw [add_mul, one_mul] at this
  omega

public theorem cc_dd_lt {j x mB n : ℕ} (hj : j < mB) (hx : x < n) : j * n + x + 1 ≤ mB * n + n := by
  have := Nat.mul_le_mul_right n (show j + 1 ≤ mB by omega)
  rw [add_mul, one_mul] at this
  omega

public theorem CcEnv.of_frame {w n k r mB DBs MS Rb X top : ℕ} {dd : ℕ → ℕ → ℕ}
    {vert rv : ℕ → ℕ} {xb : ℕ → ℕ → ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (env : CcEnv m n k r mB DBs MS Rb X dd vert rv xb)
    (lay : CcLay w n k r mB DBs MS Rb X top dd vert rv xb) (f : FrameOn W m m')
    (hW : ∀ a, W a → a = 155 ∨ (160 ≤ a ∧ a < 176)) :
    CcEnv m' n k r mB DBs MS Rb X dd vert rv xb := by
  obtain ⟨dLo, dHi, mLo, mHi, rLo, rHi, xLo, xHi, nTop, mbTop, fit, -, -, -, -⟩ := lay
  have rd : ∀ a, a < 2 ^ w → a ≠ 155 → (a < 160 ∨ 176 ≤ a) →
      m' (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a h1 h2 h3 ↦ f.read h1 (fun hw ↦ by have := hW a hw; omega)
  have hN : dir74N = 193 := rfl
  obtain ⟨nC, rbC, rC, kC, msC, dC, mC, ddc, vc, rc, xc⟩ := env
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj x hx ↦ ?_, fun a ha ↦ ?_, fun j hj ↦ ?_,
    fun a ha b hb ↦ ?_⟩
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact nC
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact rbC
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact rC
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact kC
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact msC
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact dC
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact mC
  · have := cc_dd_lt hj hx
    rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact ddc j hj x hx
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact vc a ha
  · rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact rc j hj
  · have := cc_row_lt ha hb
    rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact xc a ha b hb

public theorem CcEnv.of_data {w n k r mB DBs MS Rb X top : ℕ} {dd : ℕ → ℕ → ℕ}
    {vert rv : ℕ → ℕ} {xb : ℕ → ℕ → ℕ} {m0 m : Mem w}
    (f : FrameOn (fun a ↦ 155 ≤ a ∧ a < 176) m0 m)
    (lay : CcLay w n k r mB DBs MS Rb X top dd vert rv xb)
    (nC : Holds m0 dir74N n) (ddc : ∀ j < mB, ∀ x < n, Holds m0 (DBs + j * n + x) (dd j x))
    (vc : ∀ a < k, Holds m0 (MS + a) (vert a)) (rc : ∀ j < r, Holds m0 (Rb + j) (rv j))
    (xc : ∀ a < k, ∀ b < k, Holds m0 (X + a * k + b) (xb a b))
    (rbC : Holds m 153 Rb) (rC : Holds m 154 r) (kC : Holds m 156 k) (msC : Holds m 157 MS)
    (dC : Holds m 158 DBs) (mC : Holds m 159 mB) :
    CcEnv m n k r mB DBs MS Rb X dd vert rv xb := by
  obtain ⟨dLo, dHi, mLo, mHi, rLo, rHi, xLo, xHi, nTop, mbTop, fit, -, -, -, -⟩ := lay
  have rd : ∀ a, a < 2 ^ w → (a < 155 ∨ 176 ≤ a) →
      m (BitVec.ofNat w a) = m0 (BitVec.ofNat w a) :=
    fun a h1 h2 ↦ f.read h1 (by omega)
  have hN : dir74N = 193 := rfl
  refine ⟨?_, rbC, rC, kC, msC, dC, mC, fun j hj x hx ↦ ?_, fun a ha ↦ ?_, fun j hj ↦ ?_,
    fun a ha b hb ↦ ?_⟩
  · rw [Holds, rd _ (by omega) (by omega)]; exact nC
  · have := cc_dd_lt hj hx
    rw [Holds, rd _ (by omega) (by omega)]; exact ddc j hj x hx
  · rw [Holds, rd _ (by omega) (by omega)]; exact vc a ha
  · rw [Holds, rd _ (by omega) (by omega)]; exact rc j hj
  · have := cc_row_lt ha hb
    rw [Holds, rd _ (by omega) (by omega)]; exact xc a ha b hb

@[expose] public def ccVia : Stmt :=
  .seq (bumpCell 162 158 165 1)
  (.seq (copyWordCell 169 161)
  (.seq (copyWordCell dir74N 163)
  (.seq (copyWordCell 159 160) ccBdLoop)))

public theorem ccVia_spec {w n k r mB DBs MS Rb X top s t : ℕ} {dd : ℕ → ℕ → ℕ}
    {vert rv : ℕ → ℕ} {xb : ℕ → ℕ → ℕ} {m : Mem w}
    (env : CcEnv m n k r mB DBs MS Rb X dd vert rv xb)
    (lay : CcLay w n k r mB DBs MS Rb X top dd vert rv xb) (hs : s < n) (ht : t < n)
    (tCell : Holds m 165 t) (sCell : Holds m 169 (DBs + s)) :
    MemSpec ccVia m fun c m' ↦ Holds m' 163 (ccV dd mB n s t) ∧
      FrameOn (fun a ↦ 160 ≤ a ∧ a < 167) m m' ∧ c ≤ 62 * mB + 23 := by
  obtain ⟨dLo, dHi, mLo, mHi, rLo, rHi, xLo, xHi, nTop, mbTop, fit, ddLe, -, -, -⟩ := lay
  obtain ⟨nC, -, -, -, -, dC, mC, ddc, -, -, -⟩ := env
  have hN : dir74N = 193 := rfl
  unfold ccVia
  mstep bumpCell_spec (mult := 1) (by vr_read dC) (by vr_read tCell)
  mstep copyWordCell_spec (by vr_read sCell)
  mstep copyWordCell_spec (by vr_read nC)
  mstep copyWordCell_spec (by vr_read mC)
  refine MemSpec.mono (ccBdLoop_spec (dd := dd) (by vr_read nC) (fun j hj x hx ↦ ?_) ddLe hs ht
    dLo dHi nTop mbTop fit (by vr_val) (by vr_val) (by vr_val) (by vr_val)) ?_
  · have := cc_dd_lt hj hx
    simp (disch := omega) only [Holds, cellUpdate_other]
    exact ddc j hj x hx
  · rintro c m' ⟨h1, f, hc⟩
    exact ⟨h1, FrameOn.trans (by vr_frame) f, by omega⟩

@[expose] public def ccRBody : Stmt :=
  .seq (derefWordCell 173 0 165)
  (.seq ccVia
  (.seq (wordOpCell .lt 166 155 163)
  (.seq (ccSel 166 163 155)
  (.seq (addConstCell 173 173 1) (subConstCell 172 172 1)))))

@[expose] public def ccRLoop : Stmt := whileCell 172 ccRBody

public theorem ccRLoop_spec {w n k r mB DBs MS Rb X top s o : ℕ} {dd : ℕ → ℕ → ℕ}
    {vert rv : ℕ → ℕ} {xb : ℕ → ℕ → ℕ} {m : Mem w}
    (env : CcEnv m n k r mB DBs MS Rb X dd vert rv xb)
    (lay : CcLay w n k r mB DBs MS Rb X top dd vert rv xb) (hs : s < n) (ho : o ≤ n)
    (sCell : Holds m 169 (DBs + s)) (oCell : Holds m 155 o)
    (cnt : Holds m 172 r) (ptr : Holds m 173 Rb) :
    MemSpec ccRLoop m fun c m' ↦
      Holds m' 155 (ccMax o (fun j ↦ ccV dd mB n s (rv j)) r) ∧
      FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 167) ∨ (172 ≤ x ∧ x < 176)) m m' ∧
      c ≤ (62 * mB + 60) * r + 3 := by
  have lay' := lay
  obtain ⟨dLo, dHi, mLo, mHi, rLo, rHi, xLo, xHi, nTop, mbTop, fit, ddLe, vLt, rLt, xbLe⟩ := lay
  refine MemSpec.mono (MemSpec.countdown_const (c := 62 * mB + 56)
    (fun i m' ↦ i ≤ r ∧ Holds m' 172 i ∧ Holds m' 173 (Rb + (r - i)) ∧
      Holds m' 155 (ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - i)) ∧
      FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 167) ∨ (172 ≤ x ∧ x < 176)) m m')
    (by omega) ?_ ?_ (N := r) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hout, f⟩
    have hj : r - (i + 1) < r := by omega
    have env₁ := env.of_frame lay' f (fun x h ↦ by omega)
    have s169 : Holds m₁ 169 (DBs + s) := by
      rw [Holds, f.read (by omega) (by omega)]; exact sCell
    have rv0 : Holds m₁ (Rb + (r - (i + 1)) + 0) (rv (r - (i + 1))) := by
      simpa using env₁.rc _ hj
    have rvl := rLt _ hj
    have vb : ccV dd mB n s (rv (r - (i + 1))) ≤ n := ccMin_le_cap _ _ _
    have ob : ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - (i + 1)) ≤ n :=
      ccMax_le.mpr ⟨ho, fun j _ ↦ ccMin_le_cap _ _ _⟩
    have key : (if decide (ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - (i + 1)) <
          ccV dd mB n s (rv (r - (i + 1)))) = true
        then ccV dd mB n s (rv (r - (i + 1)))
        else ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - (i + 1))) =
        ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - i) := by
      rw [show r - i = r - (i + 1) + 1 by omega]
      exact ccMax_succ_ite _ _ _ _ rfl
    unfold ccRBody
    mstep derefWordCell_spec hptr rv0
    refine MemSpec.bind (ccVia_spec (env₁.of_frame lay' (W := fun x ↦ x = 165) (by vr_frame)
      (fun x h ↦ by omega)) lay' hs rvl (by vr_read) (by vr_read s169)) ?_
    rintro c₂ m₂ ⟨h163, f2, hc2⟩
    have g : ∀ x, x < 2 ^ w → (x < 160 ∨ 167 ≤ x) → x ≠ 165 →
        m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) :=
      fun x h1 h2 h3 ↦ (f2.read h1 (by omega)).trans (cellUpdate_other _ _ h1 (by omega) h3)
    have r155 : Holds m₂ 155 (ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - (i + 1))) := by
      rw [Holds, g _ (by omega) (by omega) (by omega)]; exact hout
    have r173 : Holds m₂ 173 (Rb + (r - (i + 1))) := by
      rw [Holds, g _ (by omega) (by omega) (by omega)]; exact hptr
    have r172 : Holds m₂ 172 (i + 1) := by
      rw [Holds, g _ (by omega) (by omega) (by omega)]; exact hcnt
    have fA : FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 167) ∨ (172 ≤ x ∧ x < 176)) m₁ m₂ :=
      (FrameOn.trans (W := fun x ↦ 160 ≤ x ∧ x < 167) (by vr_frame) f2).mono
        (fun x h ↦ by omega)
    mstep wordOpCell_spec (op := .lt) r155 h163
      (evalWordBinary_lt_ofNat (w := w)
        (a := ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - (i + 1)))
        (b := ccV dd mB n s (rv (r - (i + 1)))) (by omega) (by omega))
    refine MemSpec.bind (ccSel_spec (a := ccV dd mB n s (rv (r - (i + 1))))
      (c := ccMax o (fun j ↦ ccV dd mB n s (rv j)) (r - (i + 1)))
      (by cell_read) (by vr_read h163) (by vr_read r155)) ?_
    rintro k₄ _ ⟨rfl, hk₄⟩
    mstep addConstCell_spec (by vr_read r173)
    mlast subConstCell_spec (by vr_read r172)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, f.trans (fA.trans (by vr_frame))⟩, by omega⟩
    simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    exact holds_word_congr key
  · exact ⟨le_rfl, cnt, by simpa using ptr, by simpa [ccMax] using oCell, FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, hout, f⟩, hc⟩
    exact ⟨by simpa using hout, f, by omega⟩

@[expose] public def ccPBody : Stmt :=
  .seq (derefWordCell 173 0 165)
  (.seq ccVia
  (.seq (derefWordCell 174 0 175)
  (.seq (wordOpCell .lt 166 175 163)
  (.seq (ccSel 166 175 163)
  (.seq (wordOpCell .lt 166 155 163)
  (.seq (ccSel 166 163 155)
  (.seq (addConstCell 173 173 1)
  (.seq (addConstCell 174 174 1) (subConstCell 172 172 1)))))))))

@[expose] public def ccPLoop : Stmt := whileCell 172 ccPBody

public theorem ccPLoop_spec {w n k r mB DBs MS Rb X top a o : ℕ} {dd : ℕ → ℕ → ℕ}
    {vert rv : ℕ → ℕ} {xb : ℕ → ℕ → ℕ} {m : Mem w}
    (env : CcEnv m n k r mB DBs MS Rb X dd vert rv xb)
    (lay : CcLay w n k r mB DBs MS Rb X top dd vert rv xb) (ha : a < k) (ho : o ≤ n)
    (sCell : Holds m 169 (DBs + vert a)) (oCell : Holds m 155 o)
    (cnt : Holds m 172 k) (ptr : Holds m 173 MS) (xp : Holds m 174 (X + a * k)) :
    MemSpec ccPLoop m fun c m' ↦
      Holds m' 155 (ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) k) ∧
      FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 167) ∨ (172 ≤ x ∧ x < 176)) m m' ∧
      c ≤ (62 * mB + 87) * k + 3 := by
  have lay' := lay
  obtain ⟨dLo, dHi, mLo, mHi, rLo, rHi, xLo, xHi, nTop, mbTop, fit, ddLe, vLt, rLt, xbLe⟩ := lay
  refine MemSpec.mono (MemSpec.countdown_const (c := 62 * mB + 83)
    (fun i m' ↦ i ≤ k ∧ Holds m' 172 i ∧ Holds m' 173 (MS + (k - i)) ∧
      Holds m' 174 (X + a * k + (k - i)) ∧
      Holds m' 155 (ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) (k - i)) ∧
      FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 167) ∨ (172 ≤ x ∧ x < 176)) m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hxp, hout, f⟩
    have hb : k - (i + 1) < k := by omega
    have env₁ := env.of_frame lay' f (fun x h ↦ by omega)
    have rowb := cc_row_lt ha hb
    have s169 : Holds m₁ 169 (DBs + vert a) := by
      rw [Holds, f.read (by omega) (by omega)]; exact sCell
    have v0 : Holds m₁ (MS + (k - (i + 1)) + 0) (vert (k - (i + 1))) := by
      simpa using env₁.vc _ hb
    have x0 : Holds m₁ (X + a * k + (k - (i + 1))) (xb a (k - (i + 1))) := env₁.xc a ha _ hb
    have vl := vLt _ hb
    have val := vLt a ha
    have xl := xbLe a ha _ hb
    have vb : ccV dd mB n (vert a) (vert (k - (i + 1))) ≤ n := ccMin_le_cap _ _ _
    have ob : ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) (k - (i + 1)) ≤ n :=
      ccMax_le.mpr ⟨ho, fun j _ ↦ (min_le_right _ _).trans (ccMin_le_cap _ _ _)⟩
    have ib : (if decide (xb a (k - (i + 1)) < ccV dd mB n (vert a) (vert (k - (i + 1)))) = true
        then xb a (k - (i + 1)) else ccV dd mB n (vert a) (vert (k - (i + 1)))) ≤ n := by
      split <;> omega
    have key : (if decide (ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b)))
            (k - (i + 1)) <
          (if decide (xb a (k - (i + 1)) < ccV dd mB n (vert a) (vert (k - (i + 1)))) = true
            then xb a (k - (i + 1)) else ccV dd mB n (vert a) (vert (k - (i + 1))))) = true
        then (if decide (xb a (k - (i + 1)) < ccV dd mB n (vert a) (vert (k - (i + 1)))) = true
            then xb a (k - (i + 1)) else ccV dd mB n (vert a) (vert (k - (i + 1))))
        else ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) (k - (i + 1))) =
        ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) (k - i) := by
      rw [show k - i = k - (i + 1) + 1 by omega]
      exact ccMax_succ_ite _ _ _ _ (cc_min_ite _ _)
    unfold ccPBody
    mstep derefWordCell_spec hptr v0
    refine MemSpec.bind (ccVia_spec (env₁.of_frame lay' (W := fun x ↦ x = 165) (by vr_frame)
      (fun x h ↦ by omega)) lay' val vl (by vr_read) (by vr_read s169)) ?_
    rintro c₂ m₂ ⟨h163, f2, hc2⟩
    have g : ∀ x, x < 2 ^ w → (x < 160 ∨ 167 ≤ x) → x ≠ 165 →
        m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) :=
      fun x h1 h2 h3 ↦ (f2.read h1 (by omega)).trans (cellUpdate_other _ _ h1 (by omega) h3)
    have r155 : Holds m₂ 155
        (ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) (k - (i + 1))) := by
      rw [Holds, g _ (by omega) (by omega) (by omega)]; exact hout
    have r173 : Holds m₂ 173 (MS + (k - (i + 1))) := by
      rw [Holds, g _ (by omega) (by omega) (by omega)]; exact hptr
    have r174 : Holds m₂ 174 (X + a * k + (k - (i + 1))) := by
      rw [Holds, g _ (by omega) (by omega) (by omega)]; exact hxp
    have r172 : Holds m₂ 172 (i + 1) := by
      rw [Holds, g _ (by omega) (by omega) (by omega)]; exact hcnt
    have rx : Holds m₂ (X + a * k + (k - (i + 1)) + 0) (xb a (k - (i + 1))) := by
      rw [Holds, Nat.add_zero, g _ (by omega) (by omega) (by omega)]; exact x0
    have fA : FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 167) ∨ (172 ≤ x ∧ x < 176)) m₁ m₂ :=
      (FrameOn.trans (W := fun x ↦ 160 ≤ x ∧ x < 167) (by vr_frame) f2).mono
        (fun x h ↦ by omega)
    mstep derefWordCell_spec r174 rx
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by vr_read h163)
      (evalWordBinary_lt_ofNat (w := w) (a := xb a (k - (i + 1)))
        (b := ccV dd mB n (vert a) (vert (k - (i + 1)))) (by omega) (by omega))
    refine MemSpec.bind (ccSel_spec (a := xb a (k - (i + 1)))
      (c := ccV dd mB n (vert a) (vert (k - (i + 1))))
      (by cell_read) (by vr_read) (by vr_read h163)) ?_
    rintro k₅ _ ⟨rfl, hk₅⟩
    mstep wordOpCell_spec (op := .lt) (by vr_read r155) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w)
        (a := ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) (k - (i + 1)))
        (b := if decide (xb a (k - (i + 1)) < ccV dd mB n (vert a) (vert (k - (i + 1)))) = true
            then xb a (k - (i + 1)) else ccV dd mB n (vert a) (vert (k - (i + 1))))
        (by omega) (by omega))
    refine MemSpec.bind (ccSel_spec
      (a := if decide (xb a (k - (i + 1)) < ccV dd mB n (vert a) (vert (k - (i + 1)))) = true
            then xb a (k - (i + 1)) else ccV dd mB n (vert a) (vert (k - (i + 1))))
      (c := ccMax o (fun b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b))) (k - (i + 1)))
      (by cell_read) (by vr_read) (by vr_read r155)) ?_
    rintro k₇ _ ⟨rfl, hk₇⟩
    mstep addConstCell_spec (by vr_read r173)
    mstep addConstCell_spec (by vr_read r174)
    mlast subConstCell_spec (by vr_read r172)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, f.trans (fA.trans (by vr_frame))⟩,
      by omega⟩
    simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    exact holds_word_congr key
  · exact ⟨le_rfl, cnt, by simpa using ptr, by simpa using xp, by simpa [ccMax] using oCell,
      FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, hout, f⟩, hc⟩
    exact ⟨by simpa using hout, f, by omega⟩

@[expose] public def ccSBody : Stmt :=
  .seq (derefWordCell 171 0 165)
  (.seq (bumpCell 169 158 165 1)
  (.seq (copyWordCell 154 172)
  (.seq (copyWordCell 153 173)
  (.seq ccRLoop
  (.seq (copyWordCell 156 172)
  (.seq (copyWordCell 157 173)
  (.seq (copyWordCell 170 174)
  (.seq ccPLoop
  (.seq (bumpCell 170 170 156 1)
  (.seq (addConstCell 171 171 1) (subConstCell 167 167 1)))))))))))

@[expose] public def ccSLoop : Stmt := whileCell 167 ccSBody

public theorem ccSLoop_spec {w n k r mB DBs MS Rb X top : ℕ} {dd : ℕ → ℕ → ℕ}
    {vert rv : ℕ → ℕ} {xb : ℕ → ℕ → ℕ} {m : Mem w}
    (env : CcEnv m n k r mB DBs MS Rb X dd vert rv xb)
    (lay : CcLay w n k r mB DBs MS Rb X top dd vert rv xb)
    (oCell : Holds m 155 0) (cnt : Holds m 167 k) (xr : Holds m 170 X) (ms : Holds m 171 MS) :
    MemSpec ccSLoop m fun c m' ↦
      Holds m' 155 (ccOut dd n k r mB vert rv xb) ∧
      FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 176)) m m' ∧
      c ≤ ((62 * mB + 87) * (r + k) + 65) * k + 3 := by
  have lay' := lay
  obtain ⟨dLo, dHi, mLo, mHi, rLo, rHi, xLo, xHi, nTop, mbTop, fit, ddLe, vLt, rLt, xbLe⟩ := lay
  refine MemSpec.mono (MemSpec.countdown_const (c := (62 * mB + 87) * (r + k) + 61)
    (fun i m' ↦ i ≤ k ∧ Holds m' 167 i ∧ Holds m' 170 (X + (k - i) * k) ∧
      Holds m' 171 (MS + (k - i)) ∧
      Holds m' 155 (ccIter 0 (ccStep r k (fun a j ↦ ccV dd mB n (vert a) (rv j))
        (fun a b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b)))) (k - i)) ∧
      FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 176)) m m')
    (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hxr, hms, hout, f⟩
    have ha : k - (i + 1) < k := by omega
    have env₁ := env.of_frame lay' f (fun x h ↦ by omega)
    have e1 : (k - i) * k = (k - (i + 1)) * k + k := by
      rw [show k - i = k - (i + 1) + 1 by omega, add_mul, one_mul]
    have rowle : (k - (i + 1)) * k + k ≤ k * k := by
      have := Nat.mul_le_mul_right k (show k - (i + 1) + 1 ≤ k by omega)
      rwa [add_mul, one_mul] at this
    have val := vLt _ ha
    have v0 : Holds m₁ (MS + (k - (i + 1)) + 0) (vert (k - (i + 1))) := by
      simpa using env₁.vc _ ha
    have ob : ccIter 0 (ccStep r k (fun a j ↦ ccV dd mB n (vert a) (rv j))
        (fun a b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b)))) (k - (i + 1)) ≤ n :=
      ccIter_le.mpr ⟨Nat.zero_le _, fun a _ ↦ ⟨fun j _ ↦ ccMin_le_cap _ _ _,
        fun b _ ↦ (min_le_right _ _).trans (ccMin_le_cap _ _ _)⟩⟩
    have ob2 : ccMax (ccIter 0 (ccStep r k (fun a j ↦ ccV dd mB n (vert a) (rv j))
        (fun a b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b)))) (k - (i + 1)))
        (fun j ↦ ccV dd mB n (vert (k - (i + 1))) (rv j)) r ≤ n :=
      ccMax_le.mpr ⟨ob, fun j _ ↦ ccMin_le_cap _ _ _⟩
    have key : ccIter 0 (ccStep r k (fun a j ↦ ccV dd mB n (vert a) (rv j))
        (fun a b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b)))) (k - i) =
        ccMax (ccMax (ccIter 0 (ccStep r k (fun a j ↦ ccV dd mB n (vert a) (rv j))
          (fun a b ↦ min (xb a b) (ccV dd mB n (vert a) (vert b)))) (k - (i + 1)))
          (fun j ↦ ccV dd mB n (vert (k - (i + 1))) (rv j)) r)
          (fun b ↦ min (xb (k - (i + 1)) b) (ccV dd mB n (vert (k - (i + 1))) (vert b))) k := by
      rw [show k - i = k - (i + 1) + 1 by omega]
      rfl
    unfold ccSBody
    mstep derefWordCell_spec hms v0
    mstep bumpCell_spec (mult := 1) (by vr_read env₁.dCell) (by cell_read)
    mstep copyWordCell_spec (by vr_read env₁.rCell)
    mstep copyWordCell_spec (by vr_read env₁.rbCell)
    refine MemSpec.bind (ccRLoop_spec (s := vert (k - (i + 1)))
      (env₁.of_frame lay' (W := fun x ↦ x = 165 ∨ x = 169 ∨ x = 172 ∨ x = 173) (by vr_frame)
        (fun x h ↦ by omega))
      lay' val ob (by vr_val) (by vr_read hout) (by vr_read) (by vr_read)) ?_
    rintro c₅ m₅ ⟨h155, f5, hc5⟩
    have fB : FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 176)) m₁ m₅ :=
      FrameOn.trans (by vr_frame) (f5.mono fun x h ↦ by omega)
    have env₅ := env₁.of_frame lay' fB (fun x h ↦ by omega)
    have r170 : Holds m₅ 170 (X + (k - (i + 1)) * k) := by
      rw [Holds, f5.read (by omega) (by omega)]; vr_read hxr
    have r171 : Holds m₅ 171 (MS + (k - (i + 1))) := by
      rw [Holds, f5.read (by omega) (by omega)]; vr_read hms
    have r167 : Holds m₅ 167 (i + 1) := by
      rw [Holds, f5.read (by omega) (by omega)]; vr_read hcnt
    have r169 : Holds m₅ 169 (DBs + vert (k - (i + 1))) := by
      rw [Holds, f5.read (by omega) (by omega)]; vr_val
    mstep copyWordCell_spec (by vr_read env₅.kCell)
    mstep copyWordCell_spec (by vr_read env₅.msCell)
    mstep copyWordCell_spec (by vr_read r170)
    refine MemSpec.bind (ccPLoop_spec (a := k - (i + 1))
      (env₅.of_frame lay' (W := fun x ↦ x = 172 ∨ x = 173 ∨ x = 174) (by vr_frame)
        (fun x h ↦ by omega))
      lay' ha ob2 (by vr_read r169) (by vr_read h155) (by vr_read) (by vr_read) (by vr_val)) ?_
    rintro c₉ m₉ ⟨h155', f9, hc9⟩
    have fC : FrameOn (fun x ↦ x = 155 ∨ (160 ≤ x ∧ x < 176)) m₅ m₉ :=
      FrameOn.trans (by vr_frame) (f9.mono fun x h ↦ by omega)
    have env₉ := env₅.of_frame lay' fC (fun x h ↦ by omega)
    have r170' : Holds m₉ 170 (X + (k - (i + 1)) * k) := by
      rw [Holds, f9.read (by omega) (by omega)]; vr_read r170
    have r171' : Holds m₉ 171 (MS + (k - (i + 1))) := by
      rw [Holds, f9.read (by omega) (by omega)]; vr_read r171
    have r167' : Holds m₉ 167 (i + 1) := by
      rw [Holds, f9.read (by omega) (by omega)]; vr_read r167
    mstep bumpCell_spec (mult := 1) r170' (by vr_read env₉.kCell)
    mstep addConstCell_spec (by vr_read r171')
    mlast subConstCell_spec (by vr_read r167')
    have m1 : (62 * mB + 60) * r ≤ (62 * mB + 87) * r := Nat.mul_le_mul_right r (by omega)
    have m2 : (62 * mB + 87) * (r + k) = (62 * mB + 87) * r + (62 * mB + 87) * k := by ring
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_,
      f.trans (fB.trans (fC.trans (by vr_frame)))⟩, by omega⟩
    rw [key]
    vr_read h155'
  · exact ⟨le_rfl, cnt, by simpa using xr, by simpa using ms, by simpa [ccIter] using oCell,
      FrameOn.refl _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, hout, f⟩, hc⟩
    rw [Nat.sub_zero] at hout
    exact ⟨hout, f, by omega⟩

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

public theorem ccBdEnd_le (p : Fin L.count) :
    L.pieceBdStart p + L.pieceBdCount p ≤ L.B := by
  unfold pieceBdStart pieceBdCount
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ (ne_of_lt h1) h2)]
  exact (Finset.card_le_univ _).trans (by simp)

@[expose] public noncomputable def ccDD (G : SimpleGraph (Fin n)) (p : Fin L.count) (j x : ℕ) :
    ℕ :=
  if h : L.pieceBdStart p + j < L.B ∧ x < n then
    G.dist (L.bdAt ⟨L.pieceBdStart p + j, h.1⟩) ⟨x, h.2⟩
  else 0

@[expose] public noncomputable def ccXB (G : SimpleGraph (Fin n)) (p : Fin L.count) (a b : ℕ) :
    ℕ :=
  if h : a < (L.piece p).card ∧ b < (L.piece p).card then
    L.inDist G p (siMember L p h.1) (siMember L p h.2)
  else 0

public theorem viaBd_eq_ccV (hs : Monotone (L.pieceOf ∘ L.bdAt)) (G : SimpleGraph (Fin n))
    (p : Fin L.count) (c : ℕ) (s t : Fin n) :
    L.viaBd G p c s t = ccV (L.ccDD G p) (L.pieceBdCount p) c s t := by
  have hB := L.ccBdEnd_le p
  have key : ∀ d, d ≤ L.viaBd G p c s t ↔ d ≤ ccV (L.ccDD G p) (L.pieceBdCount p) c s t := by
    intro d
    rw [L.le_viaBd, ccV, le_ccMin]
    refine and_congr_right fun _ ↦ ⟨fun H j hj ↦ ?_, fun H i hi ↦ ?_⟩
    · have hjB : L.pieceBdStart p + j < L.B := by omega
      have hi : (⟨L.pieceBdStart p + j, hjB⟩ : Fin L.B) ∈ L.pieceBd p :=
        (L.mem_pieceBd_iff hs).mpr ⟨Nat.le_add_right _ _, by dsimp only; omega⟩
      have := H _ hi
      unfold ccDD
      rw [dite_eq_left ⟨hjB, s.isLt⟩, dite_eq_left ⟨hjB, t.isLt⟩]
      exact this
    · obtain ⟨h1, h2⟩ := (L.mem_pieceBd_iff hs).mp hi
      have hjB : L.pieceBdStart p + ((i : ℕ) - L.pieceBdStart p) < L.B := by omega
      have := H ((i : ℕ) - L.pieceBdStart p) (by omega)
      unfold ccDD at this
      rw [dite_eq_left ⟨hjB, s.isLt⟩, dite_eq_left ⟨hjB, t.isLt⟩] at this
      have e : (⟨L.pieceBdStart p + ((i : ℕ) - L.pieceBdStart p), hjB⟩ : Fin L.B) = i :=
        Fin.ext (by dsimp only; omega)
      rw [e] at this
      exact this
  exact le_antisymm ((key _).mp le_rfl) ((key _).mpr le_rfl)

end StaticData74

@[expose] public def ccRep {n r : ℕ} (rep : Fin r → Fin n) (j : ℕ) : ℕ :=
  if h : j < r then (rep ⟨j, h⟩ : ℕ) else 0

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

public theorem ccOut_eq {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (G : SimpleGraph (Fin n)) (p : Fin L.count) {r : ℕ} (rep : Fin r → Fin n) :
    ccOut (L.ccDD G p) n (L.piece p).card r (L.pieceBdCount p) (siVert L p) (ccRep rep)
        (L.ccXB G p) =
      (L.piece p).sup (L.smallEcc G p n (Finset.univ.image rep)) := by
  have hs := hv.bd_sorted
  have fit := L.pieceStart_add_card_le p
  have hvert : ∀ a (ha : a < (L.piece p).card), siVert L p a = (siMember L p ha : ℕ) := by
    intro a ha
    unfold siVert siMember
    rw [dite_eq_left (by omega)]
  have eR : ∀ a (ha : a < (L.piece p).card) j (hj : j < r),
      ccV (L.ccDD G p) (L.pieceBdCount p) n (siVert L p a) (ccRep rep j) =
        L.viaBd G p n (siMember L p ha) (rep ⟨j, hj⟩) := by
    intro a ha j hj
    rw [L.viaBd_eq_ccV hs, hvert a ha]
    unfold ccRep
    rw [dite_eq_left hj]
  have eP : ∀ a (ha : a < (L.piece p).card) b (hb : b < (L.piece p).card),
      min (L.ccXB G p a b)
          (ccV (L.ccDD G p) (L.pieceBdCount p) n (siVert L p a) (siVert L p b)) =
        min (L.inDist G p (siMember L p ha) (siMember L p hb))
          (L.viaBd G p n (siMember L p ha) (siMember L p hb)) := by
    intro a ha b hb
    rw [L.viaBd_eq_ccV hs, hvert a ha, hvert b hb]
    unfold ccXB
    rw [dite_eq_left ⟨ha, hb⟩]
  have key : ∀ d, ccOut (L.ccDD G p) n (L.piece p).card r (L.pieceBdCount p) (siVert L p)
      (ccRep rep) (L.ccXB G p) ≤ d ↔
      (L.piece p).sup (L.smallEcc G p n (Finset.univ.image rep)) ≤ d := by
    intro d
    rw [ccOut, ccIter_le, Finset.sup_le_iff]
    constructor
    · rintro ⟨-, H⟩ s hsP
      obtain ⟨a, ha, hak, rfl⟩ := si_exists_pos hv hsP
      obtain ⟨HR, HP⟩ := H a hak
      unfold smallEcc
      refine max_le (Finset.sup_le fun x hx ↦ ?_) (Finset.sup_le fun t ht ↦ ?_)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
        have := HR j j.isLt
        rw [eR a hak j j.isLt] at this
        exact this
      · obtain ⟨b, hb, hbk, rfl⟩ := si_exists_pos hv ht
        have := HP b hbk
        rw [eP a hak b hbk] at this
        exact this
    · intro H
      refine ⟨Nat.zero_le _, fun a ha ↦ ⟨fun j hj ↦ ?_, fun b hb ↦ ?_⟩⟩
      · have hsm := H _ (si_mem_piece hv ha (by omega))
        unfold smallEcc at hsm
        have := Finset.sup_le_iff.mp (max_le_iff.mp hsm).1 (rep ⟨j, hj⟩)
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [eR a ha j hj]
        exact this
      · have hsm := H _ (si_mem_piece hv ha (by omega))
        unfold smallEcc at hsm
        have := Finset.sup_le_iff.mp (max_le_iff.mp hsm).2 _ (si_mem_piece hv hb (by omega))
        rw [eP a ha b hb]
        exact this
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

end StaticData74

@[expose] public def ccSetup1 : Stmt :=
  .seq (addConstCell 164 dir74N 1)
  (.seq (bumpCell 165 (dir74Base .staticData) 164 8)
  (.seq (bumpCell 165 165 151 1)
  (.seq (derefWordCell 165 16 156)
  (.seq (bumpCell 165 (dir74Base .staticData) 164 7)
  (.seq (bumpCell 165 165 151 1)
  (.seq (derefWordCell 165 16 157)
  (.seq (bumpCell 157 157 164 3)
  (.seq (bumpCell 157 (dir74Base .staticData) 157 1) (addConstCell 157 157 16)))))))))

@[expose] public def ccSetup2 : Stmt :=
  .seq (bumpCell 165 (dir74Base .staticData) 164 14)
  (.seq (bumpCell 165 165 151 1)
  (.seq (derefWordCell 165 16 159)
  (.seq (bumpCell 165 (dir74Base .staticData) 164 13)
  (.seq (bumpCell 165 165 151 1)
  (.seq (derefWordCell 165 16 158)
  (.seq (mulCells 158 158 dir74N)
  (.seq (bumpCell 158 (dir74Base .staticData) 158 1)
  (.seq (bumpCell 158 158 164 44) (addConstCell 158 158 16)))))))))

@[expose] public def smallCross74 : Stmt :=
  .seq ccSetup1
  (.seq ccSetup2
  (.seq (storeConstCell 0 155)
  (.seq (copyWordCell 156 167)
  (.seq (copyWordCell 152 170)
  (.seq (copyWordCell 157 171) ccSLoop)))))

public theorem ccSetup1_spec {w n SB P k S : ℕ} {m : Mem w}
    (nC : Holds m dir74N n) (sbC : Holds m (dir74Base .staticData) SB) (pC : Holds m 151 P)
    (sz : Holds m (SB + 8 * (n + 1) + P + 16) k) (st : Holds m (SB + 7 * (n + 1) + P + 16) S)
    (lo : 256 ≤ SB) (hi : SB + 16 * (n + 1) + P + 16 < 2 ^ w) :
    MemSpec ccSetup1 m fun c m' ↦ Holds m' 164 (n + 1) ∧ Holds m' 156 k ∧
      Holds m' 157 (SB + (16 + 3 * (n + 1)) + S) ∧
      FrameOn (fun x ↦ (156 ≤ x ∧ x < 158) ∨ (164 ≤ x ∧ x < 166)) m m' ∧ c ≤ 89 := by
  have hN : dir74N = 193 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  unfold ccSetup1
  mstep addConstCell_spec nC
  mstep bumpCell_spec (mult := 8) (by vr_read sbC) (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (by vr_read) (by vr_read sz)
  mstep bumpCell_spec (mult := 7) (by vr_read sbC) (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (by vr_read) (by vr_read st)
  mstep bumpCell_spec (mult := 3) (by vr_read) (by vr_read)
  mstep bumpCell_spec (mult := 1) (by vr_read sbC) (by vr_read)
  mlast addConstCell_spec (by vr_read)
  exact ⟨by vr_read, by vr_read, by vr_val, by vr_frame, by omega⟩

public theorem ccSetup2_spec {w n SB P mB bS : ℕ} {m : Mem w}
    (nC : Holds m dir74N n) (sbC : Holds m (dir74Base .staticData) SB) (pC : Holds m 151 P)
    (n1 : Holds m 164 (n + 1))
    (bc : Holds m (SB + 14 * (n + 1) + P + 16) mB) (bs : Holds m (SB + 13 * (n + 1) + P + 16) bS)
    (lo : 256 ≤ SB) (hi : SB + 16 * (n + 1) + P + 16 < 2 ^ w) :
    MemSpec ccSetup2 m fun c m' ↦ Holds m' 159 mB ∧ Holds m' 158 (SB + stD n + bS * n) ∧
      FrameOn (fun x ↦ (158 ≤ x ∧ x < 160) ∨ x = 165) m m' ∧ c ≤ 143 := by
  have hN : dir74N = 193 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hD : stD n = 16 + 44 * (n + 1) := rfl
  unfold ccSetup2
  mstep bumpCell_spec (mult := 14) (by vr_read sbC) (by vr_read n1)
  mstep bumpCell_spec (mult := 1) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (by vr_read) (by vr_read bc)
  mstep bumpCell_spec (mult := 13) (by vr_read sbC) (by vr_read n1)
  mstep bumpCell_spec (mult := 1) (by vr_read) (by vr_read pC)
  mstep derefWordCell_spec (by vr_read) (by vr_read bs)
  mstep mulCells_spec (by vr_read) (by vr_read nC)
  mstep bumpCell_spec (mult := 1) (by vr_read sbC) (by vr_read)
  mstep bumpCell_spec (mult := 44) (by vr_read) (by vr_read n1)
  mlast addConstCell_spec (by vr_read)
  exact ⟨by vr_read, by vr_val, by vr_frame, by omega⟩

public theorem smallCross74_lay {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) {X Rb r : ℕ}
    (rep : Fin r → Fin n)
    (xLo : 256 ≤ X) (xHi : X + (L.piece p).card * (L.piece p).card < 2 ^ wordWidth 96 n)
    (rbLo : 256 ≤ Rb) (rbHi : Rb + r < 2 ^ wordWidth 96 n) :
    CcLay (wordWidth 96 n) n (L.piece p).card r (L.pieceBdCount p)
      (regionBase n .staticData + stD n + L.pieceBdStart p * n)
      (regionBase n .staticData + (16 + 3 * (n + 1)) + L.pieceStart p) Rb X
      (2 ^ wordWidth 96 n - 1) (L.ccDD ctx.graph p) (siVert L p) (ccRep rep)
      (L.ccXB ctx.graph p) := by
  have hv := h.valid
  have fit := L.pieceStart_add_card_le p
  have hB := L.ccBdEnd_le p
  have hBn := hv.B_le
  obtain ⟨bI, -, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have cap := static74Cells_le_seg n
  have hD : stD n = 16 + 44 * (n + 1) := rfl
  have hcells : static74Cells n = 16 + 44 * (n + 1) + n * n + n * n + n * (n + 1) := by
    unfold static74Cells stO stL stD; ring
  have nn : n * (n + 1) = n * n + n := by ring
  have hm : L.pieceBdStart p * n + L.pieceBdCount p * n ≤ n * n := by
    rw [← add_mul]; exact Nat.mul_le_mul_right n (hB.trans hBn)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, fun j _ x _ ↦ ?_, fun a ha ↦ ?_, fun j hj ↦ ?_,
    fun a ha b hb ↦ ?_⟩
  · unfold StaticData74.ccDD
    split
    · exact (StaticData74.dist_lt_of_connected hv.connected _ _).le
    · exact Nat.zero_le _
  · rw [siVert_eq (by omega)]
    exact Fin.isLt _
  · unfold ccRep
    rw [dite_eq_left hj]
    exact Fin.isLt _
  · unfold StaticData74.ccXB StaticData74.inDist
    rw [dite_eq_left ⟨ha, hb⟩]
    exact seedDist_le _ _ _ _

public theorem smallCross74_ddc {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) :
    ∀ j < L.pieceBdCount p, ∀ x < n,
      Holds m (regionBase n .staticData + stD n + L.pieceBdStart p * n + j * n + x)
        (L.ccDD ctx.graph p j x) := by
  have hB := L.ccBdEnd_le p
  intro j hj x hx
  have hjB : L.pieceBdStart p + j < L.B := by omega
  have e : regionBase n .staticData + stD n + L.pieceBdStart p * n + j * n + x =
      regionBase n .staticData + stD n + ((⟨L.pieceBdStart p + j, hjB⟩ : Fin L.B) : ℕ) * n +
        ((⟨x, hx⟩ : Fin n) : ℕ) := by
    show _ = regionBase n .staticData + stD n + (L.pieceBdStart p + j) * n + x
    ring
  rw [e]
  unfold StaticData74.ccDD
  rw [dite_eq_left ⟨hjB, hx⟩]
  exact h.dist _ _

public theorem smallCross74_vc {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) :
    ∀ a < (L.piece p).card,
      Holds m (regionBase n .staticData + (16 + 3 * (n + 1)) + L.pieceStart p + a)
        (siVert L p a) := by
  have fit := L.pieceStart_add_card_le p
  intro a ha
  have h' : L.pieceStart p + a < n := by omega
  rw [siVert_eq h', show regionBase n .staticData + (16 + 3 * (n + 1)) + L.pieceStart p + a =
    regionBase n .staticData + stVec n 3 + (L.pieceStart p + a) by unfold stVec; omega]
  exact h.member ⟨L.pieceStart p + a, h'⟩

public theorem smallCross74_cells {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) :
    Holds m (regionBase n .staticData + 8 * (n + 1) + (p : ℕ) + 16) (L.piece p).card ∧
    Holds m (regionBase n .staticData + 7 * (n + 1) + (p : ℕ) + 16) (L.pieceStart p) ∧
    Holds m (regionBase n .staticData + 14 * (n + 1) + (p : ℕ) + 16) (L.pieceBdCount p) ∧
    Holds m (regionBase n .staticData + 13 * (n + 1) + (p : ℕ) + 16) (L.pieceBdStart p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show regionBase n .staticData + 8 * (n + 1) + (p : ℕ) + 16 =
      regionBase n .staticData + stVec n 8 + p by unfold stVec; ring]
    exact h.pSize p
  · rw [show regionBase n .staticData + 7 * (n + 1) + (p : ℕ) + 16 =
      regionBase n .staticData + stVec n 7 + p by unfold stVec; ring]
    exact h.pStart p
  · rw [show regionBase n .staticData + 14 * (n + 1) + (p : ℕ) + 16 =
      regionBase n .staticData + stVec n 14 + p by unfold stVec; ring]
    exact h.pBdCount p
  · rw [show regionBase n .staticData + 13 * (n + 1) + (p : ℕ) + 16 =
      regionBase n .staticData + stVec n 13 + p by unfold stVec; ring]
    exact h.pBdStart p

public theorem smallCross74_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {X Rb r : ℕ} {rep : Fin r → Fin n} {m : Mem (wordWidth 96 n)}
    (h : Static74 m ctx L)
    (pC : Holds m 151 p) (xC : Holds m 152 X) (rbC : Holds m 153 Rb) (rC : Holds m 154 r)
    (blk : ∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
      Holds m (X + a * (L.piece p).card + b)
        (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb)))
    (repC : ∀ j : Fin r, Holds m (Rb + j) (rep j))
    (xLo : 256 ≤ X) (xHi : X + (L.piece p).card * (L.piece p).card < 2 ^ wordWidth 96 n)
    (rbLo : 256 ≤ Rb) (rbHi : Rb + r < 2 ^ wordWidth 96 n) :
    MemSpec smallCross74 m fun c m' ↦
      Holds m' 155 ((L.piece p).sup (L.smallEcc ctx.graph p n (Finset.univ.image rep))) ∧
      FrameOn (fun x ↦ 155 ≤ x ∧ x < 176) m m' ∧
      c ≤ (62 * L.pieceBdCount p + 87) * (r + (L.piece p).card) * (L.piece p).card +
        65 * (L.piece p).card + 250 := by
  have hv := h.valid
  have lay := smallCross74_lay h p rep xLo xHi rbLo rbHi
  have pn : (p : ℕ) < n := lt_of_lt_of_le p.isLt hv.count_le
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have q2 := quadratic_le_seg n
  have big : 16 * n + 64 ≤ seg n := by nlinarith
  have low := low_le_seg n
  have fits := static74_fits n
  have hN : dir74N = 193 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  obtain ⟨dN, -, -, -, dB⟩ := h.dirs.dir
  have dS := dB .staticData
  obtain ⟨sz, st, bc, bs⟩ := smallCross74_cells h p
  have hi : regionBase n .staticData + 16 * (n + 1) + (p : ℕ) + 16 < 2 ^ wordWidth 96 n := by
    omega
  have rc : ∀ j < r, Holds m (Rb + j) (ccRep rep j) := by
    intro j hj
    unfold ccRep
    rw [dite_eq_left hj]
    exact repC ⟨j, hj⟩
  have xc : ∀ a < (L.piece p).card, ∀ b < (L.piece p).card,
      Holds m (X + a * (L.piece p).card + b) (L.ccXB ctx.graph p a b) := by
    intro a ha b hb
    unfold StaticData74.ccXB
    rw [dite_eq_left ⟨ha, hb⟩]
    exact blk a b ha hb
  unfold smallCross74
  refine MemSpec.bind (ccSetup1_spec dN dS pC sz st (by omega) hi) ?_
  rintro c₁ m₁ ⟨h164, h156, h157, f1, hc1⟩
  have r1 : ∀ x, x < 2 ^ wordWidth 96 n → (x < 155 ∨ 176 ≤ x) →
      m₁ (BitVec.ofNat _ x) = m (BitVec.ofNat _ x) := fun x h1 h2 ↦ f1.read h1 (by omega)
  refine MemSpec.bind (ccSetup2_spec (by rw [Holds, r1 _ (by omega) (by omega)]; exact dN)
    (by rw [Holds, r1 _ (by omega) (by omega)]; exact dS)
    (by rw [Holds, r1 _ (by omega) (by omega)]; exact pC) h164
    (by rw [Holds, r1 _ (by omega) (by omega)]; exact bc)
    (by rw [Holds, r1 _ (by omega) (by omega)]; exact bs) (by omega) hi) ?_
  rintro c₂ m₂ ⟨h159, h158, f2, hc2⟩
  have f12 : FrameOn (fun x ↦ 155 ≤ x ∧ x < 176) m m₂ :=
    (f1.mono fun x h ↦ by omega).trans (f2.mono fun x h ↦ by omega)
  have r2 : ∀ x, x < 2 ^ wordWidth 96 n → (x < 155 ∨ 176 ≤ x) →
      m₂ (BitVec.ofNat _ x) = m (BitVec.ofNat _ x) := fun x h1 h2 ↦ f12.read h1 (by omega)
  have xC2 : Holds m₂ 152 X := by rw [Holds, r2 _ (by omega) (by omega)]; exact xC
  have rbC2 : Holds m₂ 153 Rb := by rw [Holds, r2 _ (by omega) (by omega)]; exact rbC
  have rC2 : Holds m₂ 154 r := by rw [Holds, r2 _ (by omega) (by omega)]; exact rC
  have h156' : Holds m₂ 156 (L.piece p).card := by
    rw [Holds, f2.read (by omega) (by omega)]; exact h156
  have h157' : Holds m₂ 157 (regionBase n .staticData + (16 + 3 * (n + 1)) + L.pieceStart p) := by
    rw [Holds, f2.read (by omega) (by omega)]; exact h157
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by vr_read h156')
  mstep copyWordCell_spec (by vr_read xC2)
  mstep copyWordCell_spec (by vr_read h157')
  refine MemSpec.mono (ccSLoop_spec (CcEnv.of_data (m0 := m) (f12.trans (by vr_frame)) lay dN
      (smallCross74_ddc h p) (smallCross74_vc h p) rc xc
      (by vr_read rbC2) (by vr_read rC2) (by vr_read h156') (by vr_read h157') (by vr_read h158)
      (by vr_read h159)) lay
    (by vr_read) (by vr_read) (by vr_read xC2) (by vr_read h157')) ?_
  rintro c m' ⟨hout, f, hc⟩
  have e : ((62 * L.pieceBdCount p + 87) * (r + (L.piece p).card) + 65) * (L.piece p).card =
      (62 * L.pieceBdCount p + 87) * (r + (L.piece p).card) * (L.piece p).card +
        65 * (L.piece p).card := by ring
  refine ⟨?_, (f12.trans (by vr_frame)).trans (f.mono fun x h ↦ by omega), ?_⟩
  · rw [← L.ccOut_eq hv ctx.graph p rep]
    exact hout
  · clear * - hc1 hc2 hc e
    omega

public theorem smallCross74_cost_le {k r mB : ℕ} (hm : 1 ≤ mB) :
    (62 * mB + 87) * (r + k) * k + 65 * k + 250 ≤ 250 * (k * mB * (r + k) + k + 1) := by
  have h1 : (62 * mB + 87) * (r + k) * k ≤ 149 * (k * mB * (r + k)) := by
    have : 62 * mB + 87 ≤ 149 * mB := by omega
    calc (62 * mB + 87) * (r + k) * k ≤ (149 * mB) * (r + k) * k := by gcongr
      _ = 149 * (k * mB * (r + k)) := by ring
  omega

public theorem smallCross74_ecc {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {X Rb r : ℕ} {rep : Fin r → Fin n} {m : Mem (wordWidth 96 n)}
    (h : Static74 m ctx L)
    (pC : Holds m 151 p) (xC : Holds m 152 X) (rbC : Holds m 153 Rb) (rC : Holds m 154 r)
    (blk : ∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
      Holds m (X + a * (L.piece p).card + b)
        (L.inDist ctx.graph p (siMember L p ha) (siMember L p hb)))
    (repC : ∀ j : Fin r, Holds m (Rb + j) (rep j))
    (xLo : 256 ≤ X) (xHi : X + (L.piece p).card * (L.piece p).card < 2 ^ wordWidth 96 n)
    (rbLo : 256 ≤ Rb) (rbHi : Rb + r < 2 ^ wordWidth 96 n)
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p)
    (hR : L.RepCover ctx.graph ctx.Δ p i0 (Finset.univ.image rep)) :
    MemSpec smallCross74 m fun c m' ↦
      Holds m' 155 (L.pieceEccMax ctx.graph p) ∧
      FrameOn (fun x ↦ 155 ≤ x ∧ x < 176) m m' ∧
      c ≤ 250 * ((L.piece p).card * L.pieceBdCount p * (r + (L.piece p).card) +
        (L.piece p).card + 1) := by
  obtain ⟨hc, hcl, hclose⟩ := h.small_hyps
  have m1 : 1 ≤ L.pieceBdCount p :=
    Finset.card_pos.mpr (L.pieceBd_nonempty h.valid.rep_bd h.valid.rep_mem p)
  refine MemSpec.mono (smallCross74_spec h pC xC rbC rC blk repC xLo xHi rbLo rbHi) ?_
  rintro c m' ⟨hout, f, hc'⟩
  refine ⟨?_, f, hc'.trans (smallCross74_cost_le m1)⟩
  rw [L.pieceEccMax_eq hc hcl hclose le_rfl hi0 hR]
  exact hout

#print axioms le_ccMin
#print axioms ccMax_le
#print axioms ccMin_le_cap
#print axioms ccMin_succ_ite
#print axioms ccMax_succ_ite
#print axioms cc_min_ite
#print axioms ccIter_le
#print axioms ccSel_spec
#print axioms ccBdLoop_spec
#print axioms cc_row_lt
#print axioms cc_dd_lt
#print axioms CcEnv.of_frame
#print axioms CcEnv.of_data
#print axioms ccVia_spec
#print axioms ccRLoop_spec
#print axioms ccPLoop_spec
#print axioms ccSLoop_spec
#print axioms StaticData74.ccBdEnd_le
#print axioms StaticData74.viaBd_eq_ccV
#print axioms StaticData74.ccOut_eq
#print axioms ccSetup1_spec
#print axioms ccSetup2_spec
#print axioms smallCross74_lay
#print axioms smallCross74_ddc
#print axioms smallCross74_vc
#print axioms smallCross74_cells
#print axioms smallCross74_spec
#print axioms smallCross74_cost_le
#print axioms smallCross74_ecc

end BaselineAudit
