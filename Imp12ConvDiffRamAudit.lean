module

public import Imp12CanonTreeRamAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram Finset

@[expose] public def dfVisits {ι : Type*} (ids : ℕ → ι → ℕ → ℕ) (j j' : ι) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h + 1, o =>
    if ids (h + 1) j o = ids (h + 1) j' o then 1
    else 1 + dfVisits ids j j' h (2 * o) + dfVisits ids j j' h (2 * o + 1)

public theorem dfVisits_eq_diffVisits {ι : Type*} {vs : ι → ℕ → Bool} {H : ℕ}
    {ids : ℕ → ι → ℕ → ℕ} (hc : ∀ h ≤ H, CanonicalAt vs H h (ids h)) (j j' : ι) :
    ∀ h o, h ≤ H → o < 2 ^ (H - h) → dfVisits ids j j' h o = diffVisits (vs j) (vs j') h o
  | 0, o, _, _ => rfl
  | h + 1, o, hH, ho => by
    have hpow : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
      rw [← pow_succ']; congr 1; omega
    simp only [dfVisits, diffVisits, hc (h + 1) hH j j' o o ho ho]
    rw [dfVisits_eq_diffVisits hc j j' h (2 * o) (by omega) (by omega),
      dfVisits_eq_diffVisits hc j j' h (2 * o + 1) (by omega) (by omega)]

public theorem diffIds_congr {ι κ : Type*} (ids : ℕ → ι → ℕ → ℕ) (ids' : ℕ → κ → ℕ → ℕ)
    (j j' : ι) (k k' : κ) (h1 : ∀ h o, ids h j o = ids' h k o)
    (h2 : ∀ h o, ids h j' o = ids' h k' o) :
    ∀ h o, diffIds ids j j' h o = diffIds ids' k k' h o
  | 0, o => by simp only [diffIds, h1, h2]
  | h + 1, o => by
    simp only [diffIds, h1, h2, diffIds_congr ids ids' j j' k k' h1 h2 h (2 * o),
      diffIds_congr ids ids' j j' k k' h1 h2 h (2 * o + 1)]

public theorem dfVisits_congr {ι κ : Type*} (ids : ℕ → ι → ℕ → ℕ) (ids' : ℕ → κ → ℕ → ℕ)
    (j j' : ι) (k k' : κ) (h1 : ∀ h o, ids h j o = ids' h k o)
    (h2 : ∀ h o, ids h j' o = ids' h k' o) :
    ∀ h o, dfVisits ids j j' h o = dfVisits ids' k k' h o
  | 0, o => rfl
  | h + 1, o => by
    simp only [dfVisits, h1, h2, dfVisits_congr ids ids' j j' k k' h1 h2 h (2 * o),
      dfVisits_congr ids ids' j j' k k' h1 h2 h (2 * o + 1)]

@[expose] public def dfIds (I : ℕ → ℕ → ℕ) (H : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun h j o ↦ I h (j * 2 ^ (H - h) + o)

public theorem diffIds_of_eq {ι : Type*} {ids : ℕ → ι → ℕ → ℕ} {j j' : ι} {h o : ℕ}
    (e : ids h j o = ids h j' o) : diffIds ids j j' h o = [] := by
  cases h with
  | zero => simp [diffIds, e]
  | succ h => simp [diffIds, e]

public theorem dfVisits_of_eq {ι : Type*} {ids : ℕ → ι → ℕ → ℕ} {j j' : ι} {h o : ℕ}
    (e : ids h j o = ids h j' o) : dfVisits ids j j' h o = 1 := by
  cases h with
  | zero => rfl
  | succ h => simp [dfVisits, e]

public theorem one_le_dfVisits {ι : Type*} (ids : ℕ → ι → ℕ → ℕ) (j j' : ι) (h o : ℕ) :
    1 ≤ dfVisits ids j j' h o := by
  cases h with
  | zero => simp [dfVisits]
  | succ h => simp only [dfVisits]; split_ifs <;> omega

@[expose] public def dfLoad (D : ℕ) : Stmt :=
  .seq (subConstCell D D 1)
  (.seq (bumpCell (D + 6) (D + 1) D 4)
  (.seq (derefWordCell (D + 6) 0 (D + 7))
  (.seq (derefWordCell (D + 6) 1 (D + 8))
  (.seq (derefWordCell (D + 6) 2 (D + 9))
  (.seq (derefWordCell (D + 6) 3 (D + 10))
  (.seq (bumpCell (D + 11) (D + 2) (D + 7) 1)
  (.seq (derefWordCell (D + 11) 0 (D + 11))
  (.seq (order74OpCells .add (D + 12) (D + 11) (D + 9))
  (.seq (derefWordCell (D + 12) 0 (D + 12))
  (.seq (order74OpCells .add (D + 13) (D + 11) (D + 10))
  (.seq (derefWordCell (D + 13) 0 (D + 13))
  (order74OpCells .eq (D + 14) (D + 12) (D + 13)))))))))))))

@[expose] public def dfEmit (D : ℕ) : Stmt :=
  .seq (order74OpCells .mul (D + 15) (D + 8) (D + 3))
  (.seq (order74OpCells .add (D + 15) (D + 15) (D + 4))
  (.seq (storeWordDeref (D + 15) (D + 5) 0) (addConstCell (D + 5) (D + 5) 1)))

@[expose] public def dfPush (D : ℕ) : Stmt :=
  .seq (subConstCell (D + 7) (D + 7) 1)
  (.seq (storeWordDeref (D + 7) (D + 6) 0)
  (.seq (storeWordDeref (D + 7) (D + 6) 4)
  (.seq (order74OpCells .add (D + 15) (D + 8) (D + 8))
  (.seq (storeWordDeref (D + 15) (D + 6) 5)
  (.seq (addConstCell (D + 15) (D + 15) 1)
  (.seq (storeWordDeref (D + 15) (D + 6) 1)
  (.seq (order74OpCells .add (D + 15) (D + 9) (D + 9))
  (.seq (storeWordDeref (D + 15) (D + 6) 6)
  (.seq (addConstCell (D + 15) (D + 15) 1)
  (.seq (storeWordDeref (D + 15) (D + 6) 2)
  (.seq (order74OpCells .add (D + 15) (D + 10) (D + 10))
  (.seq (storeWordDeref (D + 15) (D + 6) 7)
  (.seq (addConstCell (D + 15) (D + 15) 1)
  (.seq (storeWordDeref (D + 15) (D + 6) 3) (addConstCell D D 2)))))))))))))))

@[expose] public def dfBody (D : ℕ) : Stmt :=
  .seq (dfLoad D) (iteCell (D + 14) (iteCell (D + 7) (dfEmit D) (dfPush D)) (.prim (.wordConst 7 0)))

@[expose] public def dfInit (D : ℕ) : Stmt :=
  .seq (order74OpCells .sub (D + 15) (D + 16) (D + 16))
  (.seq (storeWordDeref (D + 16) (D + 1) 0)
  (.seq (storeWordDeref (D + 15) (D + 1) 1)
  (.seq (storeWordDeref (D + 17) (D + 1) 2)
  (.seq (storeWordDeref (D + 18) (D + 1) 3) (addConstCell D (D + 15) 1)))))

@[expose] public def dfPairProgram (D : ℕ) : Stmt := .seq (dfInit D) (whileCell D (dfBody D))

macro "df_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "df_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

section phases
variable {w : ℕ} {m : Mem w}

public theorem dfLoad_spec {D SB LT L h o tA tB lb idA idB : ℕ}
    (lowSB : D + 19 ≤ SB) (fitSB : SB + 4 * L + 4 ≤ 2 ^ w)
    (lowLT : D + 19 ≤ LT) (fitLT : LT + h < 2 ^ w)
    (lowA : D + 19 ≤ lb + tA) (fitA : lb + tA < 2 ^ w)
    (lowB : D + 19 ≤ lb + tB) (fitB : lb + tB < 2 ^ w)
    (idALt : idA < 2 ^ w) (idBLt : idB < 2 ^ w)
    (cD : m (BitVec.ofNat w D) = some (.word (BitVec.ofNat w (L + 1))))
    (c1 : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)))
    (c2 : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w LT)))
    (f0 : m (BitVec.ofNat w (SB + 4 * L)) = some (.word (BitVec.ofNat w h)))
    (f1 : m (BitVec.ofNat w (SB + 4 * L + 1)) = some (.word (BitVec.ofNat w o)))
    (f2 : m (BitVec.ofNat w (SB + 4 * L + 2)) = some (.word (BitVec.ofNat w tA)))
    (f3 : m (BitVec.ofNat w (SB + 4 * L + 3)) = some (.word (BitVec.ofNat w tB)))
    (tl : m (BitVec.ofNat w (LT + h)) = some (.word (BitVec.ofNat w lb)))
    (ia : m (BitVec.ofNat w (lb + tA)) = some (.word (BitVec.ofNat w idA)))
    (ib : m (BitVec.ofNat w (lb + tB)) = some (.word (BitVec.ofNat w idB))) :
    MemSpec (dfLoad D) m fun k m' ↦ k = 95 ∧
      m' (BitVec.ofNat w D) = some (.word (BitVec.ofNat w L)) ∧
      m' (BitVec.ofNat w (D + 6)) = some (.word (BitVec.ofNat w (SB + 4 * L))) ∧
      m' (BitVec.ofNat w (D + 7)) = some (.word (BitVec.ofNat w h)) ∧
      m' (BitVec.ofNat w (D + 8)) = some (.word (BitVec.ofNat w o)) ∧
      m' (BitVec.ofNat w (D + 9)) = some (.word (BitVec.ofNat w tA)) ∧
      m' (BitVec.ofNat w (D + 10)) = some (.word (BitVec.ofNat w tB)) ∧
      m' (BitVec.ofNat w (D + 14)) =
        some (.word (BitVec.ofNat w (if idA = idB then 1 else 0))) ∧
      Keeps (D + 19) SB SB m m' ∧ Same 0 D m m' ∧ Same (D + 1) (D + 6) m m' ∧
      Same (D + 15) (D + 19) m m' := by
  unfold dfLoad
  mstep subConstCell_spec cD
  mstep bumpCell_spec (mult := 4) (a := SB) (b := L) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := SB + 4 * L) (off := 0) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := SB + 4 * L) (off := 1) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := SB + 4 * L) (off := 2) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := SB + 4 * L) (off := 3) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := LT) (b := h) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := LT + 1 * h) (off := 0) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := lb) (b := tA) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := lb + tA) (off := 0) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := lb) (b := tB) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := lb + tB) (off := 0) (by cell_read) (by cell_read)
  mlast eqCells_spec (dst := D + 14) (a := idA) (b := idB) (by cell_read) (by cell_read) idALt idBLt
  refine ⟨rfl, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, ?_, ?_, ?_, ?_⟩
  · df_keeps
  all_goals df_same

public theorem dfEmit_spec {D cur o W i : ℕ}
    (low : D + 19 ≤ cur) (fit : cur < 2 ^ w)
    (c3 : m (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w W)))
    (c4 : m (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w i)))
    (c5 : m (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w cur)))
    (c8 : m (BitVec.ofNat w (D + 8)) = some (.word (BitVec.ofNat w o))) :
    MemSpec (dfEmit D) m fun k m' ↦ k = 27 ∧
      m' (BitVec.ofNat w cur) = some (.word (BitVec.ofNat w (o * W + i))) ∧
      m' (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w (cur + 1))) ∧
      Keeps (D + 19) cur (cur + 1) m m' ∧ Same 0 (D + 5) m m' ∧ Same (D + 6) (D + 15) m m' ∧
      Same (D + 16) (D + 19) m m' := by
  unfold dfEmit
  mstep order74MulCells_spec (a := o) (b := W) (dst := D + 15) c8 c3
  mstep order74AddCells_spec (a := o * W) (b := i) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := cur) (off := 0) (by cell_read) (by cell_read)
  mlast addConstCell_spec (by cell_read)
  refine ⟨rfl, by cell_read, by cell_read, ?_, ?_, ?_, ?_⟩
  · df_keeps
  all_goals df_same

public theorem dfPush_spec {D p h o tA tB L : ℕ}
    (low : D + 19 ≤ p) (fit : p + 8 ≤ 2 ^ w) (hpos : 1 ≤ h)
    (cD : m (BitVec.ofNat w D) = some (.word (BitVec.ofNat w L)))
    (c6 : m (BitVec.ofNat w (D + 6)) = some (.word (BitVec.ofNat w p)))
    (c7 : m (BitVec.ofNat w (D + 7)) = some (.word (BitVec.ofNat w h)))
    (c8 : m (BitVec.ofNat w (D + 8)) = some (.word (BitVec.ofNat w o)))
    (c9 : m (BitVec.ofNat w (D + 9)) = some (.word (BitVec.ofNat w tA)))
    (c10 : m (BitVec.ofNat w (D + 10)) = some (.word (BitVec.ofNat w tB))) :
    MemSpec (dfPush D) m fun k m' ↦ k = 107 ∧
      m' (BitVec.ofNat w p) = some (.word (BitVec.ofNat w (h - 1))) ∧
      m' (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w (o + o + 1))) ∧
      m' (BitVec.ofNat w (p + 2)) = some (.word (BitVec.ofNat w (tA + tA + 1))) ∧
      m' (BitVec.ofNat w (p + 3)) = some (.word (BitVec.ofNat w (tB + tB + 1))) ∧
      m' (BitVec.ofNat w (p + 4)) = some (.word (BitVec.ofNat w (h - 1))) ∧
      m' (BitVec.ofNat w (p + 5)) = some (.word (BitVec.ofNat w (o + o))) ∧
      m' (BitVec.ofNat w (p + 6)) = some (.word (BitVec.ofNat w (tA + tA))) ∧
      m' (BitVec.ofNat w (p + 7)) = some (.word (BitVec.ofNat w (tB + tB))) ∧
      m' (BitVec.ofNat w D) = some (.word (BitVec.ofNat w (L + 2))) ∧
      Keeps (D + 19) p (p + 8) m m' ∧ Same 0 D m m' ∧ Same (D + 1) (D + 7) m m' ∧
      Same (D + 8) (D + 15) m m' ∧ Same (D + 16) (D + 19) m m' := by
  unfold dfPush
  mstep subConstCell_spec c7
  mstep storeWordDeref_spec (p := p) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 4) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := o) (b := o) (dst := D + 15) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 5) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 1) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := tA) (b := tA) (dst := D + 15) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 6) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 2) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := tB) (b := tB) (dst := D + 15) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 7) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep storeWordDeref_spec (p := p) (off := 3) (by cell_read) (by cell_read)
  mlast addConstCell_spec (by cell_read)
  refine ⟨rfl, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, ?_, ?_, ?_, ?_, ?_⟩
  · df_keeps
  all_goals df_same

end phases

@[expose] public def DfFrame {w : ℕ} (m : Mem w) (H a a' p : ℕ) (x : ℕ × ℕ) : Prop :=
  m (BitVec.ofNat w p) = some (.word (BitVec.ofNat w x.1)) ∧
  m (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w x.2)) ∧
  m (BitVec.ofNat w (p + 2)) = some (.word (BitVec.ofNat w (a * 2 ^ (H - x.1) + x.2))) ∧
  m (BitVec.ofNat w (p + 3)) = some (.word (BitVec.ofNat w (a' * 2 ^ (H - x.1) + x.2)))

@[expose] public def dfRest (I : ℕ → ℕ → ℕ) (H a a' : ℕ) (st : List (ℕ × ℕ)) : List ℕ :=
  st.flatMap (fun x ↦ diffIds (dfIds I H) a a' x.1 x.2)

@[expose] public def dfWork (I : ℕ → ℕ → ℕ) (H a a' : ℕ) (st : List (ℕ × ℕ)) : ℕ :=
  (st.map (fun x ↦ dfVisits (dfIds I H) a a' x.1 x.2)).sum

@[expose] public def DfInv {w : ℕ} (D SB W i cur H a a' : ℕ) (I : ℕ → ℕ → ℕ) (tgt : List ℕ)
    (m : Mem w) (g : List (ℕ × ℕ) × List ℕ) (m' : Mem w) : Prop :=
  m' (BitVec.ofNat w D) = some (.word (BitVec.ofNat w g.1.length)) ∧
  m' (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w (cur + g.2.length))) ∧
  g.2 ++ dfRest I H a a' g.1 = tgt ∧
  (∀ j (hj : j < g.1.length), g.1[j].1 + (g.1.length - 1 - j) ≤ H ∧
    g.1[j].2 < 2 ^ (H - g.1[j].1)) ∧
  (∀ j (hj : j < g.1.length), DfFrame m' H a a' (SB + 4 * (g.1.length - 1 - j)) g.1[j]) ∧
  PositionWords cur (g.2.map (fun o ↦ o * W + i)) m' ∧
  Keeps (D + 19) SB (cur + tgt.length) m m' ∧ Same 0 D m m' ∧ Same (D + 1) (D + 5) m m' ∧
  Same (D + 16) (D + 19) m m' ∧ Same (SB + 4 * (H + 1)) cur m m'

public theorem dfFrame_mk {w : ℕ} {m : Mem w} {H a a' p h o p0 p1 p2 p3 v0 v1 v2 v3 : ℕ}
    (a0 : p0 = p) (a1 : p1 = p + 1) (a2 : p2 = p + 2) (a3 : p3 = p + 3)
    (e0 : v0 = h) (e1 : v1 = o) (e2 : v2 = a * 2 ^ (H - h) + o) (e3 : v3 = a' * 2 ^ (H - h) + o)
    (c0 : m (BitVec.ofNat w p0) = some (.word (BitVec.ofNat w v0)))
    (c1 : m (BitVec.ofNat w p1) = some (.word (BitVec.ofNat w v1)))
    (c2 : m (BitVec.ofNat w p2) = some (.word (BitVec.ofNat w v2)))
    (c3 : m (BitVec.ofNat w p3) = some (.word (BitVec.ofNat w v3))) :
    DfFrame m H a a' p (h, o) := by
  subst a0 a1 a2 a3 e0 e1 e2 e3
  exact ⟨c0, c1, c2, c3⟩

public theorem DfFrame.keeps {w c lo hi H a a' p : ℕ} {x : ℕ × ℕ} {m m' : Mem w}
    (f : DfFrame m H a a' p x) (k : Keeps c lo hi m m') (low : c ≤ p)
    (off : p + 4 ≤ lo ∨ hi ≤ p) (fit : p + 4 ≤ 2 ^ w) : DfFrame m' H a a' p x := by
  obtain ⟨f0, f1, f2, f3⟩ := f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [k.read (by omega) (by omega) (by omega)]; exact f0
  · rw [k.read (by omega) (by omega) (by omega)]; exact f1
  · rw [k.read (by omega) (by omega) (by omega)]; exact f2
  · rw [k.read (by omega) (by omega) (by omega)]; exact f3

public theorem dfPW_keeps {w c lo hi base : ℕ} {xs : List ℕ} {m m' : Mem w}
    (pw : PositionWords base xs m) (k : Keeps c lo hi m m') (low : c ≤ base)
    (off : base + xs.length ≤ lo ∨ hi ≤ base) (fit : base + xs.length ≤ 2 ^ w) :
    PositionWords base xs m' := fun j hj ↦
  (k.read (by omega) (by omega) (by omega)).trans (pw j hj)

public theorem df_idx_lt {a Q o X : ℕ} (ha : a < Q) (ho : o < X) : a * X + o < Q * X := by
  calc a * X + o < a * X + X := by omega
    _ = (a + 1) * X := by ring
    _ ≤ Q * X := Nat.mul_le_mul_right _ ha

public theorem df_two_pow {H h : ℕ} (hh : h + 1 ≤ H) : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
  rw [← pow_succ']; congr 1; omega

public theorem dfBody_spec {w D SB LT W i cur H Q a a' : ℕ} {lb : ℕ → ℕ} {I : ℕ → ℕ → ℕ}
    {tgt : List ℕ} {m m₁ : Mem w} {x : ℕ × ℕ} {rest : List (ℕ × ℕ)} {E : List ℕ}
    (ha : a < Q) (ha' : a' < Q)
    (tblLo : D + 19 ≤ LT) (tblHi : LT + H + 1 ≤ SB)
    (treeLo : ∀ h, h ≤ H → D + 19 ≤ lb h) (treeHi : ∀ h, h ≤ H → lb h + Q * 2 ^ (H - h) ≤ SB)
    (stk : SB + 4 * (H + 1) ≤ cur) (fits : cur + tgt.length < 2 ^ w)
    (idLt : ∀ h t, h ≤ H → t < Q * 2 ^ (H - h) → I h t < 2 ^ w)
    (c1 : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)))
    (c2 : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w LT)))
    (c3 : m (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w W)))
    (c4 : m (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w i)))
    (tbl : ∀ h, h ≤ H → m (BitVec.ofNat w (LT + h)) = some (.word (BitVec.ofNat w (lb h))))
    (tree : ∀ h, h ≤ H → ∀ t, t < Q * 2 ^ (H - h) →
      m (BitVec.ofNat w (lb h + t)) = some (.word (BitVec.ofNat w (I h t))))
    (inv : DfInv D SB W i cur H a a' I tgt m (x :: rest, E) m₁) :
    MemSpec (dfBody D) m₁ fun k m' ↦ ∃ g', DfInv D SB W i cur H a a' I tgt m g' m' ∧
      dfWork I H a a' g'.1 < dfWork I H a a' (x :: rest) ∧
      k + 4 + 215 * dfWork I H a a' g'.1 ≤ 215 * dfWork I H a a' (x :: rest) := by
  obtain ⟨cD, c5, eq, hts, frs, pw, kp, s0, s15, s16, sO⟩ := inv
  obtain ⟨h, o⟩ := x
  have ht0 := hts 0 (by simp)
  have fr0 := frs 0 (by simp)
  simp only [List.length_cons, List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
    at ht0 fr0 cD
  obtain ⟨hH, ho⟩ := ht0
  obtain ⟨f0, f1, f2, f3⟩ := fr0
  dsimp only at f0 f1 f2 f3 hH ho
  have tAlt : a * 2 ^ (H - h) + o < Q * 2 ^ (H - h) := df_idx_lt ha ho
  have tBlt : a' * 2 ^ (H - h) + o < Q * 2 ^ (H - h) := df_idx_lt ha' ho
  have lbLo := treeLo h (by omega)
  have lbHi := treeHi h (by omega)
  have tl : m₁ (BitVec.ofNat w (LT + h)) = some (.word (BitVec.ofNat w (lb h))) := by
    rw [kp.read (by omega) (by omega) (Or.inl (by omega))]; exact tbl h (by omega)
  have ia : m₁ (BitVec.ofNat w (lb h + (a * 2 ^ (H - h) + o))) =
      some (.word (BitVec.ofNat w (I h (a * 2 ^ (H - h) + o)))) := by
    rw [kp.read (by omega) (by omega) (Or.inl (by omega))]; exact tree h (by omega) _ tAlt
  have ib : m₁ (BitVec.ofNat w (lb h + (a' * 2 ^ (H - h) + o))) =
      some (.word (BitVec.ofNat w (I h (a' * 2 ^ (H - h) + o)))) := by
    rw [kp.read (by omega) (by omega) (Or.inl (by omega))]; exact tree h (by omega) _ tBlt
  have m1 : m₁ (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)) := by
    rw [s15.read (by omega) (by omega) (by omega)]; exact c1
  have m2 : m₁ (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w LT)) := by
    rw [s15.read (by omega) (by omega) (by omega)]; exact c2
  have m3 : m₁ (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w W)) := by
    rw [s15.read (by omega) (by omega) (by omega)]; exact c3
  have m4 : m₁ (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w i)) := by
    rw [s15.read (by omega) (by omega) (by omega)]; exact c4
  have tgtLen : E.length + (dfRest I H a a' ((h, o) :: rest)).length = tgt.length := by
    rw [← eq, List.length_append]
  have restEq : dfRest I H a a' ((h, o) :: rest) =
      diffIds (dfIds I H) a a' h o ++ dfRest I H a a' rest := by
    simp [dfRest, List.flatMap_cons]
  have workEq : dfWork I H a a' ((h, o) :: rest) =
      dfVisits (dfIds I H) a a' h o + dfWork I H a a' rest := by
    simp [dfWork]

  have restIdx : ∀ j (hj : j < rest.length), rest[j].1 + (rest.length - 1 - j) ≤ H ∧
      rest[j].2 < 2 ^ (H - rest[j].1) := by
    intro j hj
    have := hts (j + 1) (by simp; omega)
    simp only [List.length_cons, List.getElem_cons_succ] at this
    rwa [show rest.length + 1 - 1 - (j + 1) = rest.length - 1 - j by omega] at this
  have restFr : ∀ j (hj : j < rest.length),
      DfFrame m₁ H a a' (SB + 4 * (rest.length - 1 - j)) rest[j] := by
    intro j hj
    have := frs (j + 1) (by simp; omega)
    simp only [List.length_cons, List.getElem_cons_succ] at this
    rwa [show rest.length + 1 - 1 - (j + 1) = rest.length - 1 - j by omega] at this
  refine MemSpec.bind (dfLoad_spec (L := rest.length) (lb := lb h)
    (idA := I h (a * 2 ^ (H - h) + o)) (idB := I h (a' * 2 ^ (H - h) + o)) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (idLt h _ (by omega) tAlt) (idLt h _ (by omega) tBlt) cD m1 m2 f0 f1 f2 f3 tl ia ib) ?_
  rintro k₁ m₂ ⟨rfl, d0, d6, d7, d8, d9, d10, d14, kL, sL0, sL1, sL15⟩
  have m25 : m₂ (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w (cur + E.length))) := by
    rw [sL1.read (by omega) (by omega) (by omega)]; exact c5
  by_cases e : I h (a * 2 ^ (H - h) + o) = I h (a' * 2 ^ (H - h) + o)
  ·
    simp only [e, ↓reduceIte] at d14
    refine MemSpec.iteCell_nonzero d14 (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    refine MemSpec.mono (wordConst_spec 7 (by omega)) ?_
    rintro k₂ m₃ ⟨rfl, rfl⟩
    have dnil : diffIds (dfIds I H) a a' h o = [] := diffIds_of_eq (by simpa [dfIds] using e)
    have v1 : dfVisits (dfIds I H) a a' h o = 1 := dfVisits_of_eq (by simpa [dfIds] using e)
    refine ⟨(rest, E), ⟨d0, m25, ?_, restIdx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [← eq, restEq, dnil, List.nil_append]
    · intro j hj
      exact (restFr j hj).keeps kL (by omega) (Or.inr (by omega)) (by omega)
    · exact dfPW_keeps pw kL (by omega) (Or.inr (by omega)) (by simp; omega)
    · exact kp.trans (kL.mono le_rfl le_rfl (by omega))
    · exact s0.trans sL0
    · exact s15.trans (sL1.mono le_rfl (by omega))
    · exact s16.trans (sL15.mono (by omega) le_rfl)
    · exact sO.trans (kL.same (by omega) (Or.inr (by omega)))
    · simp only; rw [workEq, v1]; omega
    · simp only; rw [workEq, v1]; omega
  · simp only [e, ↓reduceIte] at d14
    refine MemSpec.iteCell_zero (by simpa using d14) ?_ (by omega)
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    ·
      subst h0
      refine MemSpec.iteCell_zero (by simpa using d7) ?_ (by omega)
      refine MemSpec.mono (dfEmit_spec (cur := cur + E.length) (o := o) (W := W) (i := i)
        (by omega) (by omega) (by rw [sL1.read (by omega) (by omega) (by omega)]; exact m3)
        (by rw [sL1.read (by omega) (by omega) (by omega)]; exact m4) m25 d8) ?_
      rintro k₃ m₃ ⟨rfl, e0, e5, ke, se0, se6, se16⟩
      have dleaf : diffIds (dfIds I H) a a' 0 o = [o] := by
        have e' : ¬ I 0 (a * 2 ^ H + o) = I 0 (a' * 2 ^ H + o) := by simpa using e
        simp [diffIds, dfIds, e']
      have v1 : dfVisits (dfIds I H) a a' 0 o = 1 := rfl
      rw [restEq, dleaf] at tgtLen
      simp only [List.length_append, List.length_singleton] at tgtLen
      refine ⟨(rest, E ++ [o]), ⟨?_, ?_, ?_, restIdx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [se0.read (by omega) (by omega) (by omega)]; exact d0
      · simp only [List.length_append, List.length_singleton]
        rw [← Nat.add_assoc]; exact e5
      · rw [← eq, restEq, dleaf, List.append_assoc, List.singleton_append]
      · intro j hj
        exact ((restFr j hj).keeps kL (by omega) (Or.inr (by omega)) (by omega)).keeps ke
          (by omega) (Or.inl (by omega)) (by omega)
      · rw [List.map_append]
        refine positionWords_append ?_ ?_
        · exact dfPW_keeps (dfPW_keeps pw kL (by omega) (Or.inr (by omega)) (by simp; omega))
            ke (by omega) (Or.inl (by simp)) (by simp; omega)
        · intro j hj
          simp only [List.length_map, List.map_cons, List.map_nil, List.length_singleton] at hj ⊢
          have : j = 0 := by omega
          subst this
          simpa using e0
      · exact kp.trans ((kL.mono le_rfl le_rfl (by omega)).trans
          (ke.mono le_rfl (by omega) (by omega)))
      · exact s0.trans (sL0.trans (se0.mono le_rfl (by omega)))
      · exact s15.trans ((sL1.mono le_rfl (by omega)).trans (se0.mono (by omega) le_rfl))
      · exact s16.trans ((sL15.mono (by omega) le_rfl).trans se16)
      · exact sO.trans ((kL.same (by omega) (Or.inr (by omega))).trans
          (ke.same (by omega) (Or.inl (by omega))))
      · simp only; rw [workEq, v1]; omega
      · simp only; rw [workEq, v1]; omega
    ·
      refine MemSpec.iteCell_nonzero d7 (ofNat_word_ne_zero hpos (by omega)) ?_ (by omega)
      refine MemSpec.mono (dfPush_spec (p := SB + 4 * rest.length) (L := rest.length)
        (by omega) (by omega) hpos d0 d6 d7 d8 d9 d10) ?_
      rintro k₃ m₃ ⟨rfl, p0, p1, p2, p3, p4, p5, p6, p7, pD, kq, sp0, sp1, sp8, sp16⟩
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      have hp := df_two_pow (H := H) (h := h') (by omega)
      have dsplit : diffIds (dfIds I H) a a' (h' + 1) o =
          diffIds (dfIds I H) a a' h' (2 * o) ++ diffIds (dfIds I H) a a' h' (2 * o + 1) := by
        simp [diffIds, dfIds, e]
      have vsplit : dfVisits (dfIds I H) a a' (h' + 1) o =
          1 + dfVisits (dfIds I H) a a' h' (2 * o) + dfVisits (dfIds I H) a a' h' (2 * o + 1) := by
        simp [dfVisits, dfIds, e]
      simp only [Nat.add_sub_cancel] at p0 p4
      refine ⟨((h', 2 * o) :: (h', 2 * o + 1) :: rest, E), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ?_, ?_⟩
      · simpa using pD
      · rw [sp1.read (by omega) (by omega) (by omega)]; exact m25
      · rw [← eq, restEq, dsplit]
        simp [dfRest, List.flatMap_cons, List.append_assoc]
      · intro j hj
        simp only [List.length_cons] at hj ⊢
        match j, hj with
        | 0, _ =>
          simp only [List.getElem_cons_zero]
          constructor
          · omega
          · rw [hp]; omega
        | 1, _ =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          constructor
          · omega
          · rw [hp]; omega
        | j + 2, hj =>
          simp only [List.getElem_cons_succ]
          have := restIdx j (by omega)
          rwa [show rest.length + 1 + 1 - 1 - (j + 2) = rest.length - 1 - j by omega]
      · intro j hj
        simp only [List.length_cons] at hj ⊢
        match j, hj with
        | 0, _ =>
          simp only [List.getElem_cons_zero]
          exact dfFrame_mk (by omega) (by omega) (by omega) (by omega) rfl (by ring)
            (by rw [hp]; ring) (by rw [hp]; ring) p4 p5 p6 p7
        | 1, _ =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact dfFrame_mk (by omega) (by omega) (by omega) (by omega) rfl (by ring)
            (by rw [hp]; ring) (by rw [hp]; ring) p0 p1 p2 p3
        | j + 2, hj =>
          simp only [List.getElem_cons_succ]
          rw [show rest.length + 1 + 1 - 1 - (j + 2) = rest.length - 1 - j by omega]
          exact ((restFr j (by omega)).keeps kL (by omega) (Or.inr (by omega)) (by omega)).keeps
            kq (by omega) (Or.inl (by omega)) (by omega)
      · exact dfPW_keeps (dfPW_keeps pw kL (by omega) (Or.inr (by omega)) (by simp; omega))
          kq (by omega) (Or.inr (by omega)) (by simp; omega)
      · exact kp.trans ((kL.mono le_rfl le_rfl (by omega)).trans
          (kq.mono le_rfl (by omega) (by omega)))
      · exact s0.trans (sL0.trans sp0)
      · exact s15.trans ((sL1.mono le_rfl (by omega)).trans (sp1.mono le_rfl (by omega)))
      · exact s16.trans ((sL15.mono (by omega) le_rfl).trans sp16)
      · exact sO.trans ((kL.same (by omega) (Or.inr (by omega))).trans
          (kq.same (by omega) (Or.inr (by omega))))
      · have w2 : dfWork I H a a' ((h', 2 * o) :: (h', 2 * o + 1) :: rest) =
            dfVisits (dfIds I H) a a' h' (2 * o) + dfVisits (dfIds I H) a a' h' (2 * o + 1) +
              dfWork I H a a' rest := by
          simp only [dfWork, List.map_cons, List.sum_cons]; omega
        simp only
        rw [w2, workEq, vsplit]; omega
      · have w2 : dfWork I H a a' ((h', 2 * o) :: (h', 2 * o + 1) :: rest) =
            dfVisits (dfIds I H) a a' h' (2 * o) + dfVisits (dfIds I H) a a' h' (2 * o + 1) +
              dfWork I H a a' rest := by
          simp only [dfWork, List.map_cons, List.sum_cons]; omega
        simp only
        rw [w2, workEq, vsplit]; omega

public theorem dfInit_spec {w D SB H a a' : ℕ} {m : Mem w}
    (low : D + 19 ≤ SB) (fit : SB + 4 ≤ 2 ^ w)
    (c1 : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)))
    (c16 : m (BitVec.ofNat w (D + 16)) = some (.word (BitVec.ofNat w H)))
    (c17 : m (BitVec.ofNat w (D + 17)) = some (.word (BitVec.ofNat w a)))
    (c18 : m (BitVec.ofNat w (D + 18)) = some (.word (BitVec.ofNat w a'))) :
    MemSpec (dfInit D) m fun k m' ↦ k = 41 ∧
      m' (BitVec.ofNat w D) = some (.word (BitVec.ofNat w 1)) ∧
      m' (BitVec.ofNat w SB) = some (.word (BitVec.ofNat w H)) ∧
      m' (BitVec.ofNat w (SB + 1)) = some (.word (BitVec.ofNat w 0)) ∧
      m' (BitVec.ofNat w (SB + 2)) = some (.word (BitVec.ofNat w a)) ∧
      m' (BitVec.ofNat w (SB + 3)) = some (.word (BitVec.ofNat w a')) ∧
      Keeps (D + 19) SB (SB + 4) m m' ∧ Same 0 D m m' ∧ Same (D + 1) (D + 15) m m' ∧
      Same (D + 16) (D + 19) m m' := by
  unfold dfInit
  mstep order74OpCells_spec (op := .sub) (r := BitVec.ofNat w 0) (dst := D + 15) c16 c16
    (by simp [evalWordBinary])
  mstep storeWordDeref_spec (p := SB) (off := 0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := SB) (off := 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := SB) (off := 2) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := SB) (off := 3) (by cell_read) (by cell_read)
  mlast addConstCell_spec (k := 1) (a := 0) (dst := D) (by cell_read)
  refine ⟨rfl, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, ?_, ?_, ?_, ?_⟩
  · df_keeps
  all_goals df_same

public theorem dfPair_spec {w D SB LT W i cur H Q a a' : ℕ} {lb : ℕ → ℕ} {I : ℕ → ℕ → ℕ}
    {m : Mem w}
    (ha : a < Q) (ha' : a' < Q)
    (tblLo : D + 19 ≤ LT) (tblHi : LT + H + 1 ≤ SB)
    (treeLo : ∀ h, h ≤ H → D + 19 ≤ lb h) (treeHi : ∀ h, h ≤ H → lb h + Q * 2 ^ (H - h) ≤ SB)
    (stk : SB + 4 * (H + 1) ≤ cur)
    (fits : cur + (diffIds (dfIds I H) a a' H 0).length < 2 ^ w)
    (idLt : ∀ h t, h ≤ H → t < Q * 2 ^ (H - h) → I h t < 2 ^ w)
    (c1 : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)))
    (c2 : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w LT)))
    (c3 : m (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w W)))
    (c4 : m (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w i)))
    (c5 : m (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w cur)))
    (c16 : m (BitVec.ofNat w (D + 16)) = some (.word (BitVec.ofNat w H)))
    (c17 : m (BitVec.ofNat w (D + 17)) = some (.word (BitVec.ofNat w a)))
    (c18 : m (BitVec.ofNat w (D + 18)) = some (.word (BitVec.ofNat w a')))
    (tbl : ∀ h, h ≤ H → m (BitVec.ofNat w (LT + h)) = some (.word (BitVec.ofNat w (lb h))))
    (tree : ∀ h, h ≤ H → ∀ t, t < Q * 2 ^ (H - h) →
      m (BitVec.ofNat w (lb h + t)) = some (.word (BitVec.ofNat w (I h t)))) :
    MemSpec (dfPairProgram D) m fun k m' ↦
      PositionWords cur ((diffIds (dfIds I H) a a' H 0).map (fun o ↦ o * W + i)) m' ∧
      m' (BitVec.ofNat w (D + 5)) =
        some (.word (BitVec.ofNat w (cur + (diffIds (dfIds I H) a a' H 0).length))) ∧
      Keeps (D + 19) SB (cur + (diffIds (dfIds I H) a a' H 0).length) m m' ∧
      Same 0 D m m' ∧ Same (D + 1) (D + 5) m m' ∧ Same (D + 16) (D + 19) m m' ∧
      Same (SB + 4 * (H + 1)) cur m m' ∧
      k ≤ 215 * dfVisits (dfIds I H) a a' H 0 + 44 := by
  unfold dfPairProgram
  refine MemSpec.bind (dfInit_spec (by omega) (by omega) c1 c16 c17 c18) ?_
  rintro k₀ m₀ ⟨rfl, i0, iS0, iS1, iS2, iS3, ki, si0, si1, si16⟩
  refine MemSpec.mono (MemSpec.whileCell (G := List (ℕ × ℕ) × List ℕ)
    (DfInv D SB W i cur H a a' I (diffIds (dfIds I H) a a' H 0) m)
    (fun g ↦ dfWork I H a a' g.1) (fun g ↦ 215 * dfWork I H a a' g.1) (by omega) ?_ ?_
    (g := ([(H, 0)], [])) ?_) ?_
  · rintro g m' ⟨hc, -⟩
    exact ⟨_, hc⟩
  · rintro ⟨st, E⟩ m₁ v inv hv hz
    cases st with
    | nil =>
      exfalso
      obtain ⟨hc, -⟩ := inv
      rw [hc] at hv
      have := Value.word.inj (Option.some.inj hv)
      exact hz (by rw [← this]; simp)
    | cons x rest =>
      refine MemSpec.mono (dfBody_spec ha ha' tblLo tblHi treeLo treeHi stk fits idLt c1 c2 c3 c4
        tbl tree inv) ?_
      rintro k m' ⟨g', hI, hlt, hc⟩
      exact ⟨g', hI, hlt, hc⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ki.mono le_rfl le_rfl (by omega), si0,
      si1.mono le_rfl (by omega), si16,
      ki.same (by omega) (Or.inr (by omega))⟩
    · simpa using i0
    · rw [si1.read (by omega) (by omega) (by omega)]; simpa using c5
    · simp [dfRest]
    · intro j hj
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp
    · intro j hj
      simp only [List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [List.length_singleton, List.getElem_singleton]
      exact dfFrame_mk (p0 := SB) (p1 := SB + 1) (p2 := SB + 2) (p3 := SB + 3) (v0 := H)
        (v1 := 0) (v2 := a) (v3 := a') (by omega) (by omega) (by omega) (by omega) rfl rfl
        (by simp) (by simp) iS0 iS1 iS2 iS3
    · intro j hj
      simp at hj
  · rintro k m' ⟨⟨st, E⟩, hI, hz, hk⟩
    obtain ⟨hc, c5', eq, hts, -, pw, kp, s0, s15, s16, sO⟩ := hI
    have st0 : st = [] := by
      cases st with
      | nil => rfl
      | cons x rest =>
        exfalso
        have := (hts 0 (by simp)).1
        simp only [List.length_cons, List.getElem_cons_zero] at this hc
        rw [hc] at hz
        exact ofNat_word_ne_zero (Nat.succ_pos rest.length) (by omega)
          (Value.word.inj (Option.some.inj hz))
    subst st0
    simp only [dfRest, List.flatMap_nil, List.append_nil] at eq
    subst eq
    refine ⟨pw, c5', kp, s0, s15, s16, sO, ?_⟩
    simp only [dfWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hk
    omega

public theorem dfPW_same {w lo hi base : ℕ} {xs : List ℕ} {m m' : Mem w}
    (pw : PositionWords base xs m) (s : Same lo hi m m') (low : lo ≤ base)
    (high : base + xs.length ≤ hi) (fit : base + xs.length ≤ 2 ^ w) :
    PositionWords base xs m' := fun j hj ↦
  (s.read (by omega) (by omega) (by omega)).trans (pw j hj)

@[expose] public def dfTableBody (E : ℕ) : Stmt :=
  .seq (storeWordDeref (E + 2) (E + 1) 0)
  (.seq (order74OpCells .add (E + 2) (E + 2) (E + 3))
  (.seq (halveCell (E + 3) (E + 3))
  (.seq (addConstCell (E + 1) (E + 1) 1) (subConstCell E E 1))))

@[expose] public def dfTableProgram (E : ℕ) : Stmt := whileCell E (dfTableBody E)

public theorem df_size_div {Q H j : ℕ} (hj : j ≤ H) : Q * 2 ^ H / 2 ^ j = Q * 2 ^ (H - j) := by
  rw [show Q * 2 ^ H = Q * 2 ^ (H - j) * 2 ^ j by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]]
  exact Nat.mul_div_cancel _ (by positivity)

public theorem df_size_half (Q H j : ℕ) : Q * 2 ^ H / 2 ^ j / 2 = Q * 2 ^ H / 2 ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

@[expose] public def DfTabInv {w : ℕ} (E LT L0 Q H : ℕ) (m : Mem w) (i : ℕ) (m' : Mem w) :
    Prop :=
  i ≤ H + 1 ∧
  m' (BitVec.ofNat w E) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (E + 1)) = some (.word (BitVec.ofNat w (LT + (H + 1 - i)))) ∧
  m' (BitVec.ofNat w (E + 2)) = some (.word (BitVec.ofNat w (levelBase L0 Q H (H + 1 - i)))) ∧
  m' (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w (Q * 2 ^ H / 2 ^ (H + 1 - i)))) ∧
  (∀ h, h < H + 1 - i →
    m' (BitVec.ofNat w (LT + h)) = some (.word (BitVec.ofNat w (levelBase L0 Q H h)))) ∧
  Keeps (E + 4) LT (LT + H + 1) m m' ∧ Same 0 E m m'

public theorem dfTable_spec {w E LT L0 Q H : ℕ} {m : Mem w}
    (ctrl : E + 4 ≤ LT) (fits : LT + H + 1 < 2 ^ w) (sizeFits : Q * 2 ^ H < 2 ^ w)
    (cE : m (BitVec.ofNat w E) = some (.word (BitVec.ofNat w (H + 1))))
    (c1 : m (BitVec.ofNat w (E + 1)) = some (.word (BitVec.ofNat w LT)))
    (c2 : m (BitVec.ofNat w (E + 2)) = some (.word (BitVec.ofNat w L0)))
    (c3 : m (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w (Q * 2 ^ H)))) :
    MemSpec (dfTableProgram E) m fun k m' ↦
      (∀ h, h ≤ H →
        m' (BitVec.ofNat w (LT + h)) = some (.word (BitVec.ofNat w (levelBase L0 Q H h)))) ∧
      Keeps (E + 4) LT (LT + H + 1) m m' ∧ Same 0 E m m' ∧ k ≤ 36 * (H + 1) + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 32) (DfTabInv E LT L0 Q H m) (by omega)
    ?_ ?_ (N := H + 1) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, h1, h2, h3, done, f, same⟩
    generalize hj : H + 1 - (i + 1) = j at h1 h2 h3 done
    have hj1 : H + 1 - i = j + 1 := by omega
    have jH : j ≤ H := by omega
    have szLe : Q * 2 ^ H / 2 ^ j ≤ Q * 2 ^ H := Nat.div_le_self _ _
    have hstep : levelBase L0 Q H j + Q * 2 ^ H / 2 ^ j = levelBase L0 Q H (H + 1 - i) := by
      rw [hj1, df_size_div jH]; rfl
    unfold dfTableBody
    mstep storeWordDeref_spec (p := LT + j) (off := 0) h2 h1
    mstep order74AddCells_spec (a := levelBase L0 Q H j) (b := Q * 2 ^ H / 2 ^ j) (by cell_read)
      (by cell_read)
    mstep halveCell_spec (a := Q * 2 ^ H / 2 ^ j) (dst := E + 3) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show LT + j + 1 = LT + (H + 1 - i) by omega]
    · cell_read [hstep]
    · cell_read [df_size_half, hj1]
    · intro h hh
      by_cases e : h = j
      · subst e; cell_read
      · have := done h (by omega)
        cell_read
    · df_keeps
    · df_same
  · refine ⟨le_rfl, cE, ?_, ?_, ?_, fun h hh ↦ by omega, Keeps.refl _ _ _ m, Same.refl _ _ m⟩
    · simpa using c1
    · simpa [levelBase] using c2
    · simpa using c3
  · rintro k m' ⟨⟨-, -, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun h hh ↦ done h (by omega), f, same, by omega⟩

@[expose] public def dfGatherBody (G : ℕ) : Stmt :=
  .seq (derefWordCell (G + 1) 0 (G + 4))
  (.seq (bumpCell (G + 5) (G + 3) (G + 4) 1)
  (.seq (derefWordCell (G + 5) 0 (G + 5))
  (.seq (storeWordDeref (G + 5) (G + 2) 0)
  (.seq (addConstCell (G + 1) (G + 1) 1)
  (.seq (addConstCell (G + 2) (G + 2) 1) (subConstCell G G 1))))))

@[expose] public def dfGatherProgram (G : ℕ) : Stmt :=
  .seq (whileCell G (dfGatherBody G)) (storeWordDeref (G + 6) (G + 2) 0)

@[expose] public def DfGatherInv {w : ℕ} (G A CB RB N q : ℕ) (ids rid : ℕ → ℕ) (m : Mem w) (i : ℕ)
    (m' : Mem w) : Prop :=
  i ≤ N ∧
  m' (BitVec.ofNat w G) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w (A + (N - i)))) ∧
  m' (BitVec.ofNat w (G + 2)) = some (.word (BitVec.ofNat w (CB + (N - i)))) ∧
  m' (BitVec.ofNat w (G + 3)) = some (.word (BitVec.ofNat w RB)) ∧
  m' (BitVec.ofNat w (G + 6)) = some (.word (BitVec.ofNat w q)) ∧
  (∀ j, j < N - i → m' (BitVec.ofNat w (CB + j)) = some (.word (BitVec.ofNat w (rid (ids j))))) ∧
  Keeps (G + 7) CB (CB + N + 1) m m' ∧ Same 0 G m m'

public theorem dfGather_spec {w G A RB CB N n q : ℕ} {ids rid : ℕ → ℕ} {m : Mem w}
    (ctrlA : G + 7 ≤ A) (srcBelow : A + N ≤ CB) (ctrlR : G + 7 ≤ RB) (repBelow : RB + n ≤ CB)
    (fits : CB + N + 1 < 2 ^ w) (idsLt : ∀ j, j < N → ids j < n)
    (cG : m (BitVec.ofNat w G) = some (.word (BitVec.ofNat w N)))
    (c1 : m (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w A)))
    (c2 : m (BitVec.ofNat w (G + 2)) = some (.word (BitVec.ofNat w CB)))
    (c3 : m (BitVec.ofNat w (G + 3)) = some (.word (BitVec.ofNat w RB)))
    (c6 : m (BitVec.ofNat w (G + 6)) = some (.word (BitVec.ofNat w q)))
    (idsCells : ∀ j, j < N → m (BitVec.ofNat w (A + j)) = some (.word (BitVec.ofNat w (ids j))))
    (ridCells : ∀ v, v < n → m (BitVec.ofNat w (RB + v)) = some (.word (BitVec.ofNat w (rid v)))) :
    MemSpec (dfGatherProgram G) m fun k m' ↦
      (∀ i, i ≤ N → m' (BitVec.ofNat w (CB + i)) =
        some (.word (BitVec.ofNat w (if i < N then rid (ids i) else q)))) ∧
      Keeps (G + 7) CB (CB + N + 1) m m' ∧ Same 0 G m m' ∧ k ≤ 51 * N + 10 := by
  unfold dfGatherProgram
  refine MemSpec.bind (MemSpec.countdown_const (c := 47) (DfGatherInv G A CB RB N q ids rid m)
    (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, h1, h2, h3, h6, done, f, same⟩
    generalize hd : N - (i + 1) = d at h1 h2 done
    have hd1 : N - i = d + 1 := by omega
    have dN : d < N := by omega
    have idl := idsLt d dN
    have rdA : m₁ (BitVec.ofNat w (A + d + 0)) = some (.word (BitVec.ofNat w (ids d))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]; exact idsCells d dN
    have rdR : m₁ (BitVec.ofNat w (RB + 1 * ids d + 0)) =
        some (.word (BitVec.ofNat w (rid (ids d)))) := by
      rw [Nat.add_zero, one_mul, f.read (by omega) (by omega) (Or.inl (by omega))]
      exact ridCells _ idl
    unfold dfGatherBody
    mstep derefWordCell_spec h1 rdA
    mstep bumpCell_spec (mult := 1) (a := RB) (b := ids d) (dst := G + 5) (by cell_read)
      (by cell_read)
    mstep derefWordCell_spec (p := RB + 1 * ids d) (off := 0) (by cell_read)
      (by rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
        cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact rdR)
    mstep storeWordDeref_spec (p := CB + d) (off := 0) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, ?_, by cell_read, by cell_read, ?_,
      ?_, ?_⟩, by omega⟩
    · cell_read [hd1, show A + d + 1 = A + (d + 1) by omega]
    · cell_read [hd1, show CB + d + 1 = CB + (d + 1) by omega]
    · intro j hj
      rw [hd1] at hj
      by_cases e : j = d
      · subst e; cell_read
      · have := done j (by omega)
        cell_read
    · df_keeps
    · df_same
  · refine ⟨le_rfl, cG, ?_, ?_, c3, c6, fun j hj ↦ by omega, Keeps.refl _ _ _ m, Same.refl _ _ m⟩
    · simpa using c1
    · simpa using c2
  · rintro k₁ m₁ ⟨⟨-, -, -, h2, -, h6, done, f, same⟩, hk⟩
    simp only [Nat.sub_zero] at h2 done
    refine MemSpec.mono (storeWordDeref_spec (p := CB + N) (off := 0) h6 h2) ?_
    rintro k₂ m₂ ⟨rfl, rfl⟩
    refine ⟨fun i hi ↦ ?_, ?_, ?_, by omega⟩
    · by_cases e : i = N
      · subst e; simp only [lt_irrefl, ↓reduceIte]; cell_read
      · have hi' : i < N := by omega
        have := done i hi'
        simp only [hi', ↓reduceIte]
        cell_read
    · exact Keeps.update f (by omega) (Or.inr ⟨by omega, by omega⟩)
    · exact Same.update same (by omega) (Or.inr (by omega))

@[expose] public def dfPrevCls (cl : ℕ → ℕ) (a0 i : ℕ) : ℕ := if i = 0 then a0 else cl (i - 1)

@[expose] public def dfScanOut (I : ℕ → ℕ → ℕ) (H W a0 : ℕ) (cl : ℕ → ℕ) (i : ℕ) : List ℕ :=
  (diffIds (dfIds I H) (dfPrevCls cl a0 i) (cl i) H 0).map (fun o ↦ o * W + i)

@[expose] public def dfScanList (I : ℕ → ℕ → ℕ) (H W a0 : ℕ) (cl : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap (dfScanOut I H W a0 cl)

@[expose] public def dfScanWork (I : ℕ → ℕ → ℕ) (H a0 : ℕ) (cl : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, dfVisits (dfIds I H) (dfPrevCls cl a0 i) (cl i) H 0

public theorem dfScanList_succ (I : ℕ → ℕ → ℕ) (H W a0 : ℕ) (cl : ℕ → ℕ) (n : ℕ) :
    dfScanList I H W a0 cl (n + 1) = dfScanList I H W a0 cl n ++ dfScanOut I H W a0 cl n := by
  simp [dfScanList, List.range_succ, List.flatMap_append]

public theorem dfScanList_length_mono (I : ℕ → ℕ → ℕ) (H W a0 : ℕ) (cl : ℕ → ℕ) {d n : ℕ}
    (h : d ≤ n) : (dfScanList I H W a0 cl d).length ≤ (dfScanList I H W a0 cl n).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [dfScanList_succ, List.length_append]; omega

@[expose] public def dfScanBody (D : ℕ) : Stmt :=
  .seq (derefWordCell (D + 20) 0 (D + 18))
  (.seq (dfPairProgram D)
  (.seq (copyWordCell (D + 18) (D + 17))
  (.seq (addConstCell (D + 4) (D + 4) 1)
  (.seq (addConstCell (D + 20) (D + 20) 1) (subConstCell (D + 19) (D + 19) 1)))))

@[expose] public def dfScanProgram (D : ℕ) : Stmt :=
  .seq (dfTableProgram (D + 21)) (whileCell (D + 19) (dfScanBody D))

@[expose] public def DfScanInv {w : ℕ} (D CB LT EB W N H Q L0 a0 : ℕ) (cl : ℕ → ℕ)
    (I : ℕ → ℕ → ℕ) (m : Mem w) (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ N + 1 ∧
  m' (BitVec.ofNat w (D + 19)) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (D + 20)) = some (.word (BitVec.ofNat w (CB + (N + 1 - i)))) ∧
  m' (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w (N + 1 - i))) ∧
  m' (BitVec.ofNat w (D + 17)) =
    some (.word (BitVec.ofNat w (dfPrevCls cl a0 (N + 1 - i)))) ∧
  m' (BitVec.ofNat w (D + 5)) =
    some (.word (BitVec.ofNat w (EB + (dfScanList I H W a0 cl (N + 1 - i)).length))) ∧
  PositionWords EB (dfScanList I H W a0 cl (N + 1 - i)) m' ∧
  (∀ h, h ≤ H →
    m' (BitVec.ofNat w (LT + h)) = some (.word (BitVec.ofNat w (levelBase L0 Q H h)))) ∧
  Keeps (D + 25) LT (EB + (dfScanList I H W a0 cl (N + 1)).length) m m' ∧
  Same 0 D m m' ∧ Same (D + 1) (D + 4) m m' ∧ Same (D + 16) (D + 17) m m'

public theorem dfScan_spec {w D CB LT SB EB W N H Q L0 a0 : ℕ} {cl : ℕ → ℕ} {I : ℕ → ℕ → ℕ}
    {m : Mem w}
    (ha0 : a0 < Q) (hcl : ∀ i, i ≤ N → cl i < Q)
    (ctrl : D + 25 ≤ CB) (clsBelow : CB + N + 1 ≤ L0) (treeBelow : L0 + 2 * (Q * 2 ^ H) ≤ LT)
    (tblBelow : LT + H + 1 ≤ SB) (stk : SB + 4 * (H + 1) ≤ EB)
    (fits : EB + (dfScanList I H W a0 cl (N + 1)).length < 2 ^ w)
    (idLt : ∀ h t, h ≤ H → t < Q * 2 ^ (H - h) → I h t < 2 ^ w)
    (c1 : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)))
    (c2 : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w LT)))
    (c3 : m (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w W)))
    (c4 : m (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w 0)))
    (c5 : m (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w EB)))
    (c16 : m (BitVec.ofNat w (D + 16)) = some (.word (BitVec.ofNat w H)))
    (c17 : m (BitVec.ofNat w (D + 17)) = some (.word (BitVec.ofNat w a0)))
    (c19 : m (BitVec.ofNat w (D + 19)) = some (.word (BitVec.ofNat w (N + 1))))
    (c20 : m (BitVec.ofNat w (D + 20)) = some (.word (BitVec.ofNat w CB)))
    (c21 : m (BitVec.ofNat w (D + 21)) = some (.word (BitVec.ofNat w (H + 1))))
    (c22 : m (BitVec.ofNat w (D + 22)) = some (.word (BitVec.ofNat w LT)))
    (c23 : m (BitVec.ofNat w (D + 23)) = some (.word (BitVec.ofNat w L0)))
    (c24 : m (BitVec.ofNat w (D + 24)) = some (.word (BitVec.ofNat w (Q * 2 ^ H))))
    (cls : ∀ i, i ≤ N → m (BitVec.ofNat w (CB + i)) = some (.word (BitVec.ofNat w (cl i))))
    (tree : ∀ h, h ≤ H → ∀ t, t < Q * 2 ^ (H - h) →
      m (BitVec.ofNat w (levelBase L0 Q H h + t)) = some (.word (BitVec.ofNat w (I h t)))) :
    MemSpec (dfScanProgram D) m fun k m' ↦
      PositionWords EB (dfScanList I H W a0 cl (N + 1)) m' ∧
      m' (BitVec.ofNat w (D + 5)) =
        some (.word (BitVec.ofNat w (EB + (dfScanList I H W a0 cl (N + 1)).length))) ∧
      Keeps (D + 25) LT (EB + (dfScanList I H W a0 cl (N + 1)).length) m m' ∧ Same 0 D m m' ∧
      k ≤ 215 * dfScanWork I H a0 cl (N + 1) + 77 * (N + 1) + 36 * (H + 1) + 6 := by
  have treeLo : ∀ h, h ≤ H → D + 25 ≤ levelBase L0 Q H h := fun h _ ↦ by
    have := le_levelBase (L0 := L0) (Q := Q) (H := H) h; omega
  have treeHi : ∀ h, h ≤ H → levelBase L0 Q H h + Q * 2 ^ (H - h) ≤ LT := fun h hh ↦ by
    have := levelBase_end (L0 := L0) (Q := Q) (H := H) h hh; omega
  have total := dfScanList_length_mono I H W a0 cl (d := 0) (n := N + 1) (by omega)
  unfold dfScanProgram
  refine MemSpec.bind (dfTable_spec (E := D + 21) (LT := LT) (L0 := L0) (Q := Q) (H := H)
    (by omega) (by omega) (by omega) c21 c22 c23 c24) ?_
  rintro k₀ m₀ ⟨tbl0, kt, st0, hk0⟩
  have rd0 : ∀ x, x < D + 21 → m₀ (BitVec.ofNat w x) = m (BitVec.ofNat w x) := fun x hx ↦
    st0.read (by omega) (by omega) hx
  refine MemSpec.mono (MemSpec.countdown
    (DfScanInv D CB LT EB W N H Q L0 a0 cl I m)
    (fun i ↦ 215 * dfVisits (dfIds I H) (dfPrevCls cl a0 (N - i)) (cl (N - i)) H 0 + 73)
    (by omega) ?_ ?_ (N := N + 1) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, h19, h20, h4, h17, h5, pw, tbl, kp, s0, s14, s16⟩
    generalize hd : N + 1 - (i + 1) = d at h20 h4 h17 h5 pw
    have hdN : N - i = d := by omega
    have hd1 : N + 1 - i = d + 1 := by omega
    rw [hdN]
    have dN : d ≤ N := by omega
    have lenStep := dfScanList_succ I H W a0 cl d
    have lenMono := dfScanList_length_mono I H W a0 cl (d := d + 1) (n := N + 1) (by omega)
    rw [lenStep, List.length_append] at lenMono
    have outLen : (dfScanOut I H W a0 cl d).length =
        (diffIds (dfIds I H) (dfPrevCls cl a0 d) (cl d) H 0).length := by
      simp [dfScanOut]
    have hprev : dfPrevCls cl a0 d < Q := by
      unfold dfPrevCls; split_ifs
      · exact ha0
      · exact hcl _ (by omega)
    have clsRd : m₁ (BitVec.ofNat w (CB + d + 0)) = some (.word (BitVec.ofNat w (cl d))) := by
      rw [Nat.add_zero, kp.read (by omega) (by omega) (Or.inl (by omega))]; exact cls d dN
    have m1 : m₁ (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)) := by
      rw [s14.read (by omega) (by omega) (by omega)]; exact c1
    have m2 : m₁ (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w LT)) := by
      rw [s14.read (by omega) (by omega) (by omega)]; exact c2
    have m3 : m₁ (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w W)) := by
      rw [s14.read (by omega) (by omega) (by omega)]; exact c3
    have m16 : m₁ (BitVec.ofNat w (D + 16)) = some (.word (BitVec.ofNat w H)) := by
      rw [s16.read (by omega) (by omega) (by omega)]; exact c16
    have treeM1 : ∀ h, h ≤ H → ∀ t, t < Q * 2 ^ (H - h) →
        m₁ (BitVec.ofNat w (levelBase L0 Q H h + t)) = some (.word (BitVec.ofNat w (I h t))) := by
      intro h hh t ht
      have := treeLo h hh
      have := treeHi h hh
      rw [kp.read (by omega) (by omega) (Or.inl (by omega))]; exact tree h hh t ht
    unfold dfScanBody
    mstep derefWordCell_spec (p := CB + d) (off := 0) h20 clsRd
    refine MemSpec.bind (dfPair_spec (D := D) (SB := SB) (LT := LT) (W := W) (i := d)
      (cur := EB + (dfScanList I H W a0 cl d).length) (H := H) (Q := Q)
      (a := dfPrevCls cl a0 d) (a' := cl d) (lb := levelBase L0 Q H) (I := I)
      hprev (hcl d dN) (by omega) (by omega) (fun h hh ↦ by have := treeLo h hh; omega)
      (fun h hh ↦ by have := treeHi h hh; omega) (by omega) (by omega) idLt
      (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
      (by cell_read) (by cell_read)
      (fun h hh ↦ by have := tbl h hh; cell_read)
      (fun h hh t ht ↦ by
        have := treeM1 h hh t ht; have := treeLo h hh; have := treeHi h hh; cell_read)) ?_
    rintro k₂ m₃ ⟨pw', c5', kp', sp0, sp1, sp16, spO, hk⟩
    have r18 : m₃ (BitVec.ofNat w (D + 18)) = some (.word (BitVec.ofNat w (cl d))) := by
      rw [sp16.read (by omega) (by omega) (by omega)]; cell_read
    have r4 : m₃ (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w d)) := by
      rw [sp1.read (by omega) (by omega) (by omega)]; cell_read
    have r20 : m₃ (BitVec.ofNat w (D + 20)) = some (.word (BitVec.ofNat w (CB + d))) := by
      rw [kp'.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
    have r19 : m₃ (BitVec.ofNat w (D + 19)) = some (.word (BitVec.ofNat w (i + 1))) := by
      rw [kp'.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
    mstep copyWordCell_spec r18
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    have k35 : Keeps (D + 25) LT LT m₃ (cellUpdate (cellUpdate (cellUpdate (cellUpdate m₃
        (D + 17) (.word (BitVec.ofNat w (cl d)))) (D + 4) (.word (BitVec.ofNat w (d + 1))))
        (D + 20) (.word (BitVec.ofNat w (CB + d + 1)))) (D + 19)
        (.word (BitVec.ofNat w (i + 1 - 1)))) := by
      df_keeps
    have k12 : Keeps (D + 19) LT LT m₁ (cellUpdate m₁ (D + 18) (.word (BitVec.ofNat w (cl d)))) :=
      by df_keeps
    unfold DfScanInv
    rw [hd1]
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, by cell_read, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_⟩
    · cell_read [show CB + d + 1 = CB + (d + 1) by omega]
    · cell_read [show dfPrevCls cl a0 (d + 1) = cl d by simp [dfPrevCls]]
    · rw [lenStep, List.length_append, outLen, ← Nat.add_assoc]
      cell_read
    · rw [lenStep]
      refine positionWords_append ?_ ?_
      · refine dfPW_keeps ?_ k35 (by omega) (Or.inr (by omega)) (by omega)
        refine dfPW_same ?_ spO (by omega) (by omega) (by omega)
        exact dfPW_keeps pw k12 (by omega) (Or.inr (by omega)) (by omega)
      · refine dfPW_keeps ?_ k35 (by omega) (Or.inr (by omega)) (by simp [dfScanOut]; omega)
        simpa [dfScanOut] using pw'
    · intro h hh
      have := tbl h hh
      rw [k35.read (by omega) (by omega) (Or.inr (by omega)),
        kp'.read (by omega) (by omega) (Or.inl (by omega))]
      cell_read
    · refine kp.trans (Keeps.trans ?_ ((kp'.mono (by omega) (by omega) (by omega)).trans
        (k35.mono le_rfl le_rfl (by omega))))
      exact k12.mono (by omega) le_rfl (by omega)
    · refine s0.trans (Same.trans ?_ (sp0.trans ?_))
      · df_same
      · df_same
    · refine s14.trans (Same.trans ?_ ((sp1.mono le_rfl (by omega)).trans ?_))
      · df_same
      · df_same
    · refine s16.trans (Same.trans ?_ ((sp16.mono le_rfl (by omega)).trans ?_))
      · df_same
      · df_same
    · omega
  · refine ⟨le_rfl, by rw [rd0 _ (by omega)]; exact c19, ?_, ?_, ?_, ?_, ?_, tbl0,
      kt.mono le_rfl le_rfl (by omega), st0.mono le_rfl (by omega), st0.mono (by omega) (by omega),
      st0.mono (by omega) (by omega)⟩
    · rw [rd0 _ (by omega)]; simpa using c20
    · rw [rd0 _ (by omega)]; simpa using c4
    · rw [rd0 _ (by omega)]; simpa [dfPrevCls] using c17
    · rw [rd0 _ (by omega)]; simpa [dfScanList] using c5
    · intro j hj; simp [dfScanList] at hj
  · rintro k m' ⟨⟨-, -, -, -, -, h5, pw, -, kp, s0, -, -⟩, hk⟩
    simp only [Nat.sub_zero] at h5 pw
    refine ⟨pw, h5, kp, s0, ?_⟩
    have hrefl := Finset.sum_range_reflect
      (fun d ↦ dfVisits (dfIds I H) (dfPrevCls cl a0 d) (cl d) H 0) (N + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    have hsum : ∑ i ∈ range (N + 1),
        (215 * dfVisits (dfIds I H) (dfPrevCls cl a0 (N - i)) (cl (N - i)) H 0 + 73 + 4) =
        215 * dfScanWork I H a0 cl (N + 1) + 77 * (N + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrefl]
      simp [dfScanWork]; ring
    omega

section bridge

variable {α : Type*} [DecidableEq α]

public theorem dfIds_canonical {q H M : ℕ} {T : ℕ → Bool} {I : ℕ → ℕ → ℕ}
    (hc : ∀ h, h ≤ H → CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
      (fun j o ↦ I h (j.val * 2 ^ (H - h) + o))) {a a' : ℕ} (ha : a < q + 1) (ha' : a' < q + 1) :
    diffIds (dfIds I H) a a' H 0 = diffList (tableVec T M q a) (tableVec T M q a') H 0 ∧
      dfVisits (dfIds I H) a a' H 0 = diffVisits (tableVec T M q a) (tableVec T M q a') H 0 := by
  constructor
  · rw [diffIds_congr (dfIds I H) (fun h (j : Fin (q + 1)) o ↦ I h (j.val * 2 ^ (H - h) + o))
      a a' ⟨a, ha⟩ ⟨a', ha'⟩ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) H 0]
    exact canonTree_diffIds hc ⟨a, ha⟩ ⟨a', ha'⟩
  · rw [dfVisits_congr (dfIds I H) (fun h (j : Fin (q + 1)) o ↦ I h (j.val * 2 ^ (H - h) + o))
      a a' ⟨a, ha⟩ ⟨a', ha'⟩ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) H 0]
    exact dfVisits_eq_diffVisits (vs := fun j : Fin (q + 1) ↦ tableVec T M q j.val) hc
      ⟨a, ha⟩ ⟨a', ha'⟩ H 0 le_rfl (by simp)

omit [DecidableEq α] in
public theorem dfPrevCls_clsAt (σ : ℕ → α) (N q : ℕ) (repId : α → ℕ) (i : ℕ) :
    dfPrevCls (clsAt σ N q repId) q i = prevClsAt σ N q repId i := by
  simp [dfPrevCls, prevClsAt]

omit [DecidableEq α] in
public theorem clsAt_lt {σ : ℕ → α} {N q : ℕ} {repId : α → ℕ}
    (hid : ∀ i, i < N → repId (σ i) < q) (i : ℕ) : clsAt σ N q repId i < q + 1 := by
  unfold clsAt; split_ifs with h
  · have := hid i h; omega
  · omega

omit [DecidableEq α] in
public theorem prevClsAt_lt {σ : ℕ → α} {N q : ℕ} {repId : α → ℕ}
    (hid : ∀ i, i < N → repId (σ i) < q) (i : ℕ) : prevClsAt σ N q repId i < q + 1 := by
  unfold prevClsAt; split_ifs
  · omega
  · exact clsAt_lt hid _

@[expose] public def dfPredList (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (H W : ℕ) :
    List ℕ :=
  (List.range (N + 1)).flatMap (fun i ↦
    ((List.range (2 ^ H)).filter (fun s ↦ decide (i ∈ bd (predPos σ N pr (F s))))).map
      (fun s ↦ s * W + i))

public theorem dfScanList_eq_pred {q H M N W : ℕ} {T : ℕ → Bool} {I : ℕ → ℕ → ℕ} {rv : ℕ → α}
    {F : ℕ → Finset α} {σ : ℕ → α} {repId : α → ℕ}
    (hc : ∀ h, h ≤ H → CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
      (fun j o ↦ I h (j.val * 2 ^ (H - h) + o)))
    (hok : RepTableOk T M q rv F) (hid : ∀ i, i < N → repId (σ i) < q)
    (hF : ∀ s, M ≤ s → F s = ∅) :
    dfScanList I H W q (clsAt σ N q repId) (N + 1) =
      dfPredList σ N (fun x ↦ rv (repId x)) F H W := by
  unfold dfScanList dfPredList
  congr 1
  funext i
  unfold dfScanOut
  rw [(dfIds_canonical hc (by rw [dfPrevCls_clsAt]; exact prevClsAt_lt hid i)
    (clsAt_lt hid i)).1, dfPrevCls_clsAt, ← prevVec_eq_tableVec hok hid hF,
    ← repVec_eq_tableVec hok hid hF, diffList_repVec]

public theorem dfScanWork_le {q H M N : ℕ} {T : ℕ → Bool} {I : ℕ → ℕ → ℕ} {rv : ℕ → α}
    {F : ℕ → Finset α} {σ : ℕ → α} {repId : α → ℕ}
    (hc : ∀ h, h ≤ H → CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
      (fun j o ↦ I h (j.val * 2 ^ (H - h) + o)))
    (hok : RepTableOk T M q rv F) (hid : ∀ i, i < N → repId (σ i) < q)
    (hF : ∀ s, M ≤ s → F s = ∅) :
    dfScanWork I H q (clsAt σ N q repId) (N + 1) ≤
      2 * H * ∑ s ∈ range (2 ^ H), (bd (predPos σ N (fun x ↦ rv (repId x)) (F s))).card +
        (N + 1) := by
  refine le_of_eq_of_le ?_ (sum_diffVisits_le σ N (fun x ↦ rv (repId x)) F H)
  unfold dfScanWork
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(dfIds_canonical hc (by rw [dfPrevCls_clsAt]; exact prevClsAt_lt hid i)
    (clsAt_lt hid i)).2, dfPrevCls_clsAt, ← prevVec_eq_tableVec hok hid hF,
    ← repVec_eq_tableVec hok hid hF]

public theorem dfScanWork_le_runs {q H M N : ℕ} {T : ℕ → Bool} {I : ℕ → ℕ → ℕ} {rv : ℕ → α}
    {F : ℕ → Finset α} {σ : ℕ → α} {repId : α → ℕ}
    (hc : ∀ h, h ≤ H → CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
      (fun j o ↦ I h (j.val * 2 ^ (H - h) + o)))
    (hok : RepTableOk T M q rv F) (hid : ∀ i, i < N → repId (σ i) < q)
    (hF : ∀ s, M ≤ s → F s = ∅) (hMH : M ≤ 2 ^ H) :
    dfScanWork I H q (clsAt σ N q repId) (N + 1) ≤
      2 * H * ∑ s ∈ range M, ((bd (exactPos σ N (F s))).card +
        2 * (excPos σ N (fun x ↦ rv (repId x)) (F s)).card) + (N + 1) := by
  have h1 := dfScanWork_le hc hok hid hF
  have h2 : ∑ s ∈ range (2 ^ H), (bd (predPos σ N (fun x ↦ rv (repId x)) (F s))).card =
      ∑ s ∈ range M, (bd (predPos σ N (fun x ↦ rv (repId x)) (F s))).card := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr hMH) fun s hs hns ↦ ?_
    rw [hF s (by simpa using hns)]
    simp [predPos, posSet]
  have h3 := sum_bd_predPos_le σ N (fun x ↦ rv (repId x)) F M
  rw [h2] at h1
  have := Nat.mul_le_mul_left (2 * H) h3
  omega

public theorem dfScanPred_spec {w D CB LT SB EB W N H q M L0 sId : ℕ} {T : ℕ → Bool}
    {ids : ℕ → ℕ → ℕ} {rv : ℕ → α} {F : ℕ → Finset α} {σ : ℕ → α} {repId : α → ℕ}
    {m : Mem w}
    (hok : RepTableOk T M q rv F) (hid : ∀ i, i < N → repId (σ i) < q)
    (hF : ∀ s, M ≤ s → F s = ∅)
    (hids : ∀ h, h ≤ H →
      (∀ t, t < (q + 1) * 2 ^ (H - h) →
        m (BitVec.ofNat w (levelBase L0 (q + 1) H h + t)) =
          some (.word (BitVec.ofNat w (ids h t))) ∧ ids h t < sId) ∧
      CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
        (fun j o ↦ ids h (j.val * 2 ^ (H - h) + o)))
    (idFits : sId ≤ 2 ^ w)
    (ctrl : D + 25 ≤ CB) (clsBelow : CB + N + 1 ≤ L0)
    (treeBelow : L0 + 2 * ((q + 1) * 2 ^ H) ≤ LT)
    (tblBelow : LT + H + 1 ≤ SB) (stk : SB + 4 * (H + 1) ≤ EB)
    (fits : EB + (dfPredList σ N (fun x ↦ rv (repId x)) F H W).length < 2 ^ w)
    (c1 : m (BitVec.ofNat w (D + 1)) = some (.word (BitVec.ofNat w SB)))
    (c2 : m (BitVec.ofNat w (D + 2)) = some (.word (BitVec.ofNat w LT)))
    (c3 : m (BitVec.ofNat w (D + 3)) = some (.word (BitVec.ofNat w W)))
    (c4 : m (BitVec.ofNat w (D + 4)) = some (.word (BitVec.ofNat w 0)))
    (c5 : m (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w EB)))
    (c16 : m (BitVec.ofNat w (D + 16)) = some (.word (BitVec.ofNat w H)))
    (c17 : m (BitVec.ofNat w (D + 17)) = some (.word (BitVec.ofNat w q)))
    (c19 : m (BitVec.ofNat w (D + 19)) = some (.word (BitVec.ofNat w (N + 1))))
    (c20 : m (BitVec.ofNat w (D + 20)) = some (.word (BitVec.ofNat w CB)))
    (c21 : m (BitVec.ofNat w (D + 21)) = some (.word (BitVec.ofNat w (H + 1))))
    (c22 : m (BitVec.ofNat w (D + 22)) = some (.word (BitVec.ofNat w LT)))
    (c23 : m (BitVec.ofNat w (D + 23)) = some (.word (BitVec.ofNat w L0)))
    (c24 : m (BitVec.ofNat w (D + 24)) = some (.word (BitVec.ofNat w ((q + 1) * 2 ^ H))))
    (cls : ∀ i, i ≤ N →
      m (BitVec.ofNat w (CB + i)) = some (.word (BitVec.ofNat w (clsAt σ N q repId i)))) :
    MemSpec (dfScanProgram D) m fun k m' ↦
      PositionWords EB (dfPredList σ N (fun x ↦ rv (repId x)) F H W) m' ∧
      m' (BitVec.ofNat w (D + 5)) = some (.word (BitVec.ofNat w
        (EB + (dfPredList σ N (fun x ↦ rv (repId x)) F H W).length))) ∧
      Keeps (D + 25) LT (EB + (dfPredList σ N (fun x ↦ rv (repId x)) F H W).length) m m' ∧
      Same 0 D m m' ∧
      k ≤ 215 * (2 * H * ∑ s ∈ range (2 ^ H),
        (bd (predPos σ N (fun x ↦ rv (repId x)) (F s))).card + (N + 1)) +
        77 * (N + 1) + 36 * (H + 1) + 6 := by
  have hc : ∀ h, h ≤ H → CanonicalAt (fun j : Fin (q + 1) ↦ tableVec T M q j.val) H h
      (fun j o ↦ ids h (j.val * 2 ^ (H - h) + o)) := fun h hh ↦ (hids h hh).2
  have heq := dfScanList_eq_pred (W := W) hc hok hid hF
  have hwork := dfScanWork_le hc hok hid hF
  refine MemSpec.mono (dfScan_spec (D := D) (CB := CB) (LT := LT) (SB := SB) (EB := EB) (W := W)
    (N := N) (H := H) (Q := q + 1) (L0 := L0) (a0 := q) (cl := clsAt σ N q repId) (I := ids)
    (by omega) (fun i _ ↦ clsAt_lt hid i) ctrl clsBelow treeBelow tblBelow stk
    (by rw [heq]; exact fits)
    (fun h t hh ht ↦ by have := ((hids h hh).1 t ht).2; omega)
    c1 c2 c3 c4 c5 c16 c17 c19 c20 c21 c22 c23 c24 cls
    (fun h hh t ht ↦ ((hids h hh).1 t ht).1)) ?_
  rintro k m' ⟨pw, h5, kp, s0, hk⟩
  rw [heq] at pw h5 kp
  refine ⟨pw, h5, kp, s0, ?_⟩
  have := Nat.mul_le_mul_left 215 hwork
  omega

@[expose] public def dfPredRow (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (s : ℕ) :
    List ℕ :=
  (List.range (N + 1)).filter (fun i ↦ decide (i ∈ bd (predPos σ N pr (F s))))

public theorem dfPredRow_nodup (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (s : ℕ) :
    (dfPredRow σ N pr F s).Nodup :=
  List.nodup_range.filter _

public theorem mem_dfPredRow (σ : ℕ → α) (N : ℕ) (pr : α → α) (F : ℕ → Finset α) (s i : ℕ) :
    i ∈ dfPredRow σ N pr F s ↔ i ∈ bd (predPos σ N pr (F s)) := by
  unfold dfPredRow
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨Finset.mem_range.mp (bd_subset_range (posSet_subset _ _ _) h), h⟩

public theorem dfPredRow_lt {σ : ℕ → α} {N : ℕ} {pr : α → α} {F : ℕ → Finset α} {W : ℕ}
    (hW : N < W) (s : ℕ) : ∀ e ∈ dfPredRow σ N pr F s, e < W := by
  intro e he
  have := List.mem_range.mp (List.mem_filter.mp he).1
  omega

public theorem dfPredList_perm {σ : ℕ → α} {N : ℕ} {pr : α → α} {F : ℕ → Finset α} {H W M : ℕ}
    (hW : N < W) (hMH : M ≤ 2 ^ H) (hF : ∀ s, M ≤ s → F s = ∅) :
    (dfPredList σ N pr F H W).Perm
      ((List.range M).flatMap (fun s ↦ packRow W s (dfPredRow σ N pr F s))) := by
  have key : ∀ s i s' i', i < W → i' < W → s * W + i = s' * W + i' → s = s' ∧ i = i' := by
    intro s i s' i' hi hi' e
    have h1 := pack_div (s := s) hi
    have h2 := pack_div (s := s') hi'
    have h3 := pack_mod (s := s) hi
    have h4 := pack_mod (s := s') hi'
    rw [e] at h1 h3
    constructor <;> omega
  have emp : ∀ s i, i ∈ bd (predPos σ N pr (F s)) → s < M := by
    intro s i hi
    by_contra hs
    rw [hF s (by omega)] at hi
    simp [predPos, posSet] at hi
  refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr ?_
  · unfold dfPredList
    refine List.nodup_flatMap.mpr ⟨fun i hi ↦ ?_, ?_⟩
    · have := List.mem_range.mp hi
      exact (List.nodup_range.filter _).map
        (fun s s' e ↦ (key s i s' i (by omega) (by omega) e).1)
    · refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij x hx hx' ↦ ?_
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hx hx'
      obtain ⟨s, -, rfl⟩ := hx
      obtain ⟨s', -, e⟩ := hx'
      have := List.mem_range.mp hi
      have := List.mem_range.mp hj
      exact hij (key s' j s i (by omega) (by omega) e).2.symm
  · refine List.nodup_flatMap.mpr ⟨fun s _ ↦ ?_, ?_⟩
    · exact (dfPredRow_nodup σ N pr F s).map (fun i i' e ↦ by simpa using e)
    · refine List.nodup_range.pairwise_of_forall_ne fun s _ t _ hst x hx hx' ↦ ?_
      simp only [packRow, List.mem_map] at hx hx'
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨i', hi', e⟩ := hx'
      have := dfPredRow_lt hW s i hi
      have := dfPredRow_lt hW t i' hi'
      exact hst (key t i' s i (by omega) (by omega) e).1.symm
  · intro x
    simp only [dfPredList, packRow, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, mem_dfPredRow]
    constructor
    · rintro ⟨i, -, s, ⟨-, hb⟩, rfl⟩
      exact ⟨s, emp s i hb, i, hb, rfl⟩
    · rintro ⟨s, hs, i, hb, rfl⟩
      have := Finset.mem_range.mp (bd_subset_range (posSet_subset _ _ _) hb)
      exact ⟨i, this, s, ⟨by omega, hb⟩, rfl⟩

end bridge

#print axioms dfVisits_eq_diffVisits
#print axioms diffIds_congr
#print axioms dfVisits_congr
#print axioms diffIds_of_eq
#print axioms dfVisits_of_eq
#print axioms one_le_dfVisits
#print axioms dfLoad_spec
#print axioms dfEmit_spec
#print axioms dfPush_spec
#print axioms dfFrame_mk
#print axioms DfFrame.keeps
#print axioms dfPW_keeps
#print axioms df_idx_lt
#print axioms df_two_pow
#print axioms dfBody_spec
#print axioms dfInit_spec
#print axioms dfPair_spec
#print axioms dfPW_same
#print axioms df_size_div
#print axioms df_size_half
#print axioms dfTable_spec
#print axioms dfGather_spec
#print axioms dfScanList_succ
#print axioms dfScanList_length_mono
#print axioms dfScan_spec
#print axioms dfIds_canonical
#print axioms dfPrevCls_clsAt
#print axioms clsAt_lt
#print axioms prevClsAt_lt
#print axioms dfScanList_eq_pred
#print axioms dfScanWork_le
#print axioms dfScanWork_le_runs
#print axioms dfScanPred_spec
#print axioms dfPredRow_nodup
#print axioms mem_dfPredRow
#print axioms dfPredRow_lt
#print axioms dfPredList_perm

end ImproveAudit
