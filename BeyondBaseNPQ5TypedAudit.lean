module

public import BeyondBaseNPProduceAudit
public import BeyondBaseNPGeomClassAudit
public import BeyondImp035Step5Audit
public import BeyondImp038NPCatalogueAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPQ5Typed

open UDG.Ram BaseNPLift BaseNPMergeSafe BaseNPSetupKeys BaseNPGeomClass BaseNPTarget BaselineAudit Set

section Leaf

variable {w : ℕ} {L : Set ℝ}

public theorem proj74RealConst_gen {A : Set ℝ} {dst : ℕ} {q : ℚ} {σ : Store w}
    (hq : ((q : ℚ) : ℝ) ∈ A) : GeneratesAt A (proj74RealConst dst q) σ := by
  unfold proj74RealConst
  exact GeneratesAt.seq (GT.prim (K := fun _ ↦ True) (Next.realConst hq trivial)).gen
    fun _ _ _ σ₁ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁

public theorem proj74RealAdd_gen {d dst a b : ℕ} {x y : ℝ} {σ : Store w}
    (aC : σ.memory (BitVec.ofNat w a) = some (.real x))
    (bC : σ.memory (BitVec.ofNat w b) = some (.real y))
    (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) :
    GeneratesAt (Adm L (d + 1)) (proj74RealOp .add dst a b) σ := by
  refine GT.gen (Q := fun _ ↦ True) ?_
  unfold proj74RealOp loadRealReg storeRealReg
  repeat' gs2
  all_goals trivial

public theorem q5AdvanceIJ_gen {d : ℕ} {x y : ℝ} {σ : Store w} (fits : 256 < 2 ^ w)
    (iC : σ.memory (BitVec.ofNat w 161) = some (.real x))
    (jC : σ.memory (BitVec.ofNat w 162) = some (.real y))
    (hx : x ∈ Adm L d) (hy : y ∈ Adm L d) (one : ((1 : ℚ) : ℝ) ∈ Adm L d)
    (three : ((3 : ℚ) : ℝ) ∈ Adm L d) (mtwo : ((-2 : ℚ) : ℝ) ∈ Adm L d) :
    GeneratesAt (Adm L (d + 1)) q5AdvanceIJ σ := by
  have up : Adm L d ⊆ Adm L (d + 1) := Adm.mono L (Nat.le_succ d)
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at iC jC
  unfold q5AdvanceIJ
  gstepG (proj74RealConst_gen (up one)) ; (proj74RealConst_spec (dst := 155) (q := 1))
  gstepG (proj74RealAdd_gen (d := d) (by rw [hmem]; cell_read) (by rw [hmem]; cell_read) hy one) ;
    (proj74RealOp_spec (op := .add) (dst := 162) (z := y + ((1 : ℚ) : ℝ)) (by cell_read)
      (by cell_read) rfl)
  gstepG (proj74RealConst_gen (up three)) ; (proj74RealConst_spec (dst := 155) (q := 3))
  gstep (q5RealEq_spec (dst := 156) (by cell_read) (by cell_read))
  gstepG (proj74RealConst_gen (up one)) ; (proj74RealConst_spec (dst := 155) (q := 1))
  refine iteCell_gen hmem (fun σ₁ _ ↦ GeneratesAt.of_noNew (by rfl) σ₁) fun σc v hmem _ _ ↦ ?_
  gstepG (proj74RealConst_gen (up mtwo)) ; (proj74RealConst_spec (dst := 162) (q := -2))
  exact proj74RealAdd_gen (by rw [hmem]; cell_read) (by rw [hmem]; cell_read) hx one

end Leaf

section States

variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5FindInv_search_coeffs {C C1 ε : ℝ} {m0 : Mem (wordWidth 96 n)}
    {prev : Fin L.count → Fin n → Set (Fin n)} {ord : Fin n ≃ Fin n} {t : ℕ} {p : Fin L.count}
    {g : Fin L.G} {row : Fin n → List (ℕ × ℕ)} {D bT kT : ℕ} {rows0 : List (List (ℕ × ℕ))}
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : Q5FindInv74 C C1 ε m0 ctx L prev ord t p g row D bT kT rows0 r m a)
    (h0 : Holds m 169 0) (point : UDG.Spec.Input n) :
    0 < r ∧ r ≤ 25 ∧
      m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 (25 - r) : ℤ) : ℝ)) ∧
      m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 (25 - r) : ℤ) : ℝ)) ∧
      (-2 ≤ offsetI74 (25 - r) ∧ offsetI74 (25 - r) ≤ 2) ∧
      (-2 ≤ offsetJ74 (25 - r) ∧ offsetJ74 (25 - r) ≤ 2) ∧
      ((offsetI74 (25 - r) : ℤ) : ℝ) ∈ leaves point ∧
      ((offsetJ74 (25 - r) : ℤ) : ℝ) ∈ leaves point := by
  obtain ⟨hr, -, ⟨-, pos, -, iC, jC, -⟩ | ⟨h1, -⟩⟩ := inv
  · obtain ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ := q5_active_bounds pos hr
    exact ⟨pos, hr, iC, jC, ⟨i1, i2⟩, ⟨j1, j2⟩, int_mem_leaves i1 (by omega),
      int_mem_leaves j1 (by omega)⟩
  · exfalso
    have fitW := segments_fit n
    have low := low_le_seg n
    unfold Holds at h0 h1
    rw [h0] at h1
    simp only [Option.some.injEq, Value.word.injEq] at h1
    exact ofNat_word_ne_zero (w := wordWidth 96 n) (a := 1) (by omega) (by omega)
      (h1.symm.trans (by simp))

end States

section Regression

variable {w : ℕ}

public theorem q5_completed_regression {A : Set ℝ} {r : ℕ} {m : Mem w} (fits : 256 < 2 ^ w)
    (rFits : r + 1 < 2 ^ w) (f169 : Holds m 169 1) (c170 : Holds m 170 (r + 1)) :
    MemSpec q5TypedFindBody74 m (fun k m' ↦ m' = cellUpdate m 170 (.word (BitVec.ofNat w r)) ∧
      m' (BitVec.ofNat w 161) = m (BitVec.ofNat w 161) ∧
      m' (BitVec.ofNat w 162) = m (BitVec.ofNat w 162)) ∧
    noNewS (subConstCell 170 170 1) = true ∧
    ∀ σ : Store w, σ.memory = m → GeneratesAt A q5TypedFindBody74 σ := by
  have nz : BitVec.ofNat w 1 ≠ 0 := ofNat_word_ne_zero (by omega) (by omega)
  refine ⟨?_, by rfl, fun σ hσ ↦ ?_⟩
  · unfold q5TypedFindBody74
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ 1) f169 nz ?_
    refine MemSpec.mono (subConstCell_spec (dst := 170) (a := r + 1) (k := 1) c170) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp, by cell_read, by cell_read⟩
  · unfold q5TypedFindBody74
    exact GeneratesAt.ite_cell (v := BitVec.ofNat w 1) (by omega) (by rw [hσ]; exact f169)
      (fun h ↦ absurd h nz) fun _ σ' _ ↦ GeneratesAt.of_noNew (by rfl) σ'

end Regression

section Off

variable {n : ℕ}

public structure Q5OffEntry (ctx : Section74Context n) (m : Mem (wordWidth 96 n))
    (L : StaticData74 n) (g g' : Fin L.G) (p : Fin L.count) (o : ℕ)
    (row : Fin n → List (ℕ × ℕ)) (D bS bT kT : ℕ) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (rows0 : List (List (ℕ × ℕ))) : Prop where
  st : Static74 m ctx L
  npos : 1 ≤ n
  hp : ∀ v, L.grpOf v = g → L.pieceOf v = p
  ho : o < 25
  h12 : o ≠ 12
  nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1
  Dpos : 0 < D
  Dle : D ≤ n
  rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D
  count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n
  stored : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v)
  big : ground.card ≤ D
  src : RowList74 m bS (L.pieceRows74 p row)
  srcLow : regionBase n .views ≤ bS
  srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT
  list : RowListBuild74 m bT kT rows0
  room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT
  roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
    (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query
  c150 : Holds m 150 ((g' : ℕ) + 1)
  c171 : Holds m 171 g
  c173 : Holds m 173 p
  c174 : Holds m 174 bS
  c175 : Holds m 175 D
  iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ))
  jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ))
  c163 : Holds m 163 bT
  c164 : Holds m 164 kT
  c165 : Holds m 165 rows0.length
  c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1))

public theorem Q5OffEntry.spec {C ε : ℝ} (rep : Q3ContractC C ε) {ctx : Section74Context n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {g g' : Fin L.G} {p : Fin L.count} {o : ℕ}
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (h : Q5OffEntry ctx m L g g' p o row D bS bT kT prev order ground rows0) :
    MemSpec q5OffCase m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D ∧
        CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      ∃ s0 : Fin n, L.grpOf s0 = g ∧
      (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + 117 * L.groupSize g' +
        (78 + 350 + 101) * (L.groupRecords74 g' row).length +
        229 * (2 * (L.groupRecords74 g' row).length + 3) * (3 * Nat.clog 2 (n + 2) + 1) +
        cacheBuild74Cost 300 (target74Start (L.groupRecords74 g' row) D)
          (target74Stop (L.groupRecords74 g' row) D)
          (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
          (target74Slab o (ctx.point s0)).1 (target74Slab o (ctx.point s0)).2
          (target74Len (L.groupRecords74 g' row) D)
          (List.finRange (L.groupRecords74 g' row).length) + 1095 :=
  q5OffCase_specC rep h.st h.npos h.hp h.ho h.h12 h.nbr h.Dpos h.Dle h.rowsOk h.count h.stored
    h.big h.src h.srcLow h.srcBelow h.list h.room h.roomQ h.c150 h.c171 h.c173 h.c174 h.c175
    h.iCell h.jCell h.c163 h.c164 h.c165 h.c168

@[expose] public def Q5OffGen (A : Set ℝ) (ctx : Section74Context n) (L : StaticData74 n) :
    Prop :=
  ∀ (σ : Store (wordWidth 96 n)) (g g' : Fin L.G) (p : Fin L.count) (o : ℕ)
    (row : Fin n → List (ℕ × ℕ)) (D bS bT kT : ℕ) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (rows0 : List (List (ℕ × ℕ))),
    Q5OffEntry ctx σ.memory L g g' p o row D bS bT kT prev order ground rows0 →
      GeneratesAt A q5OffCase σ

@[expose] public def HOff (point : UDG.Spec.Input n) : Prop :=
  ∀ L : StaticData74 n, Q5OffGen (Adm (leaves point) 19) (BeyondImp038Param.main38Ctx point L) L

public theorem q5OffCase_realFree_parts :
    noNewS (subConstCell 140 150 1) = true ∧ noNewS q5Gather = true ∧
      noNewS q5OffTail1 = true ∧ noNewS q5TargetInit = true ∧ noNewS q5Locate = true ∧
      noNewS (q5RecBaseProg 152 156) = true ∧ noNewS (copyWordCell 152 155) = true ∧
      noNewS q5OffTail2 = false ∧ noNewS (q5TargetLoop query74Target) = false :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

public theorem q5Typed_realFree_parts :
    noNewS q5TypedSetup74 = true ∧ noNewS q5PieceSetup = true ∧ noNewS q5HdrPass74 = true ∧
      noNewS q5DispatchPre = true ∧ noNewS q5Match74 = true ∧ noNewS q5EmptyCase = true ∧
      noNewS q5SameCase = true ∧ noNewS (subConstCell 170 170 1) = true ∧
      noNewS q5AdvanceIJ = false ∧ noNewS q5OffCase = false :=
  ⟨by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl, by rfl⟩

end Off

section Find

variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

theorem q5_beq12_false {o : ℕ} (ho : o < 25) (h12 : o ≠ 12) :
    (BitVec.ofNat (wordWidth 96 n) o == BitVec.ofNat (wordWidth 96 n) 12) = false := by
  have fitW := segments_fit n
  have low := low_le_seg n
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact h12 this

public theorem q5TypedFindBody74_gen (point : UDG.Spec.Input n)
    (hOff : Q5OffGen (Adm (leaves point) 19) ctx L) {C C1 ε : ℝ} {m0 : Mem (wordWidth 96 n)}
    (st0 : Static74 m0 ctx L) (npos : 1 ≤ n) {g : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {t : ℕ} (tFits : t < 2 ^ wordWidth 96 n)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : ∀ g' : Fin L.G, (∀ v, L.grpOf v = g' → L.pieceOf v = p) →
      2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns ord (pieceGround74 ctx L p) (prev p v) (row v))
    (big : (pieceGround74 ctx L p).card ≤ D)
    (src : RowList74 m0 bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m0 bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c171 : Holds m0 171 g) (c173 : Holds m0 173 p) (c174 : Holds m0 174 bS)
    (c175 : Holds m0 175 D) (c163 : Holds m0 163 bT) (c164 : Holds m0 164 kT)
    (c165 : Holds m0 165 rows0.length) (c168 : Holds m0 168 (Nat.clog 2 (6 * n ^ 2 + 1)))
    (c182 : Holds m0 182 t)
    {r : ℕ} {σ : Store (wordWidth 96 n)} {a : ℕ}
    (inv : Q5FindInv74 C C1 ε m0 ctx L prev ord t p g row D bT kT rows0 (r + 1) σ.memory a) :
    GeneratesAt (Adm (leaves point) 19) q5TypedFindBody74 σ := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have listEnd := list.2.1
  have srcEnd : bS + (L.pieceRows74 p row).length + 1 +
      3 * runsBefore (L.pieceRows74 p row) (L.pieceRows74 p row).length ≤ bT := by
    have := srcBelow; unfold rowListCells at this; omega
  have w2 : 256 < 2 ^ wordWidth 96 n := by omega
  have bTlow : 171 ≤ bT := by omega
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at inv
  have inv' := inv
  unfold q5TypedFindBody74
  obtain ⟨hr, c170, ⟨f169, -, hno, iC, jC, sLo, sMid, sHi, clk⟩ | ⟨f169, dn⟩⟩ := inv
  swap
  ·
    exact GeneratesAt.ite_cell (v := BitVec.ofNat _ 1) (by omega) (by rw [hmem]; exact f169)
      (fun h ↦ absurd h (ofNat_word_ne_zero (by omega) (by omega)))
      fun _ σ' _ ↦ GeneratesAt.of_noNew (by rfl) σ'

  obtain ⟨-, -, -, -, -, -, iL, jL⟩ := q5FindInv_search_coeffs inv' f169 point
  obtain ⟨o, ho⟩ : ∃ o, o = 24 - r := ⟨_, rfl⟩
  have hro : 25 - (r + 1) = o := by omega
  rw [hro] at hno iC jC clk iL jL
  have oLt : o < 25 := by omega
  refine GeneratesAt.ite_cell (v := BitVec.ofNat _ 0) (by omega) (by rw [hmem]; exact f169)
    (fun _ σ' hσ' ↦ ?_) fun h ↦ (h (by simp)).elim
  rw [hmem] at hσ'
  have base0 : ∀ i, i < 2 ^ wordWidth 96 n → ((163 ≤ i ∧ i < 169) ∨ 171 ≤ i) →
      m (BitVec.ofNat _ i) = m0 (BitVec.ofNat _ i) := by
    intro i fi hi
    rcases hi with hi | hi
    · exact sMid.read fi hi.1 hi.2
    · exact sHi.read fi hi fi
  have rd : ∀ c v, Holds m0 c v → ((163 ≤ c ∧ c < 169) ∨ 171 ≤ c) →
      c < 2 ^ wordWidth 96 n → Holds m c v := by
    intro c v hc hcr fc
    rw [Holds, base0 c fc hcr]; exact hc
  have st : Static74 m ctx L := st0.of_same (by omega)
    (sHi.mono (by unfold low74Dir; omega) (by unfold cstackBase; omega))
    (sHi.mono (by omega) (by omega)) (sHi.mono (by omega) (by omega))
  unfold q5TypedSearch74
  refine gseq hσ' (by rfl) (q5DispatchPre_spec st fitW oLt
    (by rw [show 25 - o = r + 1 by omega]; exact c170) (rd _ _ c171 (by omega) (by omega))) ?_
  rintro m₁ k₁ ⟨c154, c150, keep₁, low₁, rfl⟩ σ₁ hm₁
  have tr₁ (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := keep₁.read fi li (Or.inr (Nat.zero_le _))
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega)
    (fun i fi li ui ↦ tr₁ i fi (by unfold low74Dir at li; omega))
    (fun i fi li ui ↦ tr₁ i fi (by omega)) (fun i fi li ui ↦ tr₁ i fi (by omega))
  have h1 (c v : ℕ) (h : Holds m c v) (lc : 160 ≤ c) (fc : c < 2 ^ wordWidth 96 n) :
      Holds m₁ c v := by
    rw [Holds, tr₁ c fc lc]; exact h
  refine gseq hm₁ (by rfl) (q5Match74_spec st₁ fitW (g := g) oLt tFits c154 c150
    (h1 _ _ (rd _ _ c171 (by omega) (by omega)) (by omega) (by omega))
    (h1 _ _ (rd _ _ c182 (by omega) (by omega)) (by omega) (by omega))) ?_
  rintro m₂ k₂ ⟨b, c151, hb, fr₂, cost₂⟩ σ₂ hm₂
  have tr₂ (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) :
      m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (fr₂ i fi (by omega) (by omega) (by omega) (by omega) (by omega)).trans (tr₁ i fi li)
  have base₂ : ∀ i, i < 2 ^ wordWidth 96 n → ((163 ≤ i ∧ i < 169) ∨ 171 ≤ i) →
      m₂ (BitVec.ofNat _ i) = m0 (BitVec.ofNat _ i) := fun i fi hi ↦ by
    rw [tr₂ i fi (by omega), base0 i fi hi]
  have st₂ : Static74 m₂ ctx L := st0.of_same (by omega)
    (fun i fi li ui ↦ base₂ i fi (Or.inr (by unfold low74Dir at li; omega)))
    (fun i fi li ui ↦ base₂ i fi (Or.inr (by omega)))
    (fun i fi li ui ↦ base₂ i fi (Or.inr (by omega)))
  have rd₂ : ∀ c v, Holds m0 c v → ((163 ≤ c ∧ c < 169) ∨ 171 ≤ c) →
      c < 2 ^ wordWidth 96 n → Holds m₂ c v := by
    intro c v hc hcr fc
    rw [Holds, base₂ c fc hcr]; exact hc
  have hiM : ∀ lo, 171 ≤ lo → Same lo (2 ^ wordWidth 96 n) m0 m₂ :=
    fun lo hlo i fi li ui ↦ base₂ i fi (Or.inr (by omega))
  have list₂ : RowListBuild74 m₂ bT kT rows0 :=
    list.of_same ((hiM bT bTlow).mono le_rfl (by omega))
  have src₂ : RowList74 m₂ bS (L.pieceRows74 p row) :=
    src.of_same ((hiM bS (by omega)).mono le_rfl (by omega))
  have c170₂ : Holds m₂ 170 (r + 1) := by
    rw [Holds, tr₂ 170 (by omega) (by omega)]; exact c170
  have i₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)) := by
    rw [tr₂ 161 (by omega) (by omega)]; exact iC
  have j₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)) := by
    rw [tr₂ 162 (by omega) (by omega)]; exact jC
  have c154₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 154) = some (comparisonWord (wordWidth 96 n)
      (BitVec.ofNat (wordWidth 96 n) o == BitVec.ofNat (wordWidth 96 n) 12)) := by
    rw [fr₂ 154 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c154
  have c150₂ : Holds m₂ 150 (L.groupNeighbour ctx.point g o) := by
    rw [Holds, fr₂ 150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact c150
  cases b with
  | false =>

    refine GeneratesAt.ite_cell (v := 0) (by omega)
      (by rw [hm₂]; simpa [comparisonWord] using c151) (fun _ σ₃ hσ₃ ↦ ?_)
      fun h ↦ (h rfl).elim
    rw [hm₂] at hσ₃
    unfold q5TypedMiss74
    refine gseq hσ₃ (by rfl) (subConstCell_spec (dst := 155) (a := r + 1) (k := 1) c170₂) ?_
    rintro m₃ k₃ ⟨-, rfl⟩ σ₄ hm₄

    refine iteCell_gen hm₄ (fun σ₅ _ ↦ GeneratesAt.of_noNew (by rfl) σ₅) fun σ₅ v hm₅ _ _ ↦ ?_
    have one : ((1 : ℚ) : ℝ) ∈ leaves point := rat_mem_leaves (by unfold constants15_8; norm_num)
    have three : ((3 : ℚ) : ℝ) ∈ leaves point :=
      rat_mem_leaves (by unfold constants15_8; norm_num)
    have mtwo : ((-2 : ℚ) : ℝ) ∈ leaves point :=
      rat_mem_leaves (by unfold constants15_8; norm_num)
    exact GeneratesAt.seq (GeneratesAt.mono (Adm.mono _ (show 0 + 1 ≤ 19 by norm_num))
      (q5AdvanceIJ_gen (d := 0) w2 (by rw [hm₅]; cell_read) (by rw [hm₅]; cell_read) iL jL one
        three mtwo)) fun _ _ _ σ₆ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₆
  | true =>

    refine GeneratesAt.ite_cell (v := 1) (by omega)
      (by rw [hm₂]; simpa [comparisonWord] using c151)
      (fun h ↦ absurd h (one_ne_zero_word (by omega))) fun _ σ₃ hσ₃ ↦ ?_
    rw [hm₂] at hσ₃
    unfold q5TypedHit74
    refine GeneratesAt.seq ?_ fun _ _ _ σ₄ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₄
    by_cases h12 : o = 12
    ·
      subst h12
      refine GeneratesAt.ite_cell (v := 1) (by omega)
        (by rw [hσ₃]; simpa [comparisonWord] using c154₂)
        (fun h ↦ absurd h (one_ne_zero_word (by omega)))
        fun _ σ₄ _ ↦ GeneratesAt.of_noNew (by rfl) σ₄
    rw [q5_beq12_false oLt h12] at c154₂
    refine GeneratesAt.ite_cell (v := 0) (by omega)
      (by rw [hσ₃]; simpa [comparisonWord] using c154₂) (fun _ σ₄ hσ₄ ↦ ?_)
      fun h ↦ (h rfl).elim
    rw [hσ₃] at hσ₄
    refine GeneratesAt.ite_cell (v := BitVec.ofNat _ (L.groupNeighbour ctx.point g o)) (by omega)
      (by rw [hσ₄]; exact c150₂) (fun _ σ₅ _ ↦ GeneratesAt.of_noNew (by rfl) σ₅)
      fun hv σ₅ hσ₅ ↦ ?_

    rw [hσ₄] at hσ₅
    have h0 : L.groupNeighbour ctx.point g o ≠ 0 := fun h ↦ hv (by rw [h]; simp)
    have hle := StaticData74.groupNeighbour_le (L := L) ctx.point g o
    obtain ⟨-, -, gN⟩ := st.sizes
    set g' : Fin L.G := ⟨L.groupNeighbour ctx.point g o - 1, by omega⟩ with hg'
    have nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1 := by simp [hg']; omega
    obtain ⟨u, hu⟩ := st0.valid.grp_surj g
    have hp' : ∀ v, L.grpOf v = g' → L.pieceOf v = p := fun v hv ↦ by
      have nbr' : L.groupNeighbour ctx.point (L.grpOf u) o = (g' : ℕ) + 1 := by
        rw [hu]; exact nbr
      rw [((st0.valid.mem_groupNeighbour_iff nbr' v).mp hv).1]
      exact hp u hu
    refine hOff σ₅ g g' p o row D bS bT kT (prev p) ord (pieceGround74 ctx L p) rows0 ?_
    rw [hσ₅]
    exact
      { st := st₂, npos := npos, hp := hp, ho := oLt, h12 := h12, nbr := nbr, Dpos := Dpos,
        Dle := Dle, rowsOk := rowsOk, count := count g' hp',
        stored := fun v hv ↦ stored v (hp' v hv), big := big, src := src₂, srcLow := srcLow,
        srcBelow := srcBelow, list := list₂, room := room, roomQ := roomQ,
        c150 := by rw [← nbr]; exact c150₂,
        c171 := rd₂ _ _ c171 (by omega) (by omega), c173 := rd₂ _ _ c173 (by omega) (by omega),
        c174 := rd₂ _ _ c174 (by omega) (by omega), c175 := rd₂ _ _ c175 (by omega) (by omega),
        iCell := i₂, jCell := j₂, c163 := rd₂ _ _ c163 (by omega) (by omega),
        c164 := rd₂ _ _ c164 (by omega) (by omega), c165 := rd₂ _ _ c165 (by omega) (by omega),
        c168 := rd₂ _ _ c168 (by omega) (by omega) }

end Find

section Group

variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5TypedGroup74_gen (point : UDG.Spec.Input n)
    (hOff : Q5OffGen (Adm (leaves point) 19) ctx L) {C C1 ε : ℝ} (rep : Q3ContractC C ε)
    (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {g : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {t : ℕ} (tFits : t < 2 ^ wordWidth 96 n)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : ∀ g' : Fin L.G, (∀ v, L.grpOf v = g' → L.pieceOf v = p) →
      2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns ord (pieceGround74 ctx L p) (prev p v) (row v))
    (big : (pieceGround74 ctx L p).card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c171 : Holds m 171 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS)
    (c175 : Holds m 175 D) (c163 : Holds m 163 bT) (c164 : Holds m 164 kT)
    (c165 : Holds m 165 rows0.length) (c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1)))
    (c182 : Holds m 182 t) {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m) :
    GeneratesAt (Adm (leaves point) 19) q5TypedGroup74 σ := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have listEnd := list.2.1
  have srcEnd : bS + (L.pieceRows74 p row).length + 1 +
      3 * runsBefore (L.pieceRows74 p row) (L.pieceRows74 p row).length ≤ bT := by
    have := srcBelow; unfold rowListCells at this; omega
  have mtwo : ((-2 : ℚ) : ℝ) ∈ Adm (leaves point) 19 :=
    Adm.mono _ (Nat.zero_le 19) (rat_mem_leaves (by unfold constants15_8; norm_num))
  unfold q5TypedGroup74
  gstep storeConstCell_spec (k := 25) (dst := 170)
  gstep storeConstCell_spec (k := 0) (dst := 169)
  gstepG (proj74RealConst_gen mtwo) ; (proj74RealConst_spec (dst := 161) (q := -2))
  gstepG (proj74RealConst_gen mtwo) ; (proj74RealConst_spec (dst := 162) (q := -2))
  set m₁ := cellUpdate (cellUpdate (cellUpdate (cellUpdate m 170 (.word (BitVec.ofNat _ 25))) 169
    (.word (BitVec.ofNat _ 0))) 161 (.real (((-2 : ℚ)) : ℝ))) 162 (.real (((-2 : ℚ)) : ℝ))
    with hm₁
  have t1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h1 : i ≠ 161) (h2 : i ≠ 162) (h3 : i ≠ 170)
      (h4 : i ≠ 169) : m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [hm₁, cellUpdate_other _ _ fi (by omega) h2, cellUpdate_other _ _ fi (by omega) h1,
      cellUpdate_other _ _ fi (by omega) h4, cellUpdate_other _ _ fi (by omega) h3]
  have s1 : ∀ lo hi, (170 < lo ∨ hi ≤ 161 ∨ (162 < lo ∧ hi ≤ 169)) → Same lo hi m m₁ :=
    fun lo hi h i fi li ui ↦ t1 i fi (by omega) (by omega) (by omega) (by omega)
  have I0 : ((offsetI74 0 : ℤ) : ℝ) = (((-2 : ℚ)) : ℝ) := by norm_num [offsetI74]
  have J0 : ((offsetJ74 0 : ℤ) : ℝ) = (((-2 : ℚ)) : ℝ) := by norm_num [offsetJ74]
  have r1 (c v : ℕ) (h : Holds m c v) (hc : 170 < c ∨ (162 < c ∧ c < 169))
      (fc : c < 2 ^ wordWidth 96 n) : Holds m₁ c v := by
    rw [Holds, t1 c fc (by omega) (by omega) (by omega) (by omega)]; exact h
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega)
    (s1 _ _ (Or.inl (by unfold low74Dir; omega))) (s1 _ _ (Or.inl (by omega)))
    (s1 _ _ (Or.inl (by omega)))
  have src₁ := src.of_same (s1 _ _ (Or.inl (by omega)))
  have list₁ := list.of_same (s1 _ _ (Or.inl (by omega)))
  have d171 := r1 _ _ c171 (by omega) (by omega)
  have d173 := r1 _ _ c173 (by omega) (by omega)
  have d174 := r1 _ _ c174 (by omega) (by omega)
  have d175 := r1 _ _ c175 (by omega) (by omega)
  have d163 := r1 _ _ c163 (by omega) (by omega)
  have d164 := r1 _ _ c164 (by omega) (by omega)
  have d165 := r1 _ _ c165 (by omega) (by omega)
  have d168 := r1 _ _ c168 (by omega) (by omega)
  have d182 := r1 _ _ c182 (by omega) (by omega)
  refine whileCell_gen
    (Inv := fun r m' ↦ ∃ a, Q5FindInv74 C C1 ε m₁ ctx L prev ord t p g row D bT kT rows0 r m' a)
    ?_ ?_ ?_ (N := 25) ?_
  · rintro r m' ⟨a, hr, c170, -⟩
    exact ⟨c170, by omega⟩
  · rintro r m' ⟨a, hI⟩
    exact MemSpec.mono (q5TypedFind74_step rep Cpos C1pos lin st₁ npos hp tFits Dpos Dle rowsOk
      count stored big src₁ srcLow srcBelow list₁ room roomQ d171 d173 d174 d175 d163 d164 d165
      d168 d182 hI) fun _ _ h ↦ ⟨_, h⟩
  · rintro r τ ⟨a, hI⟩
    exact q5TypedFindBody74_gen point hOff st₁ npos hp tFits Dpos Dle rowsOk count stored big src₁
      srcLow srcBelow list₁ room roomQ d171 d173 d174 d175 d163 d164 d165 d168 d182 hI
  · rw [hmem]
    refine ⟨0, le_rfl, by q5_read [hm₁], Or.inl ⟨by q5_read [hm₁], by norm_num,
      fun o h ↦ absurd h (by omega), ?_, ?_, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      by norm_num⟩⟩
    · rw [show 25 - 25 = 0 by rfl, I0]; cell_read [hm₁]
    · rw [show 25 - 25 = 0 by rfl, J0]; cell_read [hm₁]

end Group

section PieceLoop

variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

theorem q5TypedPieceGroup_gen (point : UDG.Spec.Input n)
    (hOff : Q5OffGen (Adm (leaves point) 19) ctx L) {C C1 ε : ℝ} (rep : Q3ContractC C ε)
    (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m1 : Mem (wordWidth 96 n)}
    (st1 : Static74 m1 ctx L) (npos : 1 ≤ n) {p : Fin L.count} {t : ℕ}
    (tFits : t < 2 ^ wordWidth 96 n)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (canon : ∀ v, L.pieceOf v = p → CanonicalRuns (row v) ∧ ∀ r ∈ row v, r.2 ≤ D)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns ord (pieceGround74 ctx L p) (prev p v) (row v))
    (big : (pieceGround74 ctx L p).card ≤ D)
    (src : RowList74 m1 bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (room : rows0.length + (L.piece p).card ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (L.piece p).card * D) ≤
      regionBase n .query)
    (c173 : Holds m1 173 p) (c174 : Holds m1 174 bS) (c175 : Holds m1 175 D)
    (c163 : Holds m1 163 bT) (c164 : Holds m1 164 kT)
    (c168 : Holds m1 168 (Nat.clog 2 (6 * n ^ 2 + 1))) (c182 : Holds m1 182 t)
    {i : ℕ} {σ : Store (wordWidth 96 n)} {a : ℕ}
    (inv : Q5TypedPieceInv74 C C1 ε m1 ctx L prev ord t p row D bT kT rows0 (i + 1) σ.memory a) :
    GeneratesAt (Adm (leaves point) 19) q5TypedGroup74 σ := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hv := st1.valid
  obtain ⟨m, hmem⟩ : ∃ m, σ.memory = m := ⟨_, rfl⟩
  rw [hmem] at inv
  obtain ⟨hi, c172, c171, gb, gl, gtyp, lst, c165, flen, fsum, s1, s2, s3, sIn, sV, sQ, sB,
    clk⟩ := inv
  have gLe := hv.pieceGrp_le p
  obtain ⟨j, hj⟩ : ∃ j, j = L.pieceGrpCount p - (i + 1) := ⟨_, rfl⟩
  rw [← hj] at gl flen fsum clk c171
  have gLt : L.pieceGrpStart p + j < L.G := by omega
  obtain ⟨g, hgv⟩ : ∃ g : Fin L.G, (g : ℕ) = L.pieceGrpStart p + j := ⟨⟨_, gLt⟩, rfl⟩
  have gEq : g = ⟨_, gLt⟩ := Fin.ext hgv
  have hp : ∀ v, L.grpOf v = g → L.pieceOf v = p :=
    (hv.group_piece_forall_iff p g).mpr ⟨by omega, by omega⟩
  have st : Static74 m ctx L := st1.of_same (by omega)
    (s3.mono (by unfold low74Dir; omega) le_rfl) (sIn.mono le_rfl (by omega))
    (sIn.mono (by omega) (by omega))
  have rd : ∀ c v, Holds m1 c v → ((163 ≤ c ∧ c < 165) ∨ c = 168 ∨ (173 ≤ c ∧ c < 256)) →
      Holds m c v := by
    intro c v hc hr
    rcases hr with hr | hr | hr
    · exact hc.of_same s1 (by omega) hr.1 hr.2
    · subst hr; exact hc.of_same s2 (by omega) le_rfl (by omega)
    · exact hc.of_same s3 (by omega) hr.1 (by unfold cstackBase; omega)
  have sizeAt : q5SizeAt L (L.pieceGrpStart p + j) = L.groupSize g := by
    unfold q5SizeAt; rw [dite_eq_left gLt, gEq]
  have sumSucc : q5SizeSum L p (j + 1) = q5SizeSum L p j + L.groupSize g := by
    unfold q5SizeSum; rw [Finset.sum_range_succ, sizeAt]
  have sumLe : q5SizeSum L p (j + 1) ≤ (L.piece p).card := by
    rw [← q5SizeSum_total hv p]
    unfold q5SizeSum
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have intLe : (q5Interior L g (L.groupSize g)).length ≤ L.groupSize g := by
    unfold q5Interior
    exact (List.length_filterMap_le _ _).trans (by simp)
  have rbEq := runsBefore_append_full rows0 gb.flatten
  have a1 := Nat.mul_le_mul_right D intLe
  have a2 := Nat.mul_le_mul_right D sumLe
  have a3 : q5SizeSum L p (j + 1) * D = q5SizeSum L p j * D + L.groupSize g * D := by
    rw [sumSucc, Nat.add_mul]
  have roomG : (rows0 ++ gb.flatten).length + (q5Interior L g (L.groupSize g)).length ≤ kT := by
    rw [List.length_append]; omega
  have roomQG : bT + kT + 1 + 3 * (runsBefore (rows0 ++ gb.flatten) (rows0 ++ gb.flatten).length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query := by
    rw [rbEq]; omega
  have rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D :=
    fun v hv' r hr ↦ ⟨(canon v hv').1.1 r hr, (canon v hv').2 r hr⟩
  exact q5TypedGroup74_gen point hOff rep Cpos C1pos lin st npos hp tFits
    (rows0 := rows0 ++ gb.flatten) Dpos Dle rowsOk (q5_count_of_canon hv Dle canon) stored big
    (src.of_same (sV.mono srcLow (by omega))) srcLow srcBelow lst roomG roomQG
    (by rw [hgv]; exact c171) (rd _ _ c173 (by omega)) (rd _ _ c174 (by omega))
    (rd _ _ c175 (by omega)) (rd _ _ c163 (by omega)) (rd _ _ c164 (by omega))
    (by rw [List.length_append]; exact c165) (rd _ _ c168 (by omega))
    (rd _ _ c182 (by omega)) hmem

public theorem q5TypedLoop74_gen (point : UDG.Spec.Input n)
    (hOff : Q5OffGen (Adm (leaves point) 19) ctx L) {C C1 ε : ℝ} (rep : Q3ContractC C ε)
    (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {p : Fin L.count} {t : ℕ}
    (tFits : t < 2 ^ wordWidth 96 n)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (canon : ∀ v, L.pieceOf v = p → CanonicalRuns (row v) ∧ ∀ r ∈ row v, r.2 ≤ D)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns ord (pieceGround74 ctx L p) (prev p v) (row v))
    (big : (pieceGround74 ctx L p).card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (L.piece p).card ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (L.piece p).card * D) ≤
      regionBase n .query)
    (c173 : Holds m 173 p) (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length)
    (c182 : Holds m 182 t) {σ : Store (wordWidth 96 n)} (hmem : σ.memory = m) :
    GeneratesAt (Adm (leaves point) 19) q5TypedLoop74 σ := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hv := st.valid
  have gLe := hv.pieceGrp_le p
  obtain ⟨-, -, gN⟩ := st.sizes
  have bTlow : 172 < bT := by omega
  unfold q5TypedLoop74
  refine gseq hmem (by rfl) (q5PieceSetup_spec st fitW c173) ?_
  rintro m₁ k₁ ⟨c168, c171, c172, fr, rfl⟩ σ₁ hm₁
  have sm : ∀ lo hi, (172 < lo ∨ (hi ≤ 168 ∧ 159 ≤ lo)) → Same lo hi m m₁ :=
    fun lo hi h c fc lc uc ↦ fr c fc (by omega) (by omega) (by omega) (by omega) (by omega)
  have st1 : Static74 m₁ ctx L := st.of_same (by omega)
    (sm _ _ (Or.inl (by unfold low74Dir; omega))) (sm _ _ (Or.inl (by omega)))
    (sm _ _ (Or.inl (by omega)))
  have rd : ∀ c v, Holds m c v → (172 < c ∨ (159 ≤ c ∧ c < 168)) → c < 2 ^ wordWidth 96 n →
      Holds m₁ c v := fun c v hc hr fc ↦ by
    rw [Holds, fr c fc (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc
  have src1 := src.of_same (sm _ _ (Or.inl (by omega)))
  have d173 := rd _ _ c173 (by omega) (by omega)
  have d174 := rd _ _ c174 (by omega) (by omega)
  have d175 := rd _ _ c175 (by omega) (by omega)
  have d163 := rd _ _ c163 (by omega) (by omega)
  have d164 := rd _ _ c164 (by omega) (by omega)
  have d182 := rd _ _ c182 (by omega) (by omega)
  refine whileCell_gen
    (Inv := fun i m' ↦ ∃ a, Q5TypedPieceInv74 C C1 ε m₁ ctx L prev ord t p row D bT kT rows0 i m' a)
    ?_ ?_ ?_ (N := L.pieceGrpCount p) ?_
  · rintro i m' ⟨a, hi, c172', -⟩
    exact ⟨c172', by omega⟩
  · rintro i m' ⟨a, hI⟩
    exact MemSpec.mono (q5TypedPieceStep74_spec rep Cpos C1pos lin st1 npos tFits Dpos Dle canon
      stored big src1 srcLow srcBelow room roomQ d173 d174 d175 d163 d164 c168 d182 hI)
      fun _ _ h ↦ ⟨_, h⟩
  · rintro i τ ⟨a, hI⟩
    unfold q5TypedPieceBody74
    exact GeneratesAt.seq (q5TypedPieceGroup_gen point hOff rep Cpos C1pos lin st1 npos tFits Dpos
      Dle canon stored big src1 srcLow srcBelow room roomQ d173 d174 d175 d163 d164 c168 d182 hI)
      fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂
  · rw [hm₁]
    refine ⟨0, le_rfl, c172, by simpa using c171, [], by simp, fun x h ↦ absurd h (by simp), ?_, ?_,
      by simp, by simp, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, by simp [q5RunCost_nil]⟩
    · simpa using list.of_same (sm _ _ (Or.inl (by omega)))
    · simpa using rd _ _ c165 (by omega) (by omega)

end PieceLoop

section Piece

variable {n : ℕ}

public theorem q5EntryAtC_gen (point : UDG.Spec.Input n) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    {ctx : Section74Context n} {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {i : ℕ}
    {p : Fin L.count} {ord : Fin n ≃ Fin n} {prev : Fin L.count → Fin n → Set (Fin n)}
    {rowS : Fin n → List (ℕ × ℕ)} (hOff : Q5OffGen (Adm (leaves point) 19) ctx L)
    (h : Q5EntryAtC ctx m L i p ord prev rowS) {σ : Store (wordWidth 96 n)}
    (hmem : σ.memory = m) :
    GeneratesAt (Adm (leaves point) 19) q5TypedPiece74 σ := by
  have npos := h.npos
  have hi := h.hi
  have st := h.st
  have src := h.src
  have canon := h.canon
  have stored := h.stored
  obtain ⟨bI, bTb, bS, bB, bQ, -, -⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have nsq : 3 * (n * n) + 8 * n + 64 ≤ seg n := by nlinarith
  have hs1 : slotBase74 n 1 = 14 * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have hs2 : slotBase74 n 2 = 15 * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hv := st.valid
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have Dn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have Dpos := q5_ground_pos ctx L p npos
  have sig := st.sigma_eq
  have tFits : i + 1 < 2 ^ wordWidth 96 n := by omega
  have PD : (L.piece p).card * (pieceGround74 ctx L p).card ≤ n * n := Nat.mul_le_mul Pn Dn
  have c178' : Holds m 178 p := h.c178
  have c182' : Holds m 182 (i + 1) := h.c182
  have c175' : Holds m 175 (pieceGround74 ctx L p).card := h.c175
  have srcCells : rowListCells (L.pieceRows74 p rowS) ≤ seg n := by
    have h := rowListCells_le_slot (n := n) (rows := L.pieceRows74 p rowS)
      (by rw [StaticData74.pieceRows74_length]; exact Pn) fun r hr ↦ by
        rcases q5_pieceRows_mem hv hr with rfl | ⟨v, hvp, rfl⟩
        · exact ⟨by simp [CanonicalRuns], by simp⟩
        · obtain ⟨c1, c2⟩ := canon v ((L.mem_piece).mpr hvp)
          exact ⟨c1, fun x hx ↦ (c2 x hx).trans Dn⟩
    nlinarith
  unfold q5TypedPiece74
  refine gseq hmem (by rfl) (q5TypedSetup74_spec st c178') ?_
  rintro m₁ k₁ ⟨d173, d174, d163, d164, d165, dhd, keep₁, rfl⟩ σ₁ hm₁
  have fr₁ : FrameOn (q5W74 n) m m₁ := fun x fx nx ↦
    keep₁ x fx (by unfold q5W74 at nx; omega) (by unfold q5W74 at nx; omega)
  have st₁ := q5W74_static st fr₁
  have rd₁ : ∀ c v, Holds m c v → 174 < c → c < 256 → Holds m₁ c v := fun c v h l u ↦ by
    rw [Holds, keep₁ c (by omega) (by omega) (by omega)]; exact h
  have src₁ : RowList74 m₁ (slotBase74 n 1) (L.pieceRows74 p rowS) :=
    src.of_same (fr₁.same fun x l u h ↦ by unfold q5W74 at h; omega)
  have list₁ : RowListBuild74 m₁ (slotBase74 n 2) (L.piece p).card [] := by
    refine ⟨by simp, by simp [runsBefore]; omega, fun j hj ↦ ?_, fun j hj ↦ absurd hj (by simp)⟩
    have : j = 0 := by simpa using hj
    subst this
    simpa [runsBefore] using dhd
  have canon' : ∀ v, L.pieceOf v = p →
      CanonicalRuns (rowS v) ∧ ∀ r ∈ rowS v, r.2 ≤ (pieceGround74 ctx L p).card :=
    fun v h ↦ canon v ((L.mem_piece).mpr h)
  have stored' : ∀ v, L.pieceOf v = p →
      LocalRuns ord (pieceGround74 ctx L p) (prev p v) (rowS v) :=
    fun v h ↦ stored v ((L.mem_piece).mpr h)
  exact GeneratesAt.seq (q5TypedLoop74_gen point hOff rep Cpos C1pos lin st₁ (by omega) tFits
    (rows0 := []) (prev := prev) (ord := ord) Dpos Dn canon' stored' le_rfl src₁ (by omega)
    (by omega) list₁ (by simp) (by simp [runsBefore]; omega) d173 d174
    (rd₁ _ _ c175' (by omega) (by omega)) d163 d164 d165 (rd₁ _ _ c182' (by omega) (by omega))
    hm₁) fun _ _ _ σ₂ _ _ ↦ GeneratesAt.of_noNew (by rfl) σ₂

end Piece

section Catalogue

variable {n : ℕ}

public theorem q5TypedPiece74_generatesAt_of {point : UDG.Spec.Input n} (hOff : HOff point)
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry38 point q5TypedPiece74 σ) :
    GeneratesAt (Adm (realLeaves C₀ (wordWidth 96 n) point) 19) q5TypedPiece74 σ := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC 1 one_pos
  obtain ⟨L, i, p, ord, prev, rowS, e⟩ := h.q5_inv
  exact q5EntryAtC_gen point rep Cpos.le C1pos lin (hOff L) e rfl

end Catalogue

end UDG.Ram.BaseNPQ5Typed

section Audit
open UDG.Ram.BaseNPQ5Typed
#print axioms proj74RealConst_gen
#print axioms proj74RealAdd_gen
#print axioms q5AdvanceIJ_gen
#print axioms q5FindInv_search_coeffs
#print axioms q5_completed_regression
#print axioms Q5OffEntry.spec
#print axioms q5OffCase_realFree_parts
#print axioms q5Typed_realFree_parts
#print axioms q5_beq12_false
#print axioms q5TypedFindBody74_gen
#print axioms q5TypedGroup74_gen
#print axioms q5TypedPieceGroup_gen
#print axioms q5TypedLoop74_gen
#print axioms q5EntryAtC_gen
#print axioms q5TypedPiece74_generatesAt_of
end Audit
