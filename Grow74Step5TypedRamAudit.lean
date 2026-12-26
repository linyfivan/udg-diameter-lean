module

public import Grow74Step5TypedAudit
public import Query74CanonExportAudit

namespace BaselineAudit
open UDG.Ram

section facts
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5_forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, (∀ a ∈ l1, ∀ b, R a b → S a b) →
      List.Forall₂ R l1 l2 → List.Forall₂ S l1 l2
  | [], [], _, .nil => .nil
  | a :: as, b :: bs, h, .cons hab rest =>
    .cons (h a (by simp) b hab) (q5_forall₂_imp_mem (fun x hx y hxy ↦ h x (by simp [hx]) y hxy) rest)

public theorem q5SrcCost_of_src {C1 ε : ℝ} {point : Fin n → ℝ × ℝ} (row : Fin n → List (ℕ × ℕ))
    {g g' : Fin L.G} {o : ℕ} (h : q5Src L point g o = some g') :
    q5SrcCost C1 ε L point row g o =
      q5RecTerm C1 ε n (L.groupRecords74 g' row).length (L.groupSize g') := by
  unfold q5Src at h
  unfold q5SrcCost
  by_cases h12 : o = 12
  · rw [if_pos h12] at h ⊢
    cases Option.some.inj h
    rfl
  · rw [if_neg h12] at h ⊢
    by_cases h0 : L.groupNeighbour point g o = 0
    · rw [dif_pos h0] at h
      exact absurd h (by simp)
    · rw [dif_neg h0] at h ⊢
      cases Option.some.inj h
      rfl

@[expose] public noncomputable def q5TypedCost74 (C1 ε : ℝ) (ctx : Section74Context n)
    (L : StaticData74 n) (row : Fin n → List (ℕ × ℕ)) (t : ℕ) (g : Fin L.G) : ℝ :=
  (q5TypedSrc74 ctx L t g).elim 56 fun g' ↦
    q5RecTerm C1 ε n (L.groupRecords74 g' row).length (L.groupSize g')

@[expose] public def Q5TypedRowOk74 (ctx : Section74Context n) (L : StaticData74 n)
    (prev : Fin L.count → Fin n → Set (Fin n)) (ord : Fin n ≃ Fin n) (t : ℕ) (p : Fin L.count)
    (D : ℕ) (s : Fin n) (r : List (ℕ × ℕ)) : Prop :=
  LocalRuns ord (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev t p s) r ∧ r.length ≤ D ∧
    CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D

public theorem q5Typed_sum_le {prev : Fin L.count → Fin n → Set (Fin n)} {ord : Fin n ≃ Fin n}
    {t : ℕ} {p : Fin L.count} {D : ℕ} {ss : List (Fin n)} {blk : List (List (ℕ × ℕ))}
    (h : List.Forall₂ (Q5TypedRowOk74 ctx L prev ord t p D) ss blk) :
    (blk.map List.length).sum ≤ blk.length * D :=
  q5_forall₂_sum_le (P := fun _ _ ↦ True) (h.imp fun _ _ hr ↦ ⟨trivial, hr.2.1⟩)

end facts

section nil
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5NilCase74_spec {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {g : Fin L.G} {bT kT : ℕ} {rows0 : List (List (ℕ × ℕ))}
    (list : RowListBuild74 m bT kT rows0) (listLow : regionBase n .views ≤ bT)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query)
    (c171 : Holds m 171 g) (c163 : Holds m 163 bT) (c164 : Holds m 164 kT)
    (c165 : Holds m 165 rows0.length) :
    MemSpec q5EmptyCase m fun k m' ↦
      RowListBuild74 m' bT kT
        (rows0 ++ List.replicate (q5Interior L g (L.groupSize g)).length []) ∧
      Holds m' 165 (rows0.length + (q5Interior L g (L.groupSize g)).length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * runsBefore rows0 rows0.length) (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ 131 * (q5Interior L g (L.groupSize g)).length + 163 * L.groupSize g + 56 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have listEnd := list.2.1
  obtain ⟨-, -, -, -, db⟩ := st.dirs.dir
  have d231 : Holds m 231 (regionBase n .sort) := db .sort
  unfold q5EmptyCase
  mstep storeConstCell_spec (k := 0) (dst := 149)
  mstep copyWordCell_spec (v := BitVec.ofNat _ (regionBase n .sort)) (by cell_read)
  have t0 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h1 : i ≠ 149) (h2 : i ≠ 150) :
      cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
        (.word (BitVec.ofNat _ (regionBase n .sort))) (BitVec.ofNat _ i) =
        m (BitVec.ofNat _ i) := by
    rw [cellUpdate_other _ _ fi (by omega) h2, cellUpdate_other _ _ fi (by omega) h1]
  have st₀ : Static74 (cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
      (.word (BitVec.ofNat _ (regionBase n .sort)))) ctx L :=
    st.of_same (by omega) (fun i fi li ui ↦ t0 i fi (by unfold low74Dir at li; omega)
      (by unfold low74Dir at li; omega))
      (fun i fi li ui ↦ t0 i fi (by omega) (by omega))
      (fun i fi li ui ↦ t0 i fi (by omega) (by omega))
  have h0 (i v : ℕ) (h : Holds m i v) (li : 151 ≤ i) (ui : i < 256) :
      Holds (cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
        (.word (BitVec.ofNat _ (regionBase n .sort)))) i v := by
    rw [Holds, t0 i (by omega) (by omega) (by omega)]; exact h
  refine MemSpec.mono (q5CopyTargets_spec (out := []) (U := regionBase n .sort) st₀
    (by unfold cstackBase; omega)
    (by simp; omega) (list.of_same fun i fi li ui ↦ t0 i fi (by omega) (by omega))
    (by omega) room (by simpa using roomQ) trivial (h0 _ _ c171 (by omega) (by omega))
    (by q5_read) (by q5_read) (h0 _ _ c163 (by omega) (by omega))
    (h0 _ _ c164 (by omega) (by omega)) (h0 _ _ c165 (by omega) (by omega))) ?_
  rintro k m' ⟨lst, c165', s1, s2, s3, sIn, sT, cost⟩
  refine ⟨lst, c165', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fi li ui; rw [s1.read fi li ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s2.read fi (by omega) ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s3.read fi li ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [sIn.read fi li (by omega)]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [sIn.read fi (by omega) ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui
    rw [sT.read fi (by simp; omega) (by omega)]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui
    rw [sT.read fi (by simp; omega) ui]; exact t0 i fi (by omega) (by omega)
  · simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at cost
    omega

end nil

@[expose] public def q5TypedHit74 : Stmt :=
  .seq (iteCell 154 (iteCell 150 q5EmptyCase q5OffCase) q5SameCase)
    (.seq (storeConstCell 1 169) (subConstCell 170 170 1))

@[expose] public def q5TypedMiss74 : Stmt :=
  .seq (subConstCell 155 170 1)
    (iteCell 155 (.seq q5EmptyCase (.seq (storeConstCell 1 169) (subConstCell 170 170 1)))
      (.seq q5AdvanceIJ (subConstCell 170 170 1)))

@[expose] public def q5TypedSearch74 : Stmt :=
  .seq q5DispatchPre (.seq q5Match74 (iteCell 151 q5TypedMiss74 q5TypedHit74))

@[expose] public def q5TypedFindBody74 : Stmt :=
  iteCell 169 q5TypedSearch74 (subConstCell 170 170 1)

@[expose] public def q5TypedGroup74 : Stmt :=
  .seq (storeConstCell 25 170) (.seq (storeConstCell 0 169) (.seq (proj74RealConst 161 (-2))
    (.seq (proj74RealConst 162 (-2)) (whileCell 170 q5TypedFindBody74))))

section find
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5TypedDone74 (C C1 ε : ℝ) (m0 : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (prev : Fin L.count → Fin n → Set (Fin n))
    (ord : Fin n ≃ Fin n) (t : ℕ) (p : Fin L.count) (g : Fin L.G) (row : Fin n → List (ℕ × ℕ))
    (D bT kT : ℕ) (rows0 : List (List (ℕ × ℕ))) (B : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) :
    Prop :=
  ∃ blk : List (List (ℕ × ℕ)),
    List.Forall₂ (Q5TypedRowOk74 ctx L prev ord t p D) (q5Interior L g (L.groupSize g)) blk ∧
    RowListBuild74 m bT kT (rows0 ++ blk) ∧ Holds m 165 (rows0.length + blk.length) ∧
    Same 163 165 m0 m ∧ Same 168 169 m0 m ∧ Same 171 cstackBase m0 m ∧
    Same (regionBase n .input) (regionBase n .sort) m0 m ∧
    Same (regionBase n .views) (bT + rows0.length + 1) m0 m ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
      (regionBase n .query) m0 m ∧
    Same (segBase n 27) (2 ^ wordWidth 96 n) m0 m ∧
    (a : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + q5TypedCost74 C1 ε ctx L row t g +
      (B : ℝ)

public theorem Q5TypedDone74.transport {C C1 ε : ℝ} {m0 m m' : Mem (wordWidth 96 n)}
    {prev : Fin L.count → Fin n → Set (Fin n)} {ord : Fin n ≃ Fin n} {t : ℕ} {p : Fin L.count}
    {g : Fin L.G} {row : Fin n → List (ℕ × ℕ)} {D bT kT : ℕ} {rows0 : List (List (ℕ × ℕ))}
    {B B' a a' : ℕ}
    (h : Q5TypedDone74 C C1 ε m0 ctx L prev ord t p g row D bT kT rows0 B m a)
    (bTlow : 171 ≤ bT)
    (keep : ∀ i, i < 2 ^ wordWidth 96 n → (171 ≤ i ∨ (163 ≤ i ∧ i < 169)) →
      m' (BitVec.ofNat _ i) = m (BitVec.ofNat _ i))
    (hc : a' + B ≤ a + B') :
    Q5TypedDone74 C C1 ε m0 ctx L prev ord t p g row D bT kT rows0 B' m' a' := by
  obtain ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sV, sQ, sB, cost⟩ := h
  have tr : ∀ lo hi, (171 ≤ lo ∨ (163 ≤ lo ∧ hi ≤ 169)) → Same lo hi m m' :=
    fun lo hi h i fi li ui ↦ keep i fi (by omega)
  have bI := (target74_bases n).1
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  refine ⟨blk, fa, lst.of_same (tr _ _ (Or.inl bTlow)),
    c165.of_same (tr 165 166 (Or.inr ⟨by omega, by omega⟩)) (by omega) le_rfl (by omega),
    s1.trans (tr _ _ (Or.inr ⟨le_rfl, by omega⟩)), s2.trans (tr _ _ (Or.inr ⟨by omega, by omega⟩)),
    s3.trans (tr _ _ (Or.inl le_rfl)), sIn.trans (tr _ _ (Or.inl (by omega))),
    sV.trans (tr _ _ (Or.inl (by omega))), sQ.trans (tr _ _ (Or.inl (by omega))),
    sB.trans (tr _ _ (Or.inl (by omega))), ?_⟩
  have : ((a' + B : ℕ) : ℝ) ≤ ((a + B' : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at this
  linarith

@[expose] public def Q5FindInv74 (C C1 ε : ℝ) (m0 : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (prev : Fin L.count → Fin n → Set (Fin n))
    (ord : Fin n ≃ Fin n) (t : ℕ) (p : Fin L.count) (g : Fin L.G) (row : Fin n → List (ℕ × ℕ))
    (D bT kT : ℕ) (rows0 : List (List (ℕ × ℕ))) (r : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) :
    Prop :=
  r ≤ 25 ∧ Holds m 170 r ∧
  ((Holds m 169 0 ∧ 0 < r ∧ (∀ o < 25 - r, ¬ Q5Serves74 ctx L g o t) ∧
      m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 (25 - r) : ℤ) : ℝ)) ∧
      m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 (25 - r) : ℤ) : ℝ)) ∧
      Same 0 150 m0 m ∧ Same 163 169 m0 m ∧ Same 171 (2 ^ wordWidth 96 n) m0 m ∧
      a ≤ (25 - r) * 250) ∨
    (Holds m 169 1 ∧
      Q5TypedDone74 C C1 ε m0 ctx L prev ord t p g row D bT kT rows0 ((25 - r) * 250) m a))

public theorem q5TypedFind74_step {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m0 : Mem (wordWidth 96 n)}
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
    {r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : Q5FindInv74 C C1 ε m0 ctx L prev ord t p g row D bT kT rows0 (r + 1) m a) :
    MemSpec q5TypedFindBody74 m fun k m' ↦
      Q5FindInv74 C C1 ε m0 ctx L prev ord t p g row D bT kT rows0 r m' (a + k + 4) := by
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
  obtain ⟨hr, c170, ⟨f169, -, hno, iC, jC, sLo, sMid, sHi, clk⟩ | ⟨f169, dn⟩⟩ := inv
  swap
  ·
    unfold q5TypedFindBody74
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ 1) f169
      (ofNat_word_ne_zero (by omega) (by omega)) ?_
    refine MemSpec.mono (subConstCell_spec (dst := 170) (a := r + 1) (k := 1) c170) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨by omega, by rw [Holds, cellUpdate_same]; try simp, Or.inr ⟨?_,
      dn.transport bTlow (fun i fi hi ↦ cellUpdate_other _ _ fi (by omega) (by omega)) ?_⟩⟩
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact f169
    · have : (25 - (r + 1)) * 250 + 250 = (25 - r) * 250 := by
        rw [show 25 - r = 25 - (r + 1) + 1 by omega]; ring
      omega
  obtain ⟨o, ho⟩ : ∃ o, o = 24 - r := ⟨_, rfl⟩
  have hro : 25 - (r + 1) = o := by omega
  rw [hro] at hno iC jC clk
  have oLt : o < 25 := by omega
  have hA : a + 250 ≤ (25 - r) * 250 := by
    have : o * 250 + 250 = (25 - r) * 250 := by
      rw [show 25 - r = o + 1 by omega]; ring
    omega
  have hA' : (a : ℝ) + 250 ≤ ((25 - r : ℕ) : ℝ) * 250 := by exact_mod_cast hA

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
  unfold q5TypedFindBody74
  refine MemSpec.iteCell_zero (by simpa using f169) ?_
  unfold q5TypedSearch74
  refine MemSpec.bind (q5DispatchPre_spec st fitW oLt
    (by rw [show 25 - o = r + 1 by omega]; exact c170) (rd _ _ c171 (by omega) (by omega))) ?_
  rintro k₁ m₁ ⟨c154, c150, keep₁, low₁, rfl⟩
  have tr₁ (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := keep₁.read fi li (Or.inr (Nat.zero_le _))
  have st₁ : Static74 m₁ ctx L := st.of_same (by omega)
    (fun i fi li ui ↦ tr₁ i fi (by unfold low74Dir at li; omega))
    (fun i fi li ui ↦ tr₁ i fi (by omega)) (fun i fi li ui ↦ tr₁ i fi (by omega))
  have h1 (c v : ℕ) (h : Holds m c v) (lc : 160 ≤ c) (fc : c < 2 ^ wordWidth 96 n) :
      Holds m₁ c v := by
    rw [Holds, tr₁ c fc lc]; exact h
  refine MemSpec.bind (q5Match74_spec st₁ fitW (g := g) oLt tFits c154 c150
    (h1 _ _ (rd _ _ c171 (by omega) (by omega)) (by omega) (by omega))
    (h1 _ _ (rd _ _ c182 (by omega) (by omega)) (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨b, c151, hb, fr₂, cost₂⟩
  have tr₂ (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) :
      m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (fr₂ i fi (by omega) (by omega) (by omega) (by omega) (by omega)).trans (tr₁ i fi li)
  have lo₂ : Same 0 150 m0 m₂ := fun i fi li ui ↦ by
    rw [fr₂ i fi (by omega) (by omega) (by omega) (by omega) (by omega), low₁.read fi li ui,
      sLo.read fi li ui]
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
  have e2 : k₂ ≤ 115 := cost₂
  have e2' : (k₂ : ℝ) ≤ 115 := by exact_mod_cast e2
  cases b with
  | false =>
    have hmiss : ¬ Q5Serves74 ctx L g o t := fun h ↦ absurd (hb.mpr h) (by simp)
    refine MemSpec.iteCell_zero (by simpa [comparisonWord] using c151) ?_
    unfold q5TypedMiss74
    mstep subConstCell_spec (dst := 155) (a := r + 1) (k := 1) c170₂
    set m₃ := cellUpdate m₂ 155 (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1))) with hm₃
    have t3 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h : i ≠ 155) :
        m₃ (BitVec.ofNat _ i) = m₂ (BitVec.ofNat _ i) := by
      rw [hm₃, cellUpdate_other _ _ fi (by omega) h]
    by_cases hr0 : r = 0
    ·
      have hnone : ∀ o' < 25, ¬ Q5Serves74 ctx L g o' t := by
        intro o' ho'
        rcases Nat.lt_or_ge o' o with c | c
        · exact hno o' c
        · have : o' = o := by omega
          subst this; exact hmiss
      refine MemSpec.iteCell_zero (by rw [hm₃, cellUpdate_same]; simp [hr0]) ?_
      have base₃ : ∀ i, i < 2 ^ wordWidth 96 n → ((163 ≤ i ∧ i < 169) ∨ 171 ≤ i) →
          m₃ (BitVec.ofNat _ i) = m0 (BitVec.ofNat _ i) := fun i fi hi ↦ by
        rw [t3 i fi (by omega), base₂ i fi hi]
      have st₃ : Static74 m₃ ctx L := st0.of_same (by omega)
        (fun i fi li ui ↦ base₃ i fi (Or.inr (by unfold low74Dir at li; omega)))
        (fun i fi li ui ↦ base₃ i fi (Or.inr (by omega)))
        (fun i fi li ui ↦ base₃ i fi (Or.inr (by omega)))
      have rd₃ : ∀ c v, Holds m0 c v → ((163 ≤ c ∧ c < 169) ∨ 171 ≤ c) →
          c < 2 ^ wordWidth 96 n → Holds m₃ c v := by
        intro c v hc hcr fc
        rw [Holds, base₃ c fc hcr]; exact hc
      have list₃ : RowListBuild74 m₃ bT kT rows0 :=
        list.of_same fun i fi li ui ↦ base₃ i fi (Or.inr (by omega))
      have roomQ0 : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query := by
        have := Nat.zero_le ((q5Interior L g (L.groupSize g)).length * D); omega
      refine MemSpec.bind (q5NilCase74_spec st₃ list₃ (by omega) room roomQ0
        (rd₃ _ _ c171 (by omega) (by omega)) (rd₃ _ _ c163 (by omega) (by omega))
        (rd₃ _ _ c164 (by omega) (by omega)) (rd₃ _ _ c165 (by omega) (by omega))) ?_
      rintro k₄ m₄ ⟨lst, c165', s1, s2, s3, sIn, sV, sQ, sB, cost₄⟩
      have c170₄ : Holds m₄ 170 (r + 1) := by
        rw [Holds, s3.read (by omega) (by omega) (by unfold cstackBase; omega),
          t3 170 (by omega) (by omega)]
        exact c170₂
      mstep storeConstCell_spec (k := 1) (dst := 169)
      refine MemSpec.mono (subConstCell_spec (dst := 170) (a := r + 1) (k := 1)
        (by rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact c170₄)) ?_
      rintro k₆ m₆ ⟨rfl, rfl⟩
      have up (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h1 : i ≠ 169) (h2 : i ≠ 170) :
          cellUpdate (cellUpdate m₄ 169 (.word (BitVec.ofNat (wordWidth 96 n) 1))) 170
            (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1))) (BitVec.ofNat _ i) =
            m₄ (BitVec.ofNat _ i) := by
        rw [cellUpdate_other _ _ fi (by omega) h2, cellUpdate_other _ _ fi (by omega) h1]
      have typed : ∀ s ∈ q5Interior L g (L.groupSize g),
          Q5TypedRowOk74 ctx L prev ord t p D s [] := by
        intro s hs
        obtain ⟨grp, hbd⟩ := q5Interior_grp st0.valid hs
        refine ⟨q5TypedRow74_nil (Q5Serves74.pieceTyped_empty st0 (prev p) hbd
          (fun o' ho' ↦ by rw [grp]; exact hnone o' ho')), by simp, by simp [CanonicalRuns],
          by simp⟩
      have hT : q5TypedCost74 C1 ε ctx L row t g = 56 := by
        unfold q5TypedCost74; rw [q5TypedSrc74_none hnone]; rfl
      have rc := q5RunCost_ge (ε := ε) Cpos n
        (List.replicate (q5Interior L g (L.groupSize g)).length [])
      simp only [List.map_replicate, List.sum_replicate, List.length_nil, Nat.mul_zero,
        Nat.zero_add, smul_eq_mul] at rc
      push_cast at rc
      have c4 : (k₄ : ℝ) ≤ 131 * ((q5Interior L g (L.groupSize g)).length : ℝ) +
          163 * (L.groupSize g : ℝ) + 56 := by exact_mod_cast cost₄
      refine ⟨by omega, by rw [Holds, cellUpdate_same]; try simp, Or.inr ⟨?_,
        List.replicate (q5Interior L g (L.groupSize g)).length [], q5_forall₂_replicate typed,
        lst.of_same fun i fi li ui ↦ up i fi (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_⟩⟩
      · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega), cellUpdate_same]
      · rw [Holds, up 165 (by omega) (by omega) (by omega)]; simpa using c165'
      · intro i fi li ui
        rw [up i fi (by omega) (by omega), s1.read fi (by omega) ui,
          base₃ i fi (Or.inl (by omega))]
      · intro i fi li ui
        rw [up i fi (by omega) (by omega), s2.read fi li ui, base₃ i fi (Or.inl (by omega))]
      · intro i fi li ui
        rw [up i fi (by omega) (by omega), s3.read fi (by omega) ui,
          base₃ i fi (Or.inr (by omega))]
      · intro i fi li ui
        rw [up i fi (by omega) (by omega), sIn.read fi li ui, base₃ i fi (Or.inr (by omega))]
      · intro i fi li ui
        rw [up i fi (by omega) (by omega), sV.read fi li ui, base₃ i fi (Or.inr (by omega))]
      · intro i fi li ui
        simp only [List.map_replicate, List.sum_replicate, List.length_nil, smul_eq_mul,
          Nat.mul_zero, Nat.add_zero] at li
        rw [up i fi (by omega) (by omega), sQ.read fi li ui, base₃ i fi (Or.inr (by omega))]
      · intro i fi li ui
        rw [up i fi (by omega) (by omega), sB.read fi li ui, base₃ i fi (Or.inr (by omega))]
      · rw [hT]
        push_cast
        linarith
    ·
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ (r' + 1))
        (by rw [hm₃, cellUpdate_same]; simp) (ofNat_word_ne_zero (by omega) (by omega)) ?_
      have i₃ : m₃ (BitVec.ofNat (wordWidth 96 n) 161) =
          some (.real ((offsetI74 o : ℤ) : ℝ)) := by rw [t3 161 (by omega) (by omega)]; exact i₂
      have j₃ : m₃ (BitVec.ofNat (wordWidth 96 n) 162) =
          some (.real ((offsetJ74 o : ℤ) : ℝ)) := by rw [t3 162 (by omega) (by omega)]; exact j₂
      refine MemSpec.bind (q5AdvanceIJ_spec (o := o) w2 i₃ j₃) ?_
      rintro k₄ m₄ ⟨i₄, j₄, fr₄, cost₄⟩
      have c170₄ : Holds m₄ 170 (r' + 1 + 1) := by
        rw [Holds, fr₄ 170 (by omega) (by omega) (by omega) (by omega) (by omega),
          t3 170 (by omega) (by omega)]
        exact c170₂
      refine MemSpec.mono (subConstCell_spec (dst := 170) (a := r' + 1 + 1) (k := 1) c170₄) ?_
      rintro k₅ m₅ ⟨rfl, rfl⟩
      have up (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h0 : i ≠ 155) (h1 : i ≠ 156)
          (h2 : i ≠ 161) (h3 : i ≠ 162) (h4 : i ≠ 170) :
          cellUpdate m₄ 170 (.word (BitVec.ofNat (wordWidth 96 n) (r' + 1 + 1 - 1)))
            (BitVec.ofNat _ i) = m₂ (BitVec.ofNat _ i) := by
        rw [cellUpdate_other _ _ fi (by omega) h4, fr₄ i fi h0 h1 h2 h3, t3 i fi h0]
      refine ⟨by omega, by rw [Holds, cellUpdate_same]; try simp, Or.inl ⟨?_, by omega, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [Holds, up 169 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          tr₂ 169 (by omega) (by omega)]
        exact f169
      · intro o' ho'
        rcases Nat.lt_or_ge o' o with c | c
        · exact hno o' c
        · have : o' = o := by omega
          subst this; exact hmiss
      · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
          show 25 - (r' + 1) = o + 1 by omega]
        exact i₄
      · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega),
          show 25 - (r' + 1) = o + 1 by omega]
        exact j₄
      · intro i fi li ui
        rw [up i fi (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact lo₂.read fi li ui
      · intro i fi li ui
        rw [up i fi (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact base₂ i fi (Or.inl ⟨li, ui⟩)
      · intro i fi li ui
        rw [up i fi (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact base₂ i fi (Or.inr li)
      · have : k₄ ≤ 37 := cost₄
        omega
  | true =>
    have hs : Q5Serves74 ctx L g o t := hb.mp rfl
    refine MemSpec.iteCell_nonzero (v := 1) (by simpa [comparisonWord] using c151)
      (one_ne_zero_word (by omega)) ?_
    unfold q5TypedHit74
    have c154₂ : m₂ (BitVec.ofNat (wordWidth 96 n) 154) = some (comparisonWord (wordWidth 96 n)
        (BitVec.ofNat (wordWidth 96 n) o == BitVec.ofNat (wordWidth 96 n) 12)) := by
      rw [fr₂ 154 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact c154
    have c150₂ : Holds m₂ 150 (L.groupNeighbour ctx.point g o) := by
      rw [Holds, fr₂ 150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact c150
    refine MemSpec.bind (q5Cases_specC (prev := prev p) rep Cpos C1pos lin st₂ npos hp oLt Dpos
      Dle rowsOk count stored big src₂ srcLow srcBelow list₂ room roomQ c154₂ c150₂
      (rd₂ _ _ c171 (by omega) (by omega)) (rd₂ _ _ c173 (by omega) (by omega))
      (rd₂ _ _ c174 (by omega) (by omega)) (rd₂ _ _ c175 (by omega) (by omega)) i₂ j₂
      (rd₂ _ _ c163 (by omega) (by omega)) (rd₂ _ _ c164 (by omega) (by omega))
      (rd₂ _ _ c165 (by omega) (by omega)) (rd₂ _ _ c168 (by omega) (by omega))) ?_
    rintro k₃ m₃ ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, cost₃⟩
    have c170₃ : Holds m₃ 170 (r + 1) := by
      rw [Holds, s3.read (by omega) (by omega) (by unfold cstackBase; omega)]; exact c170₂
    mstep storeConstCell_spec (k := 1) (dst := 169)
    refine MemSpec.mono (subConstCell_spec (dst := 170) (a := r + 1) (k := 1)
      (by rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact c170₃)) ?_
    rintro k₅ m₅ ⟨rfl, rfl⟩
    have up (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h1 : i ≠ 169) (h2 : i ≠ 170) :
        cellUpdate (cellUpdate m₃ 169 (.word (BitVec.ofNat (wordWidth 96 n) 1))) 170
          (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1))) (BitVec.ofNat _ i) =
          m₃ (BitVec.ofNat _ i) := by
      rw [cellUpdate_other _ _ fi (by omega) h2, cellUpdate_other _ _ fi (by omega) h1]
    have typed : List.Forall₂ (Q5TypedRowOk74 ctx L prev ord t p D)
        (q5Interior L g (L.groupSize g)) blk := by
      refine q5_forall₂_imp_mem (fun s hs' r h ↦ ?_) fa
      obtain ⟨grp, -⟩ := q5Interior_grp st0.valid hs'
      exact ⟨q5TypedRow74_of_q5Row (Q5Serves74.offsetType st0 (by rw [grp]; exact hs)) h.1,
        h.2.1, h.2.2.1, h.2.2.2⟩
    obtain ⟨g', hsrc, -⟩ := id hs
    have hT : q5SrcCost C1 ε L ctx.point row g o = q5TypedCost74 C1 ε ctx L row t g := by
      unfold q5TypedCost74
      rw [q5TypedSrc74_eq st0 oLt hs, hsrc, q5SrcCost_of_src row hsrc]
      try rfl
    refine ⟨by omega, by rw [Holds, cellUpdate_same]; try simp, Or.inr ⟨?_, blk, typed,
      lst.of_same fun i fi li ui ↦ up i fi (by omega) (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩⟩
    · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega), cellUpdate_same]
    · rw [Holds, up 165 (by omega) (by omega) (by omega)]; exact c165'
    · intro i fi li ui
      rw [up i fi (by omega) (by omega), s1.read fi (by omega) ui,
        base₂ i fi (Or.inl (by omega))]
    · intro i fi li ui
      rw [up i fi (by omega) (by omega), s2.read fi li ui, base₂ i fi (Or.inl (by omega))]
    · intro i fi li ui
      rw [up i fi (by omega) (by omega), s3.read fi (by omega) ui,
        base₂ i fi (Or.inr (by omega))]
    · intro i fi li ui
      rw [up i fi (by omega) (by omega), sIn.read fi li ui, base₂ i fi (Or.inr (by omega))]
    · intro i fi li ui
      rw [up i fi (by omega) (by omega), sV.read fi li ui, base₂ i fi (Or.inr (by omega))]
    · intro i fi li ui
      rw [up i fi (by omega) (by omega), sQ.read fi li ui, base₂ i fi (Or.inr (by omega))]
    · intro i fi li ui
      rw [up i fi (by omega) (by omega), sB.read fi li ui, base₂ i fi (Or.inr (by omega))]
    · rw [← hT]
      push_cast
      linarith

public theorem q5TypedGroup74_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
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
    (c182 : Holds m 182 t) :
    MemSpec q5TypedGroup74 m fun k m' ↦
      Q5TypedDone74 C C1 ε m ctx L prev ord t p g row D bT kT rows0 6300 m' k := by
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
  unfold q5TypedGroup74
  mstep storeConstCell_spec (k := 25) (dst := 170)
  mstep storeConstCell_spec (k := 0) (dst := 169)
  mstep proj74RealConst_spec (dst := 161) (q := -2)
  mstep proj74RealConst_spec (dst := 162) (q := -2)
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
  refine MemSpec.mono (MemSpec.whileCell_acc
    (Q5FindInv74 C C1 ε m₁ ctx L prev ord t p g row D bT kT rows0) (by omega) ?_ ?_
    (N := 25) (a := 0) ?_) ?_
  · rintro r m' a ⟨hr, c170, -⟩
    exact ⟨by omega, c170⟩
  · intro r m' a hI
    exact q5TypedFind74_step rep Cpos C1pos lin st₁ npos hp tFits Dpos Dle rowsOk count stored
      big (src.of_same (s1 _ _ (Or.inl (by omega)))) srcLow srcBelow
      (list.of_same (s1 _ _ (Or.inl (by omega)))) room roomQ
      (r1 _ _ c171 (by omega) (by omega)) (r1 _ _ c173 (by omega) (by omega))
      (r1 _ _ c174 (by omega) (by omega)) (r1 _ _ c175 (by omega) (by omega))
      (r1 _ _ c163 (by omega) (by omega)) (r1 _ _ c164 (by omega) (by omega))
      (r1 _ _ c165 (by omega) (by omega)) (r1 _ _ c168 (by omega) (by omega))
      (r1 _ _ c182 (by omega) (by omega)) hI
  · refine ⟨le_rfl, by q5_read [hm₁], Or.inl ⟨by q5_read [hm₁], by norm_num,
      fun o h ↦ absurd h (by omega), ?_, ?_, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      by norm_num⟩⟩
    · rw [show 25 - 25 = 0 by rfl, I0]; cell_read [hm₁]
    · rw [show 25 - 25 = 0 by rfl, J0]; cell_read [hm₁]
  · rintro k m' ⟨a', ⟨-, -, ⟨-, h0, -⟩ | ⟨-, blk, fa, lst, c165', d1, d2, d3, dIn, dV, dQ, dB,
      clk⟩⟩, hk⟩
    · exact absurd h0 (lt_irrefl 0)
    refine ⟨blk, fa, lst, c165', (s1 _ _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans d1,
      (s1 _ _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans d2,
      (s1 _ _ (Or.inl (by omega))).trans d3, (s1 _ _ (Or.inl (by omega))).trans dIn,
      (s1 _ _ (Or.inl (by omega))).trans dV, (s1 _ _ (Or.inl (by omega))).trans dQ,
      (s1 _ _ (Or.inl (by omega))).trans dB, ?_⟩
    have e : (k : ℝ) = (a' : ℝ) + 3 := by exact_mod_cast (by omega : k = a' + 3)
    have hB : ((((25 - 0) * 250 : ℕ)) : ℝ) = 6250 := by norm_num
    push_cast
    linarith

end find

@[expose] public def q5TypedPieceBody74 : Stmt :=
  .seq q5TypedGroup74 (.seq (addConstCell 171 171 1) (subConstCell 172 172 1))

@[expose] public def q5TypedLoop74 : Stmt := .seq q5PieceSetup (whileCell 172 q5TypedPieceBody74)

section pieceLoop
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public noncomputable def q5TypedGroupCost74 (C1 ε : ℝ) (ctx : Section74Context n)
    (L : StaticData74 n) (row : Fin n → List (ℕ × ℕ)) (t : ℕ) (g : Fin L.G) : ℝ :=
  163 * (L.groupSize g : ℝ) + q5TypedCost74 C1 ε ctx L row t g + 6320

@[expose] public noncomputable def q5TypedGroupCostAt74 (C1 ε : ℝ) (ctx : Section74Context n)
    (L : StaticData74 n) (row : Fin n → List (ℕ × ℕ)) (t x : ℕ) : ℝ :=
  if hx : x < L.G then q5TypedGroupCost74 C1 ε ctx L row t ⟨x, hx⟩ else 0

@[expose] public def Q5TypedPieceInv74 (C C1 ε : ℝ) (m1 : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (prev : Fin L.count → Fin n → Set (Fin n))
    (ord : Fin n ≃ Fin n) (t : ℕ) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ))
    (D bT kT : ℕ) (rows0 : List (List (ℕ × ℕ))) (i : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) :
    Prop :=
  i ≤ L.pieceGrpCount p ∧ Holds m 172 i ∧
  Holds m 171 (L.pieceGrpStart p + (L.pieceGrpCount p - i)) ∧
  ∃ gb : List (List (List (ℕ × ℕ))), gb.length = L.pieceGrpCount p - i ∧
    (∀ x (h : x < gb.length) (g : Fin L.G), (g : ℕ) = L.pieceGrpStart p + x →
      List.Forall₂ (Q5TypedRowOk74 ctx L prev ord t p D) (q5Interior L g (L.groupSize g))
        gb[x]) ∧
    RowListBuild74 m bT kT (rows0 ++ gb.flatten) ∧
    Holds m 165 (rows0.length + gb.flatten.length) ∧
    gb.flatten.length ≤ q5SizeSum L p (L.pieceGrpCount p - i) ∧
    (gb.flatten.map List.length).sum ≤ q5SizeSum L p (L.pieceGrpCount p - i) * D ∧
    Same 163 165 m1 m ∧ Same 168 169 m1 m ∧ Same 173 cstackBase m1 m ∧
    Same (regionBase n .input) (regionBase n .sort) m1 m ∧
    Same (regionBase n .views) (bT + rows0.length + 1) m1 m ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (gb.flatten.map List.length).sum))
      (regionBase n .query) m1 m ∧
    Same (segBase n 27) (2 ^ wordWidth 96 n) m1 m ∧
    (a : ℝ) ≤ q5RunCost C ε n gb.flatten +
      ∑ x ∈ Finset.range (L.pieceGrpCount p - i),
        q5TypedGroupCostAt74 C1 ε ctx L row t (L.pieceGrpStart p + x)

public theorem q5TypedPieceStep74_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m1 : Mem (wordWidth 96 n)}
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
    {i : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : Q5TypedPieceInv74 C C1 ε m1 ctx L prev ord t p row D bT kT rows0 (i + 1) m a) :
    MemSpec q5TypedPieceBody74 m fun k m' ↦
      Q5TypedPieceInv74 C C1 ε m1 ctx L prev ord t p row D bT kT rows0 i m' (a + k + 4) := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hv := st1.valid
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
    unfold q5SizeAt; rw [dif_pos gLt, gEq]
  have costAt : q5TypedGroupCostAt74 C1 ε ctx L row t (L.pieceGrpStart p + j) =
      q5TypedGroupCost74 C1 ε ctx L row t g := by
    unfold q5TypedGroupCostAt74; rw [dif_pos gLt, gEq]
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
  unfold q5TypedPieceBody74
  refine MemSpec.bind (q5TypedGroup74_spec rep Cpos C1pos lin st npos hp tFits
    (rows0 := rows0 ++ gb.flatten) Dpos Dle rowsOk (q5_count_of_canon hv Dle canon) stored big
    (src.of_same (sV.mono srcLow (by omega))) srcLow srcBelow lst roomG roomQG
    (by rw [hgv]; exact c171) (rd _ _ c173 (by omega)) (rd _ _ c174 (by omega))
    (rd _ _ c175 (by omega)) (rd _ _ c163 (by omega)) (rd _ _ c164 (by omega))
    (by rw [List.length_append]; exact c165) (rd _ _ c168 (by omega))
    (rd _ _ c182 (by omega))) ?_
  rintro k₁ m₂ ⟨blk, typ, lst₂, c165₂, t1, t2, t3, tIn, tV, tQ, tB, cost⟩
  have g171 : Holds m₂ 171 (L.pieceGrpStart p + j) :=
    c171.of_same t3 (by omega) le_rfl (by unfold cstackBase; omega)
  have g172 : Holds m₂ 172 (i + 1) :=
    c172.of_same t3 (by omega) (by omega) (by unfold cstackBase; omega)
  mstep addConstCell_spec (a := L.pieceGrpStart p + j) (k := 1) g171
  refine MemSpec.mono (subConstCell_spec (a := i + 1) (k := 1) (by cell_read)) ?_
  rintro k₃ m₃ ⟨rfl, hm₃⟩
  have keep : ∀ c, c < 2 ^ wordWidth 96 n → c ≠ 171 → c ≠ 172 →
      m₃ (BitVec.ofNat _ c) = m₂ (BitVec.ofNat _ c) := by
    intro c fc h1 h2; rw [hm₃]; cell_read
  have sm : ∀ lo hi, (172 < lo ∨ hi ≤ 171) → Same lo hi m₂ m₃ :=
    fun lo hi h c fc lc uc ↦ keep c fc (by omega) (by omega)
  have hfl : (gb ++ [blk]).flatten = gb.flatten ++ blk := by simp
  have blen := typ.length_eq
  have bsum := q5Typed_sum_le typ
  have bTlow : 172 < bT := by omega
  refine ⟨by omega, by rw [hm₃]; q5_read [Nat.add_sub_cancel], ?_, gb ++ [blk], ?_,
    ?_, ?_, ?_, ?_, ?_, (s1.trans t1).trans (sm _ _ (Or.inr (by omega))),
    (s2.trans t2).trans (sm _ _ (Or.inr (by omega))),
    (s3.trans (t3.mono (by omega) le_rfl)).trans (sm _ _ (Or.inl (by omega))),
    (sIn.trans tIn).trans (sm _ _ (Or.inl (by omega))),
    (sV.trans (tV.mono le_rfl (by simp only [List.length_append]; omega))).trans
      (sm _ _ (Or.inl (by omega))),
    ?_, (sB.trans tB).trans (sm _ _ (Or.inl (by omega))), ?_⟩
  · rw [show L.pieceGrpCount p - i = j + 1 by omega, hm₃, ← Nat.add_assoc]
    q5_read
  · simp only [List.length_append, List.length_singleton]; omega
  · intro x hx g' hg'
    simp only [List.length_append, List.length_singleton] at hx
    rcases Nat.lt_or_ge x gb.length with c | c
    · rw [List.getElem_append_left c]; exact gtyp x c g' hg'
    · have e : x = gb.length := by omega
      subst e
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have : g' = g := Fin.ext (by rw [hg', hgv, gl])
      subst this
      exact typ
  · rw [hfl, ← List.append_assoc]
    exact lst₂.of_same (sm _ _ (Or.inl (by omega)))
  · rw [hfl, List.length_append, ← Nat.add_assoc]
    have h165 : Holds m₂ 165 ((rows0 ++ gb.flatten).length + blk.length) := c165₂
    rw [List.length_append] at h165
    exact h165.of_same (sm 165 166 (Or.inr (by omega))) (by omega) le_rfl (by omega)
  · rw [hfl, List.length_append, show L.pieceGrpCount p - i = j + 1 by omega, sumSucc]
    omega
  · rw [hfl, List.map_append, List.sum_append, show L.pieceGrpCount p - i = j + 1 by omega, a3]
    have : blk.length * D ≤ L.groupSize g * D := Nat.mul_le_mul_right D (by omega)
    omega
  · intro c fc lc uc
    rw [hfl, List.map_append, List.sum_append] at lc
    rw [keep c fc (by omega) (by omega), tQ.read fc (by rw [rbEq]; omega) uc]
    exact sQ.read fc (by omega) uc
  · rw [hfl, q5RunCost_append, show L.pieceGrpCount p - i = j + 1 by omega,
      Finset.sum_range_succ, costAt]
    unfold q5TypedGroupCost74
    push_cast at cost ⊢
    linarith

public theorem q5TypedLoop74_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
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
    (c182 : Holds m 182 t) :
    MemSpec q5TypedLoop74 m fun k m' ↦ ∃ gb : List (List (List (ℕ × ℕ))),
      gb.length = L.pieceGrpCount p ∧
      (∀ x (h : x < gb.length) (g : Fin L.G), (g : ℕ) = L.pieceGrpStart p + x →
        List.Forall₂ (Q5TypedRowOk74 ctx L prev ord t p D) (q5Interior L g (L.groupSize g))
          gb[x]) ∧
      RowListBuild74 m' bT kT (rows0 ++ gb.flatten) ∧
      Holds m' 165 (rows0.length + gb.flatten.length) ∧
      gb.flatten.length ≤ (L.piece p).card ∧
      (gb.flatten.map List.length).sum ≤ (L.piece p).card * D ∧
      Same 163 165 m m' ∧ Same 173 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (gb.flatten.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      (k : ℝ) ≤ q5RunCost C ε n gb.flatten +
        ∑ g ∈ q5PieceGroups L p, q5TypedGroupCost74 C1 ε ctx L row t g +
        ((4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115 : ℕ) : ℝ) := by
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
  refine MemSpec.bind (q5PieceSetup_spec st fitW c173) ?_
  rintro k₁ m₁ ⟨c168, c171, c172, fr, rfl⟩
  have sm : ∀ lo hi, (172 < lo ∨ (hi ≤ 168 ∧ 159 ≤ lo)) → Same lo hi m m₁ :=
    fun lo hi h c fc lc uc ↦ fr c fc (by omega) (by omega) (by omega) (by omega) (by omega)
  have st1 : Static74 m₁ ctx L := st.of_same (by omega)
    (sm _ _ (Or.inl (by unfold low74Dir; omega))) (sm _ _ (Or.inl (by omega)))
    (sm _ _ (Or.inl (by omega)))
  have rd : ∀ c v, Holds m c v → (172 < c ∨ (159 ≤ c ∧ c < 168)) → c < 2 ^ wordWidth 96 n →
      Holds m₁ c v := fun c v hc hr fc ↦ by
    rw [Holds, fr c fc (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc
  refine MemSpec.mono (MemSpec.whileCell_acc
    (Q5TypedPieceInv74 C C1 ε m₁ ctx L prev ord t p row D bT kT rows0) (by omega) ?_ ?_
    (N := L.pieceGrpCount p) (a := 0) ?_) ?_
  · rintro i m' a ⟨hi, c172', -⟩
    exact ⟨by omega, c172'⟩
  · intro i m' a hI
    exact q5TypedPieceStep74_spec rep Cpos C1pos lin st1 npos tFits Dpos Dle canon stored big
      (src.of_same (sm _ _ (Or.inl (by omega)))) srcLow srcBelow room roomQ
      (rd _ _ c173 (by omega) (by omega)) (rd _ _ c174 (by omega) (by omega))
      (rd _ _ c175 (by omega) (by omega)) (rd _ _ c163 (by omega) (by omega))
      (rd _ _ c164 (by omega) (by omega)) c168 (rd _ _ c182 (by omega) (by omega)) hI
  · refine ⟨le_rfl, c172, by simpa using c171, [], by simp, fun x h ↦ absurd h (by simp), ?_, ?_,
      by simp, by simp, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, by simp [q5RunCost_nil]⟩
    · simpa using list.of_same (sm _ _ (Or.inl (by omega)))
    · simpa using rd _ _ c165 (by omega) (by omega)
  · rintro k m' ⟨a', ⟨-, -, -, gb, gl, gtyp, lst, c165', flen, fsum, s1, s2, s3, sIn, sV, sQ, sB,
      clk⟩, hk⟩
    simp only [Nat.sub_zero] at gl gtyp flen fsum clk
    rw [q5SizeSum_total hv p] at flen fsum
    have s173 : Same 173 cstackBase m m' := (sm _ _ (Or.inl (by omega))).trans s3
    refine ⟨gb, gl, gtyp, lst, c165', flen, fsum,
      (sm 163 165 (Or.inr ⟨by omega, by omega⟩)).trans s1, s173,
      (sm _ _ (Or.inl (by omega))).trans sIn,
      (sm _ _ (Or.inl (by omega))).trans sV, (sm _ _ (Or.inl (by omega))).trans sQ,
      (sm _ _ (Or.inl (by omega))).trans sB, ?_⟩
    have hs : ∑ x ∈ Finset.range (L.pieceGrpCount p),
        q5TypedGroupCostAt74 C1 ε ctx L row t (L.pieceGrpStart p + x) =
        ∑ g ∈ q5PieceGroups L p, q5TypedGroupCost74 C1 ε ctx L row t g := by
      unfold q5TypedGroupCostAt74
      exact q5_sum_pieceGroups hv p _
    rw [hs] at clk
    have e : (4 * Nat.clog 2 (6 * n ^ 2 + 1) + 112 + k : ℕ) =
        (4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115 : ℕ) + a' := by omega
    rw [e]
    push_cast
    linarith

end pieceLoop

#print axioms q5_forall₂_imp_mem
#print axioms q5SrcCost_of_src
#print axioms q5Typed_sum_le
#print axioms q5NilCase74_spec
#print axioms Q5TypedDone74.transport
#print axioms q5TypedFind74_step
#print axioms q5TypedGroup74_spec
#print axioms q5TypedPieceStep74_spec
#print axioms q5TypedLoop74_spec

end BaselineAudit
