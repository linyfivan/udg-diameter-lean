module

public import Round74SpecAudit
public import Grow74QueryPieceAudit

namespace BaselineAudit
open UDG.Ram

section logic
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5Serves74 (ctx : Section74Context n) (L : StaticData74 n) (g : Fin L.G)
    (o t : ℕ) : Prop :=
  ∃ g' : Fin L.G, q5Src L ctx.point g o = some g' ∧
    ∃ h : L.groupStart g' < n, ctx.kind (L.member ⟨L.groupStart g', h⟩) + 1 = t

public theorem q5_first_member_grp {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (g' : Fin L.G) (h : L.groupStart g' < n) : L.grpOf (L.member ⟨L.groupStart g', h⟩) = g' := by
  have pos := q5_groupSize_pos hv g'
  refine (hv.member_grpOf_eq_iff g' _).mpr ⟨le_rfl, ?_⟩
  show L.groupStart g' < L.groupStart g' + L.groupSize g'
  omega

public theorem q5Src_cell {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ) {s : Fin n}
    {o : ℕ} {g' : Fin L.G} (hs : q5Src L point (L.grpOf s) o = some g') (v : Fin n)
    (hvg : L.grpOf v = g') :
    halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point s)) o := by
  unfold q5Src at hs
  by_cases h12 : o = 12
  · rw [ite_eq_left h12] at hs
    subst h12
    rw [gridOffsetCell_twelve]
    have e := Option.some.inj hs
    exact ((hv.grp_spec v s).mp (hvg.trans e.symm)).2
  · rw [ite_eq_right h12] at hs
    by_cases z : L.groupNeighbour point (L.grpOf s) o = 0
    · rw [dite_eq_left z] at hs
      exact absurd hs (by simp)
    · rw [dite_eq_right z] at hs
      have e := congrArg Fin.val (Option.some.inj hs)
      simp only at e
      have hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1 := by omega
      exact ((hv.mem_groupNeighbour_iff hg v).mp hvg).2

public theorem q5Src_eq_none {point : Fin n → ℝ × ℝ} {g : Fin L.G} {o : ℕ}
    (h : q5Src L point g o = none) : o ≠ 12 ∧ L.groupNeighbour point g o = 0 := by
  unfold q5Src at h
  by_cases h12 : o = 12
  · rw [ite_eq_left h12] at h
    exact absurd h (by simp)
  · rw [ite_eq_right h12] at h
    by_cases z : L.groupNeighbour point g o = 0
    · exact ⟨h12, z⟩
    · rw [dite_eq_right z] at h
      exact absurd h (by simp)

public theorem Static74.kind_of_offsetCell {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    {s u : Fin n} {o : ℕ}
    (hc : halfUnitCell (ctx.point u) = gridOffsetCell (halfUnitCell (ctx.point s)) o) :
    ctx.kind u + 1 = offsetType74 (halfUnitCell (ctx.point s)) o := by
  rw [st.kind_eq]
  unfold offsetType74
  rw [← hc]
  rfl

public theorem Q5Serves74.offsetType {w : ℕ} {m : Mem w} (st : Static74 m ctx L) {s : Fin n}
    {o t : ℕ} (h : Q5Serves74 ctx L (L.grpOf s) o t) :
    offsetType74 (halfUnitCell (ctx.point s)) o = t := by
  obtain ⟨g', hs, hlt, hk⟩ := h
  have mem := q5_first_member_grp st.valid g' hlt
  rw [← hk, st.kind_of_offsetCell (q5Src_cell st.valid hs _ mem)]

public theorem Q5Serves74.of_src {w : ℕ} {m : Mem w} (st : Static74 m ctx L) {s : Fin n}
    {o : ℕ} {g' : Fin L.G} (hs : q5Src L ctx.point (L.grpOf s) o = some g') :
    Q5Serves74 ctx L (L.grpOf s) o (offsetType74 (halfUnitCell (ctx.point s)) o) := by
  have pos := q5_groupSize_pos st.valid g'
  have fit := L.groupStart_add_groupSize_le g'
  have hlt : L.groupStart g' < n := by omega
  exact ⟨g', hs, hlt,
    st.kind_of_offsetCell (q5Src_cell st.valid hs _ (q5_first_member_grp st.valid g' hlt))⟩

public theorem offsetType74_inj {cell : ℤ × ℤ} {o1 o2 : ℕ} (h1 : o1 < 25) (h2 : o2 < 25)
    (e : offsetType74 cell o1 = offsetType74 cell o2) : o1 = o2 := by
  unfold offsetType74 at e
  have ti : typeIndex (halfUnitCellType (gridOffsetCell cell o1)) =
      typeIndex (halfUnitCellType (gridOffsetCell cell o2)) := by omega
  have ty := (typeIndex_eq_iff_of_mem (halfUnitCellType_mem _) (halfUnitCellType_mem _)).mp ti
  have c := halfUnitCellType_stencil_unique (gridOffsetCell_near cell h1)
    (gridOffsetCell_near cell h2) ty
  unfold gridOffsetCell at c
  obtain ⟨c1, c2⟩ := Prod.ext_iff.mp c
  simp only at c1 c2
  omega

public theorem Q5Serves74.unique {w : ℕ} {m : Mem w} (st : Static74 m ctx L) {g : Fin L.G}
    {o1 o2 t : ℕ} (h1 : o1 < 25) (h2 : o2 < 25) (s1 : Q5Serves74 ctx L g o1 t)
    (s2 : Q5Serves74 ctx L g o2 t) : o1 = o2 := by
  obtain ⟨s, hs⟩ := st.valid.grp_surj g
  subst hs
  exact offsetType74_inj h1 h2 ((s1.offsetType st).trans (s2.offsetType st).symm)

public theorem Q5Serves74.pieceTyped_empty {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (prev : Fin n → Set (Fin n)) {s : Fin n} (hs : s ∉ L.bd) {t : ℕ}
    (hno : ∀ o < 25, ¬ Q5Serves74 ctx L (L.grpOf s) o t) :
    pieceTyped ctx.graph ctx.kind prev t s = ∅ := by
  by_cases hex : ∃ o < 25, offsetType74 (halfUnitCell (ctx.point s)) o = t
  · obtain ⟨o, ho, ht⟩ := hex
    cases hq : q5Src L ctx.point (L.grpOf s) o with
    | none =>
      obtain ⟨-, z⟩ := q5Src_eq_none hq
      rw [← ht]
      exact st.pieceTyped_offset_zero prev hs ho z
    | some g' =>
      exfalso
      refine hno o ho ?_
      rw [← ht]
      exact Q5Serves74.of_src st hq
  · exact st.pieceTyped_off_stencil prev fun o ho e ↦ hex ⟨o, ho, e⟩

public theorem q5TypedRow74_of_q5Row {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {t : ℕ} {p : Fin L.count} {s : Fin n} {o : ℕ} {r : List (ℕ × ℕ)}
    (ht : offsetType74 (halfUnitCell (ctx.point s)) o = t)
    (h : Q5Row ctx (prev p) ord (pieceGround74 ctx L p) o s r) :
    LocalRuns ord (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev t p s) r := by
  unfold Q5Row LocalRuns at h
  unfold LocalRuns q5TypedRow74
  rw [← ht, h]
  exact Set.inter_eq_left.mpr Set.inter_subset_left

public theorem q5TypedRow74_nil {prev : Fin L.count → Fin n → Set (Fin n)}
    {ord : Fin n ≃ Fin n} {t : ℕ} {p : Fin L.count} {s : Fin n}
    (h : pieceTyped ctx.graph ctx.kind (prev p) t s = ∅) :
    LocalRuns ord (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev t p s) [] := by
  unfold LocalRuns q5TypedRow74
  rw [h, runSet_nil]
  simp

public theorem q5Typed_row_of_selection {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (prev : Fin L.count → Fin n → Set (Fin n)) (ord : Fin n ≃ Fin n) {t : ℕ}
    {p : Fin L.count} {s : Fin n} (hs : s ∉ L.bd) {r : List (ℕ × ℕ)}
    (sel : (∃ o < 25, Q5Serves74 ctx L (L.grpOf s) o t ∧
        Q5Row ctx (prev p) ord (pieceGround74 ctx L p) o s r) ∨
      ((∀ o < 25, ¬ Q5Serves74 ctx L (L.grpOf s) o t) ∧ r = [])) :
    LocalRuns ord (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev t p s) r := by
  rcases sel with ⟨o, -, hsv, hrow⟩ | ⟨hno, rfl⟩
  · exact q5TypedRow74_of_q5Row (hsv.offsetType st) hrow
  · exact q5TypedRow74_nil (Q5Serves74.pieceTyped_empty st (prev p) hs hno)

public theorem q5Run74_rows_of_selection {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (prev : Fin L.count → Fin n → Set (Fin n)) (ord : Fin n ≃ Fin n) (t : ℕ)
    (p : Fin L.count) (q : Q5Run74 n)
    (canon : ∀ s ∈ L.piece p \ L.bd, CanonicalRuns (q.out s) ∧
      ∀ x ∈ q.out s, x.2 ≤ (pieceGround74 ctx L p).card)
    (sel : ∀ s ∈ L.piece p \ L.bd, (∃ o < 25, Q5Serves74 ctx L (L.grpOf s) o t ∧
        Q5Row ctx (prev p) ord (pieceGround74 ctx L p) o s (q.out s)) ∨
      ((∀ o < 25, ¬ Q5Serves74 ctx L (L.grpOf s) o t) ∧ q.out s = [])) :
    ∀ s ∈ L.piece p \ L.bd, CanonicalRuns (q.out s) ∧
      (∀ x ∈ q.out s, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev t p s) (q.out s) := by
  intro s hs
  exact ⟨(canon s hs).1, (canon s hs).2,
    q5Typed_row_of_selection st prev ord (Finset.mem_sdiff.mp hs).2 (sel s hs)⟩

end logic

section charge
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public noncomputable def q5TypedSrc74 (ctx : Section74Context n) (L : StaticData74 n)
    (t : ℕ) (g : Fin L.G) : Option (Fin L.G) := by
  classical
  exact if h : ∃ o, o < 25 ∧ Q5Serves74 ctx L g o t then q5Src L ctx.point g (Nat.find h)
    else none

public theorem q5TypedSrc74_eq {w : ℕ} {m : Mem w} (st : Static74 m ctx L) {g : Fin L.G}
    {o t : ℕ} (ho : o < 25) (hs : Q5Serves74 ctx L g o t) :
    q5TypedSrc74 ctx L t g = q5Src L ctx.point g o := by
  classical
  have h : ∃ o, o < 25 ∧ Q5Serves74 ctx L g o t := ⟨o, ho, hs⟩
  unfold q5TypedSrc74
  rw [dite_eq_left h]
  congr 1
  exact Q5Serves74.unique st (Nat.find_spec h).1 ho (Nat.find_spec h).2 hs

public theorem q5TypedSrc74_none {g : Fin L.G} {t : ℕ}
    (hno : ∀ o < 25, ¬ Q5Serves74 ctx L g o t) : q5TypedSrc74 ctx L t g = none := by
  unfold q5TypedSrc74
  rw [dite_eq_right]
  rintro ⟨o, ho, hs⟩
  exact hno o ho hs

public theorem q5TypedSrc74_cases (t : ℕ) (g : Fin L.G) :
    q5TypedSrc74 ctx L t g = none ∨ ∃ o < 25, q5TypedSrc74 ctx L t g = q5Src L ctx.point g o := by
  classical
  unfold q5TypedSrc74
  by_cases h : ∃ o, o < 25 ∧ Q5Serves74 ctx L g o t
  · rw [dite_eq_left h]
    exact Or.inr ⟨Nat.find h, (Nat.find_spec h).1, rfl⟩
  · rw [dite_eq_right h]
    exact Or.inl rfl

public theorem q5_typed_src_sum_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    (p : Fin L.count) (f : Fin L.G → ℝ) (fpos : ∀ g, 0 ≤ f g)
    (src : Fin L.G → Option (Fin L.G))
    (hsrc : ∀ g, src g = none ∨ ∃ o < 25, src g = q5Src L point g o) :
    ∑ g ∈ q5PieceGroups L p, (src g).elim 0 f ≤ 25 * ∑ g ∈ q5PieceGroups L p, f g := by
  have each : ∀ g, (src g).elim 0 f ≤ ∑ o ∈ Finset.range 25, (q5Src L point g o).elim 0 f := by
    intro g
    have nn : ∀ o, 0 ≤ (q5Src L point g o).elim 0 f := fun o ↦ by
      cases q5Src L point g o <;> simp [fpos]
    rcases hsrc g with e | ⟨o, ho, e⟩
    · rw [e]
      simp only [Option.elim_none]
      exact Finset.sum_nonneg fun o _ ↦ nn o
    · rw [e]
      exact Finset.single_le_sum (fun o _ ↦ nn o) (Finset.mem_range.mpr ho)
  calc _ ≤ ∑ g ∈ q5PieceGroups L p, ∑ o ∈ Finset.range 25, (q5Src L point g o).elim 0 f :=
        Finset.sum_le_sum fun g _ ↦ each g
    _ = ∑ o ∈ Finset.range 25, ∑ g ∈ q5PieceGroups L p, (q5Src L point g o).elim 0 f :=
        Finset.sum_comm
    _ ≤ ∑ o ∈ Finset.range 25, ∑ g ∈ q5PieceGroups L p, f g :=
        Finset.sum_le_sum fun o _ ↦ q5_sum_src_le h p o f fpos
    _ = 25 * ∑ g ∈ q5PieceGroups L p, f g := by simp

public theorem q5_typed_src_records_le {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (p : Fin L.count) (t : ℕ) (row : Fin n → List (ℕ × ℕ)) :
    ∑ g ∈ q5PieceGroups L p,
      (q5TypedSrc74 ctx L t g).elim 0 (fun g' ↦ ((L.groupRecords74 g' row).length : ℝ)) ≤
      25 * ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) := by
  refine (q5_typed_src_sum_le st.valid p _ (fun _ ↦ by positivity) _
    (fun g ↦ q5TypedSrc74_cases t g)).trans ?_
  rw [← q5_records_piece st.valid p row]
  push_cast
  exact le_rfl

public theorem q5_typed_src_weight_le {w : ℕ} {m : Mem w} (st : Static74 m ctx L) {C1 ε : ℝ}
    (C1pos : 0 ≤ C1) (p : Fin L.count) (t : ℕ) (row : Fin n → List (ℕ × ℕ)) :
    ∑ g ∈ q5PieceGroups L p, (q5TypedSrc74 ctx L t g).elim 0 (q5RecWeight C1 ε L row) ≤
      25 * (q5RecSlope C1 ε n * ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) +
        117 * ((L.piece p).card : ℝ)) := by
  have wpos : ∀ g, 0 ≤ q5RecWeight C1 ε L row g := fun g ↦ by
    unfold q5RecWeight
    have := q5RecSlope_nonneg (ε := ε) C1pos n
    positivity
  have hP : ((L.piece p).card : ℝ) = ∑ g ∈ q5PieceGroups L p, (L.groupSize g : ℝ) := by
    rw [q5_card_piece st.valid p]; push_cast; rfl
  have hR : ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) =
      ∑ g ∈ q5PieceGroups L p, ((L.groupRecords74 g row).length : ℝ) := by
    rw [← q5_records_piece st.valid p row]; push_cast; rfl
  have wsum : ∑ g ∈ q5PieceGroups L p, q5RecWeight C1 ε L row g =
      q5RecSlope C1 ε n * ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) +
        117 * ((L.piece p).card : ℝ) := by
    rw [hR, hP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  rw [← wsum]
  exact q5_typed_src_sum_le st.valid p _ wpos _ (fun g ↦ q5TypedSrc74_cases t g)

end charge

public theorem q5_ofNat_beq {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a == BitVec.ofNat w b) = decide (a = b) := by
  by_cases h : a = b
  · subst h
    simp
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

@[expose] public def q5KindTest74 (src d : ℕ) : Stmt :=
  .seq (subConstCell 153 src d) (.seq (addConstCell 158 193 1)
  (.seq (bumpCell 157 227 158 17) (.seq (bumpCell 157 157 153 1) (.seq (derefWordCell 157 16 156)
  (.seq (bumpCell 157 227 158 3) (.seq (bumpCell 157 157 156 1) (.seq (derefWordCell 157 16 156)
  (.seq (bumpCell 157 227 156 1) (.seq (derefWordCell 157 16 156) (.seq (addConstCell 156 156 1)
    (order74OpCells .eq 151 156 182)))))))))))

@[expose] public def q5Match74 : Stmt :=
  iteCell 154 (iteCell 150 (storeConstCell 0 151) (q5KindTest74 150 1)) (q5KindTest74 171 0)

section machine
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5KindTest74_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) {src d : ℕ} (srcLt : src < 256) (dLe : d ≤ 1) {g' : Fin L.G}
    (cs : Holds m src ((g' : ℕ) + d)) {t : ℕ} (tFits : t < 2 ^ w) (c182 : Holds m 182 t) :
    MemSpec (q5KindTest74 src d) m fun k m' ↦ ∃ h : L.groupStart g' < n,
      m' (BitVec.ofNat w 151) = some (comparisonWord w
        (decide (ctx.kind (L.member ⟨L.groupStart g', h⟩) + 1 = t))) ∧
      (∀ i, i < 2 ^ w → i ≠ 151 → i ≠ 153 → i ≠ 156 → i ≠ 157 → i ≠ 158 →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k = 104 := by
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  obtain ⟨cN, -, gN⟩ := st.sizes
  have gLt : (g' : ℕ) < n := g'.isLt.trans_le gN
  have pos := q5_groupSize_pos st.valid g'
  have fit := L.groupStart_add_groupSize_le g'
  have hlt : L.groupStart g' < n := by omega
  set u := L.member ⟨L.groupStart g', hlt⟩ with hu
  have uLt : (u : ℕ) < n := u.isLt
  have kl : ctx.kind u < 36 := by rw [st.kind_eq]; exact pointKind_lt _ _
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dn
  have d227 : Holds m 227 (3 * seg n) := by
    have := db .staticData; rw [bS] at this; exact this
  have rgs : Holds m (3 * seg n + 17 * (n + 1) + g' + 16) (L.groupStart g') := by
    have := st.grpStart g'
    rwa [bS, show 3 * seg n + stVec n 17 + (g' : ℕ) = 3 * seg n + 17 * (n + 1) + g' + 16 by
      unfold stVec; ring] at this
  have rmem : Holds m (3 * seg n + 3 * (n + 1) + L.groupStart g' + 16) u := by
    have := st.member ⟨L.groupStart g', hlt⟩
    rwa [bS, show 3 * seg n + stVec n 3 + L.groupStart g' =
      3 * seg n + 3 * (n + 1) + L.groupStart g' + 16 by unfold stVec; ring] at this
  have rkind : Holds m (3 * seg n + u + 16) (ctx.kind u) := by
    have := st.kind u
    rwa [bS, show 3 * seg n + stVec n 0 + (u : ℕ) = 3 * seg n + u + 16 by
      unfold stVec; ring] at this
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have big : 3 * seg n + 18 * (n + 1) + n + 16 < 4 * seg n := by nlinarith
  have kf : ctx.kind u + 1 < 2 ^ w := by omega
  unfold q5KindTest74
  mstep subConstCell_spec (a := (g' : ℕ) + d) (k := d) (dst := 153) cs
  mstep addConstCell_spec (a := n) (by cell_read)
  mstep bumpCell_spec (mult := 17) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 17 * (n + 1)) (b := g') (by cell_read)
    (by cell_read [Nat.add_sub_cancel])
  mstep derefWordCell_spec (off := 16) (p := 3 * seg n + 17 * (n + 1) + g') (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 3) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 3 * (n + 1)) (b := L.groupStart g')
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := 3 * seg n + 3 * (n + 1) + L.groupStart g')
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n) (b := u) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := 3 * seg n + u) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := ctx.kind u) (k := 1) (by cell_read)
  mlast order74OpCells_spec (op := .eq) (x := BitVec.ofNat w (ctx.kind u + 1))
    (y := BitVec.ofNat w t) (dst := 151) (by cell_read) (by cell_read) rfl
  refine ⟨hlt, ?_, fun i fi a b c d e ↦ by cell_read, by omega⟩
  rw [← q5_ofNat_beq kf tFits]
  cell_read

public theorem q5Match74_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) {g : Fin L.G} {o t : ℕ} (ho : o < 25) (tFits : t < 2 ^ w)
    (c154 : m (BitVec.ofNat w 154) =
      some (comparisonWord w (BitVec.ofNat w o == BitVec.ofNat w 12)))
    (c150 : Holds m 150 (L.groupNeighbour ctx.point g o)) (c171 : Holds m 171 g)
    (c182 : Holds m 182 t) :
    MemSpec q5Match74 m fun k m' ↦ ∃ b : Bool,
      m' (BitVec.ofNat w 151) = some (comparisonWord w b) ∧ (b = true ↔ Q5Serves74 ctx L g o t) ∧
      (∀ i, i < 2 ^ w → i ≠ 151 → i ≠ 153 → i ≠ 156 → i ≠ 157 → i ≠ 158 →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 115 := by
  have low := low_le_seg n
  have w2 : 256 < 2 ^ w := by nlinarith
  unfold q5Match74
  by_cases h12 : o = 12
  · subst h12
    have hw : (BitVec.ofNat w 12 == BitVec.ofNat w 12) = true := by simp
    rw [hw] at c154
    refine MemSpec.iteCell_nonzero (v := 1) (by simpa [comparisonWord] using c154)
      (one_ne_zero_word (by omega)) (MemSpec.mono (q5KindTest74_spec (d := 0) st fitW
        (by omega) (by omega) (by simpa using c171) tFits c182) ?_)
    rintro k m' ⟨hlt, c151, fr, rfl⟩
    refine ⟨_, c151, ?_, fr, by omega⟩
    rw [decide_eq_true_iff]
    constructor
    · intro hk
      exact ⟨g, by unfold q5Src; rw [ite_eq_left rfl], hlt, hk⟩
    · rintro ⟨g', hs, hlt', hk⟩
      unfold q5Src at hs
      rw [ite_eq_left rfl] at hs
      cases Option.some.inj hs
      exact hk
  · have hw : (BitVec.ofNat w o == BitVec.ofNat w 12) = false := by
      rw [q5_ofNat_beq (by omega) (by omega)]
      simp [h12]
    rw [hw] at c154
    refine MemSpec.iteCell_zero (by simpa [comparisonWord] using c154) ?_
    have hle := StaticData74.groupNeighbour_le (L := L) ctx.point g o
    obtain ⟨-, -, gN⟩ := st.sizes
    by_cases h0 : L.groupNeighbour ctx.point g o = 0
    · rw [h0] at c150
      refine MemSpec.iteCell_zero (by simpa using c150) ?_
      mlast storeConstCell_spec (k := 0) (dst := 151)
      refine ⟨false, ?_, ?_, fun i fi a b c d e ↦ by cell_read, by omega⟩
      · rw [cellUpdate_same]
        simp [comparisonWord]
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨g', hs, -⟩
        unfold q5Src at hs
        rw [ite_eq_right h12, dite_eq_left h0] at hs
        exact absurd hs (by simp)
    · set g' : Fin L.G := ⟨L.groupNeighbour ctx.point g o - 1, by omega⟩ with hg'
      have nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1 := by simp [hg']; omega
      have nz : BitVec.ofNat w (L.groupNeighbour ctx.point g o) ≠ 0 :=
        ofNat_word_ne_zero (by omega) (by omega)
      refine MemSpec.iteCell_nonzero c150 nz (MemSpec.mono (q5KindTest74_spec (d := 1) st fitW
        (by omega) le_rfl (by rw [← nbr]; exact c150) tFits c182) ?_)
      rintro k m' ⟨hlt, c151, fr, rfl⟩
      refine ⟨_, c151, ?_, fr, by omega⟩
      rw [decide_eq_true_iff]
      have src : q5Src L ctx.point g o = some g' := by
        unfold q5Src
        rw [ite_eq_right h12, dite_eq_right h0]
      constructor
      · intro hk
        exact ⟨g', src, hlt, hk⟩
      · rintro ⟨g'', hs, hlt', hk⟩
        rw [src] at hs
        cases Option.some.inj hs
        exact hk

end machine

#print axioms q5_first_member_grp
#print axioms q5Src_cell
#print axioms q5Src_eq_none
#print axioms Static74.kind_of_offsetCell
#print axioms Q5Serves74.offsetType
#print axioms Q5Serves74.of_src
#print axioms offsetType74_inj
#print axioms Q5Serves74.unique
#print axioms Q5Serves74.pieceTyped_empty
#print axioms q5TypedRow74_of_q5Row
#print axioms q5TypedRow74_nil
#print axioms q5Typed_row_of_selection
#print axioms q5Run74_rows_of_selection
#print axioms q5TypedSrc74_eq
#print axioms q5TypedSrc74_none
#print axioms q5TypedSrc74_cases
#print axioms q5_typed_src_sum_le
#print axioms q5_typed_src_records_le
#print axioms q5_typed_src_weight_le
#print axioms q5_ofNat_beq
#print axioms q5KindTest74_spec
#print axioms q5Match74_spec

end BaselineAudit
