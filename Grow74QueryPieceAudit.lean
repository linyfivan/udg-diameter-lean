module

public import Grow74QueryLoopAudit
public import Cache74ParamsAudit
public import Query74RouteLogicAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def q5PieceSetup : Stmt :=
  .seq (mulCells 158 193 193) (.seq (storeConstCell 1 157) (.seq (bumpCell 158 157 158 6)
  (.seq (clogCell 168 158) (.seq (addConstCell 158 193 1) (.seq (bumpCell 157 227 158 15)
  (.seq (bumpCell 157 157 173 1) (.seq (derefWordCell 157 16 171) (.seq (bumpCell 157 227 158 16)
  (.seq (bumpCell 157 157 173 1) (derefWordCell 157 16 172))))))))))

section setup
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5PieceSetup_spec {w : ℕ} {m : Mem w} (st : Static74 m ctx L)
    (fitW : 256 * seg n ≤ 2 ^ w) {p : Fin L.count} (c173 : Holds m 173 p) :
    MemSpec q5PieceSetup m fun k m' ↦
      Holds m' 168 (Nat.clog 2 (6 * n ^ 2 + 1)) ∧ Holds m' 171 (L.pieceGrpStart p) ∧
      Holds m' 172 (L.pieceGrpCount p) ∧
      (∀ i, i < 2 ^ w → i ≠ 157 → i ≠ 158 → i ≠ 168 → i ≠ 171 → i ≠ 172 →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      k = 4 * Nat.clog 2 (6 * n ^ 2 + 1) + 112 := by
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have d193 : Holds m 193 n := dn
  have d227 : Holds m 227 (3 * seg n) := by
    have := db .staticData; rw [bS] at this; exact this
  have r15 : Holds m (3 * seg n + 15 * (n + 1) + p + 16) (L.pieceGrpStart p) := by
    have := st.pGrpStart p
    rwa [bS, show 3 * seg n + stVec n 15 + (p : ℕ) = 3 * seg n + 15 * (n + 1) + p + 16 by
      unfold stVec; ring] at this
  have r16 : Holds m (3 * seg n + 16 * (n + 1) + p + 16) (L.pieceGrpCount p) := by
    have := st.pGrpCount p
    rwa [bS, show 3 * seg n + stVec n 16 + (p : ℕ) = 3 * seg n + 16 * (n + 1) + p + 16 by
      unfold stVec; ring] at this
  have nsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have big : 3 * seg n + 16 * (n + 1) + n + 16 < 4 * seg n := by nlinarith
  have sixFit : 1 + 6 * (n * n) < 2 ^ w := by nlinarith
  have w1 : 1 < w := by
    by_contra hw
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  have e6 : 1 + 6 * (n * n) = 6 * n ^ 2 + 1 := by ring
  unfold q5PieceSetup
  mstep mulCells_spec (a := n) (b := n) d193 d193
  mstep storeConstCell_spec (k := 1) (dst := 157)
  mstep bumpCell_spec (mult := 6) (a := 1) (b := n * n) (by cell_read) (by cell_read)
  mstep clogCell_spec (n := 1 + 6 * (n * n)) w1 (by omega) sixFit (by cell_read)
  mstep addConstCell_spec (a := n) (by cell_read)
  mstep bumpCell_spec (mult := 15) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 15 * (n + 1)) (b := p) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := 3 * seg n + 15 * (n + 1) + p) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 16) (a := 3 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := 3 * seg n + 16 * (n + 1)) (b := p) (by cell_read)
    (by cell_read)
  mlast derefWordCell_spec (off := 16) (p := 3 * seg n + 16 * (n + 1) + p) (by cell_read)
    (by cell_read)
  refine ⟨by rw [← e6]; q5_read, by q5_read, by q5_read, fun i fi a b c d e ↦ by cell_read, ?_⟩
  rw [← e6]
  omega

end setup

section groups
variable {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}

@[expose] public def q5PieceGroups (L : StaticData74 n) (p : Fin L.count) : Finset (Fin L.G) :=
  Finset.univ.filter fun g : Fin L.G ↦
    L.pieceGrpStart p ≤ g ∧ (g : ℕ) < L.pieceGrpStart p + L.pieceGrpCount p

public theorem mem_q5PieceGroups (h : L.Valid point Δ) (p : Fin L.count) (g : Fin L.G) :
    g ∈ q5PieceGroups L p ↔ ∀ v, L.grpOf v = g → L.pieceOf v = p := by
  simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (h.group_piece_forall_iff p g).symm

public theorem mem_q5PieceGroups' (h : L.Valid point Δ) (p : Fin L.count) (g : Fin L.G) :
    g ∈ q5PieceGroups L p ↔ ∃ v, L.grpOf v = g ∧ L.pieceOf v = p := by
  simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (h.group_piece_iff p g).symm

public theorem q5_sum_pieceGroups {β : Type*} [AddCommMonoid β] (h : L.Valid point Δ)
    (p : Fin L.count) (F : Fin L.G → β) :
    ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (if hx : L.pieceGrpStart p + x < L.G then F ⟨_, hx⟩ else 0) =
      ∑ g ∈ q5PieceGroups L p, F g := by
  have le := h.pieceGrp_le p
  refine Finset.sum_bij' (fun x hx ↦ ⟨L.pieceGrpStart p + x, by simp at hx; omega⟩)
    (fun g _ ↦ (g : ℕ) - L.pieceGrpStart p) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
    simp at hx
    omega
  · intro g hg
    simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp
    omega
  · intro x hx
    simp
  · intro g hg
    simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    ext
    simp
    omega
  · intro x hx
    simp at hx
    rw [dif_pos (by omega)]

public theorem q5PieceGroups_card (h : L.Valid point Δ) (p : Fin L.count) :
    (q5PieceGroups L p).card = L.pieceGrpCount p := by
  have le := h.pieceGrp_le p
  rw [Finset.card_eq_sum_ones, ← q5_sum_pieceGroups h p (fun _ ↦ 1)]
  rw [Finset.sum_congr rfl (g := fun _ ↦ 1) (fun x hx ↦ by
    simp at hx; rw [dif_pos (by omega)])]
  simp

public theorem q5_piece_filter (h : L.Valid point Δ) {p : Fin L.count} {g : Fin L.G}
    (hg : g ∈ q5PieceGroups L p) :
    (L.piece p).filter (fun v ↦ L.grpOf v = g) = Finset.univ.filter (fun v ↦ L.grpOf v = g) := by
  have all := (mem_q5PieceGroups h p g).mp hg
  ext v
  simp only [StaticData74.piece, Finset.filter_filter, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨-, e⟩; exact e
  · intro e; exact ⟨all v e, e⟩

public theorem q5_card_piece (h : L.Valid point Δ) (p : Fin L.count) :
    (L.piece p).card = ∑ g ∈ q5PieceGroups L p, L.groupSize g := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := L.grpOf) (t := q5PieceGroups L p) ?_]
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    unfold StaticData74.groupSize
    rw [q5_piece_filter h hg]
  · intro v hv
    exact (mem_q5PieceGroups' h p _).mpr ⟨v, rfl, (L.mem_piece).mp hv⟩

public theorem q5_groupRecords_length (h : L.Valid point Δ) (g : Fin L.G)
    (row : Fin n → List (ℕ × ℕ)) :
    (L.groupRecords74 g row).length =
      ∑ v ∈ Finset.univ.filter (fun v ↦ L.grpOf v = g), (row v).length := by
  have pre : ∀ d, (L.groupRecordsPrefix g row d).length =
      ∑ t ∈ Finset.range d, (L.groupRecordsAt g row t).length := by
    intro d
    induction d with
    | zero => simp [StaticData74.groupRecordsPrefix_zero]
    | succ d ih =>
      rw [L.groupRecordsPrefix_succ, List.length_append, ih, Finset.sum_range_succ]
  rw [← L.groupRecordsPrefix_size, pre]
  have fit := L.groupStart_add_groupSize_le g
  refine Finset.sum_bij' (fun t ht ↦ L.member ⟨L.groupStart g + t, by simp at ht; omega⟩)
    (fun v _ ↦ (L.member.symm v : ℕ) - L.groupStart g) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp at ht
    exact (h.member_grpOf_eq_iff g _).mpr ⟨by simp, by simp; omega⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := (h.member_grpOf_eq_iff g (L.member.symm v)).mp (by simpa using hv)
    simp
    omega
  · intro t ht
    simp
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := (h.member_grpOf_eq_iff g (L.member.symm v)).mp (by simpa using hv)
    apply L.member.symm.injective
    rw [Equiv.symm_apply_apply]
    ext
    simp
    omega
  · intro t ht
    simp at ht
    rw [L.groupRecordsAt_eq g row (by omega), List.length_map]

public theorem q5_records_piece (h : L.Valid point Δ) (p : Fin L.count)
    (row : Fin n → List (ℕ × ℕ)) :
    ∑ g ∈ q5PieceGroups L p, (L.groupRecords74 g row).length =
      ∑ v ∈ L.piece p, (row v).length := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := L.piece p) (t := q5PieceGroups L p)
    (g := L.grpOf) ?_]
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [q5_groupRecords_length h, q5_piece_filter h hg]
  · intro v hv
    exact (mem_q5PieceGroups' h p _).mpr ⟨v, rfl, (L.mem_piece).mp hv⟩

public theorem q5_count_of_canon (h : L.Valid point Δ) {p : Fin L.count}
    {row : Fin n → List (ℕ × ℕ)} {D : ℕ} (Dle : D ≤ n)
    (canon : ∀ v, L.pieceOf v = p → CanonicalRuns (row v) ∧ ∀ r ∈ row v, r.2 ≤ D)
    (g' : Fin L.G) (hp : ∀ v, L.grpOf v = g' → L.pieceOf v = p) :
    2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n := by
  have fit := L.groupStart_add_groupSize_le g'
  have each : ∀ t, t < L.groupSize g' → (L.groupRecordsAt g' row t).length ≤ (n + 1) / 2 := by
    intro t ht
    have pos : L.groupStart g' + t < n := by omega
    rw [L.groupRecordsAt_eq g' row pos, List.length_map]
    have hg := (h.member_grpOf_eq_iff g' ⟨_, pos⟩).mpr ⟨by simp, by simp; omega⟩
    obtain ⟨c, s⟩ := canon _ (hp _ hg)
    exact canonicalRuns_length_le c (fun r hr ↦ (s r hr).trans Dle)
  have pre : ∀ d, d ≤ L.groupSize g' →
      (L.groupRecordsPrefix g' row d).length ≤ d * ((n + 1) / 2) := by
    intro d
    induction d with
    | zero => intro; simp [StaticData74.groupRecordsPrefix_zero]
    | succ d ih =>
      intro hd
      rw [L.groupRecordsPrefix_succ, List.length_append, Nat.succ_mul]
      have := ih (by omega)
      have := each d (by omega)
      omega
  have hl := pre _ le_rfl
  rw [L.groupRecordsPrefix_size] at hl
  have h1 : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
  have h2 : L.groupSize g' * (2 * ((n + 1) / 2)) ≤ n * (n + 1) := Nat.mul_le_mul (by omega) h1
  have h3 : 2 * (L.groupSize g' * ((n + 1) / 2)) = L.groupSize g' * (2 * ((n + 1) / 2)) := by
    ring
  nlinarith

end groups

section source
variable {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}

@[expose] public noncomputable def q5Src (L : StaticData74 n) (point : Fin n → ℝ × ℝ)
    (g : Fin L.G) (o : ℕ) : Option (Fin L.G) :=
  if o = 12 then some g
  else if h : L.groupNeighbour point g o = 0 then none
  else some ⟨L.groupNeighbour point g o - 1, by
    have := StaticData74.groupNeighbour_le (L := L) point g o; omega⟩

public theorem gridOffsetCell_inj {c c' : ℤ × ℤ} {o : ℕ}
    (e : gridOffsetCell c o = gridOffsetCell c' o) : c = c' := by
  unfold gridOffsetCell at e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
  exact Prod.ext (by simp only at e1; omega) (by simp only at e2; omega)

public theorem q5Src_inj (h : L.Valid point Δ) {o : ℕ} {g1 g2 g' : Fin L.G}
    (h1 : q5Src L point g1 o = some g') (h2 : q5Src L point g2 o = some g') : g1 = g2 := by
  unfold q5Src at h1 h2
  by_cases h12 : o = 12
  · rw [if_pos h12] at h1 h2
    exact (Option.some.inj h1).trans (Option.some.inj h2).symm
  · rw [if_neg h12] at h1 h2
    by_cases z1 : L.groupNeighbour point g1 o = 0
    · rw [dif_pos z1] at h1; exact absurd h1 (by simp)
    by_cases z2 : L.groupNeighbour point g2 o = 0
    · rw [dif_pos z2] at h2; exact absurd h2 (by simp)
    rw [dif_neg z1] at h1
    rw [dif_neg z2] at h2
    have e1 := congrArg Fin.val (Option.some.inj h1)
    have e2 := congrArg Fin.val (Option.some.inj h2)
    simp only at e1 e2
    obtain ⟨s1, hs1⟩ := h.grp_surj g1
    obtain ⟨s2, hs2⟩ := h.grp_surj g2
    obtain ⟨v, hv⟩ := h.grp_surj g'
    have v1 : L.groupNeighbour point (L.grpOf s1) o = (g' : ℕ) + 1 := by rw [hs1]; omega
    have v2 : L.groupNeighbour point (L.grpOf s2) o = (g' : ℕ) + 1 := by rw [hs2]; omega
    obtain ⟨p1, c1⟩ := (h.mem_groupNeighbour_iff v1 v).mp hv
    obtain ⟨p2, c2⟩ := (h.mem_groupNeighbour_iff v2 v).mp hv
    rw [← hs1, ← hs2]
    exact (h.grp_spec s1 s2).mpr ⟨p1.symm.trans p2, gridOffsetCell_inj (c1.symm.trans c2)⟩

public theorem q5Src_mem (h : L.Valid point Δ) {p : Fin L.count} {o : ℕ} {g g' : Fin L.G}
    (hg : g ∈ q5PieceGroups L p) (hs : q5Src L point g o = some g') :
    g' ∈ q5PieceGroups L p := by
  have all := (mem_q5PieceGroups h p g).mp hg
  unfold q5Src at hs
  by_cases h12 : o = 12
  · rw [if_pos h12] at hs
    rw [← Option.some.inj hs]; exact hg
  · rw [if_neg h12] at hs
    by_cases z : L.groupNeighbour point g o = 0
    · rw [dif_pos z] at hs; exact absurd hs (by simp)
    rw [dif_neg z] at hs
    have e := congrArg Fin.val (Option.some.inj hs)
    simp only at e
    obtain ⟨s, hs'⟩ := h.grp_surj g
    have v1 : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1 := by rw [hs']; omega
    refine (mem_q5PieceGroups h p g').mpr fun v hv ↦ ?_
    rw [((h.mem_groupNeighbour_iff v1 v).mp hv).1]
    exact all s hs'

public theorem q5_sum_src_le (h : L.Valid point Δ) (p : Fin L.count) (o : ℕ)
    (f : Fin L.G → ℝ) (fpos : ∀ g, 0 ≤ f g) :
    ∑ g ∈ q5PieceGroups L p, (q5Src L point g o).elim 0 f ≤ ∑ g ∈ q5PieceGroups L p, f g := by
  classical
  have e : ∀ g ∈ q5PieceGroups L p, (q5Src L point g o).elim 0 f =
      ∑ g' ∈ q5PieceGroups L p, if q5Src L point g o = some g' then f g' else 0 := by
    intro g hg
    cases hs : q5Src L point g o with
    | none => simp
    | some g0 =>
      have mem := q5Src_mem h hg hs
      simp [mem]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_le_sum fun g' _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have card : ((q5PieceGroups L p).filter fun g ↦ q5Src L point g o = some g').card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦
      q5Src_inj h (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have card' : (((q5PieceGroups L p).filter fun g ↦ q5Src L point g o = some g').card : ℝ) ≤ 1 := by
    exact_mod_cast card
  nlinarith [fpos g']

public theorem q5_src_records_le (h : L.Valid point Δ) (p : Fin L.count)
    (row : Fin n → List (ℕ × ℕ)) :
    ∑ g ∈ q5PieceGroups L p, ∑ o ∈ Finset.range 25,
      (q5Src L point g o).elim 0 (fun g' ↦ ((L.groupRecords74 g' row).length : ℝ)) ≤
      25 * ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) := by
  rw [Finset.sum_comm, ← q5_records_piece h p row]
  push_cast
  calc _ ≤ ∑ o ∈ Finset.range 25, ∑ g ∈ q5PieceGroups L p,
          ((L.groupRecords74 g row).length : ℝ) :=
        Finset.sum_le_sum fun o _ ↦ q5_sum_src_le h p o _ fun _ ↦ by positivity
    _ = _ := by simp

public theorem q5_src_sizes_le (h : L.Valid point Δ) (p : Fin L.count) :
    ∑ g ∈ q5PieceGroups L p, ∑ o ∈ Finset.range 25,
      (q5Src L point g o).elim 0 (fun g' ↦ (L.groupSize g' : ℝ)) ≤
      25 * ((L.piece p).card : ℝ) := by
  rw [Finset.sum_comm, q5_card_piece h p]
  push_cast
  calc _ ≤ ∑ o ∈ Finset.range 25, ∑ g ∈ q5PieceGroups L p, (L.groupSize g : ℝ) :=
        Finset.sum_le_sum fun o _ ↦ q5_sum_src_le h p o _ fun _ ↦ by positivity
    _ = _ := by simp

@[expose] public noncomputable def q5RecSlope (C1 ε : ℝ) (n : ℕ) : ℝ :=
  C1 * (n : ℝ) ^ ε + 458 * (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) + 529

@[expose] public noncomputable def q5RecConst (C1 ε : ℝ) (n : ℕ) : ℝ :=
  C1 * (n : ℝ) ^ ε + 687 * (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) + 1095

@[expose] public noncomputable def q5RecWeight (C1 ε : ℝ) (L : StaticData74 n)
    (row : Fin n → List (ℕ × ℕ)) (g : Fin L.G) : ℝ :=
  q5RecSlope C1 ε n * (L.groupRecords74 g row).length + 117 * (L.groupSize g : ℝ)

public theorem q5RecTerm_eq (C1 ε : ℝ) (n N gs : ℕ) :
    q5RecTerm C1 ε n N gs = q5RecSlope C1 ε n * N + 117 * gs + q5RecConst C1 ε n := by
  unfold q5RecTerm q5RecSlope q5RecConst
  ring

public theorem q5RecSlope_nonneg {C1 ε : ℝ} (C1pos : 0 ≤ C1) (n : ℕ) : 0 ≤ q5RecSlope C1 ε n := by
  unfold q5RecSlope
  have : 0 ≤ C1 * (n : ℝ) ^ ε := by positivity
  positivity

public theorem q5SrcCost_le {C1 ε : ℝ} (C1pos : 0 ≤ C1) (row : Fin n → List (ℕ × ℕ))
    (g : Fin L.G) (o : ℕ) :
    q5SrcCost C1 ε L point row g o ≤
      q5RecConst C1 ε n + (q5Src L point g o).elim 0 (q5RecWeight C1 ε L row) := by
  have hc : 56 ≤ q5RecConst C1 ε n := by
    unfold q5RecConst
    have : 0 ≤ C1 * (n : ℝ) ^ ε := by positivity
    have : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by positivity
    linarith
  unfold q5SrcCost q5Src
  by_cases h12 : o = 12
  · rw [if_pos h12, if_pos h12]
    simp only [Option.elim_some]
    rw [q5RecTerm_eq]
    unfold q5RecWeight
    linarith
  · rw [if_neg h12, if_neg h12]
    by_cases z : L.groupNeighbour point g o = 0
    · rw [dif_pos z, dif_pos z]
      simp only [Option.elim_none]
      linarith
    · rw [dif_neg z, dif_neg z]
      simp only [Option.elim_some]
      rw [q5RecTerm_eq]
      unfold q5RecWeight
      linarith

public theorem q5_sum_srcCost_le (h : L.Valid point Δ) {C1 ε : ℝ} (C1pos : 0 ≤ C1)
    (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) (o : ℕ) :
    ∑ g ∈ q5PieceGroups L p, q5SrcCost C1 ε L point row g o ≤
      (L.pieceGrpCount p : ℝ) * q5RecConst C1 ε n +
        ∑ g ∈ q5PieceGroups L p, q5RecWeight C1 ε L row g := by
  have wpos : ∀ g, 0 ≤ q5RecWeight C1 ε L row g := fun g ↦ by
    unfold q5RecWeight
    have := q5RecSlope_nonneg (ε := ε) C1pos n
    positivity
  calc _ ≤ ∑ g ∈ q5PieceGroups L p,
          (q5RecConst C1 ε n + (q5Src L point g o).elim 0 (q5RecWeight C1 ε L row)) :=
        Finset.sum_le_sum fun g _ ↦ q5SrcCost_le C1pos row g o
    _ = (L.pieceGrpCount p : ℝ) * q5RecConst C1 ε n +
          ∑ g ∈ q5PieceGroups L p, (q5Src L point g o).elim 0 (q5RecWeight C1 ε L row) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, q5PieceGroups_card h p]
    _ ≤ _ := by have := q5_sum_src_le h p o _ wpos; linarith

end source

section groupCost
variable {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}

@[expose] public noncomputable def q5GroupCost (C1 ε : ℝ) (L : StaticData74 n)
    (point : Fin n → ℝ × ℝ) (row : Fin n → List (ℕ × ℕ)) (g : Fin L.G) : ℝ :=
  25 * (163 * (L.groupSize g : ℝ) + 117) +
    ∑ o ∈ Finset.range 25, q5SrcCost C1 ε L point row g o + 28

@[expose] public noncomputable def q5GroupCostAt (C1 ε : ℝ) (L : StaticData74 n)
    (point : Fin n → ℝ × ℝ) (row : Fin n → List (ℕ × ℕ)) (x : ℕ) : ℝ :=
  if hx : x < L.G then q5GroupCost C1 ε L point row ⟨x, hx⟩ else 0

@[expose] public def q5SizeAt (L : StaticData74 n) (x : ℕ) : ℕ :=
  if hx : x < L.G then L.groupSize ⟨x, hx⟩ else 0

@[expose] public def q5SizeSum (L : StaticData74 n) (p : Fin L.count) (j : ℕ) : ℕ :=
  ∑ x ∈ Finset.range j, q5SizeAt L (L.pieceGrpStart p + x)

public theorem q5SizeSum_total (h : L.Valid point Δ) (p : Fin L.count) :
    q5SizeSum L p (L.pieceGrpCount p) = (L.piece p).card := by
  unfold q5SizeSum q5SizeAt
  rw [q5_sum_pieceGroups h p L.groupSize, q5_card_piece h p]

public theorem q5_groupCost_sum_le (h : L.Valid point Δ) {C1 ε : ℝ} (C1pos : 0 ≤ C1)
    (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) :
    ∑ g ∈ q5PieceGroups L p, q5GroupCost C1 ε L point row g ≤
      25 * q5RecSlope C1 ε n * ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) +
        7000 * ((L.piece p).card : ℝ) +
        (L.pieceGrpCount p : ℝ) * (25 * q5RecConst C1 ε n + 2953) := by
  have hK := q5PieceGroups_card h p
  have hP : ((L.piece p).card : ℝ) = ∑ g ∈ q5PieceGroups L p, (L.groupSize g : ℝ) := by
    rw [q5_card_piece h p]; push_cast; rfl
  have hR : ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) =
      ∑ g ∈ q5PieceGroups L p, ((L.groupRecords74 g row).length : ℝ) := by
    rw [← q5_records_piece h p row]; push_cast; rfl
  have src : ∑ o ∈ Finset.range 25, ∑ g ∈ q5PieceGroups L p, q5SrcCost C1 ε L point row g o ≤
      25 * ((L.pieceGrpCount p : ℝ) * q5RecConst C1 ε n +
        ∑ g ∈ q5PieceGroups L p, q5RecWeight C1 ε L row g) := by
    calc _ ≤ ∑ o ∈ Finset.range 25, ((L.pieceGrpCount p : ℝ) * q5RecConst C1 ε n +
          ∑ g ∈ q5PieceGroups L p, q5RecWeight C1 ε L row g) :=
          Finset.sum_le_sum fun o _ ↦ q5_sum_srcCost_le h C1pos p row o
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have wsum : ∑ g ∈ q5PieceGroups L p, q5RecWeight C1 ε L row g =
      q5RecSlope C1 ε n * ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) +
        117 * ((L.piece p).card : ℝ) := by
    rw [hR, hP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  have split : ∑ g ∈ q5PieceGroups L p, q5GroupCost C1 ε L point row g =
      4075 * ∑ g ∈ q5PieceGroups L p, (L.groupSize g : ℝ) +
        2953 * ((q5PieceGroups L p).card : ℝ) +
        ∑ o ∈ Finset.range 25, ∑ g ∈ q5PieceGroups L p, q5SrcCost C1 ε L point row g o := by
    have a1 : ∑ g ∈ q5PieceGroups L p, (25 * (163 * (L.groupSize g : ℝ) + 117)) =
        4075 * ∑ g ∈ q5PieceGroups L p, (L.groupSize g : ℝ) +
          2925 * ((q5PieceGroups L p).card : ℝ) := by
      rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by push_cast; ring
    have a2 : ∑ _g ∈ q5PieceGroups L p, (28 : ℝ) = 28 * ((q5PieceGroups L p).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    unfold q5GroupCost
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, a1, a2,
      Finset.sum_comm (s := q5PieceGroups L p) (t := Finset.range 25)]
    ring
  rw [split, ← hP, hK]
  rw [wsum] at src
  nlinarith [src]

end groupCost

public theorem q5RunCost_eq (C ε : ℝ) (n : ℕ) (blk : List (List (ℕ × ℕ))) :
    q5RunCost C ε n blk =
      (C * (n : ℝ) ^ ε + 200) * ((((blk.map List.length).sum : ℕ) : ℝ) + blk.length) := by
  induction blk with
  | nil => simp [q5RunCost]
  | cons r rs ih =>
    have e : q5RunCost C ε n (r :: rs) = (C * (n : ℝ) ^ ε * ((r.length : ℝ) + 1) +
        200 * ((r.length : ℝ) + 1)) + q5RunCost C ε n rs := by
      simp [q5RunCost]
    rw [e, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    ring

@[expose] public def q5PieceBody : Stmt :=
  .seq q5GroupOffsets (.seq (addConstCell 171 171 1) (subConstCell 172 172 1))

@[expose] public def q5Piece : Stmt := .seq q5PieceSetup (whileCell 172 q5PieceBody)

section pieceLoop
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5GroupRows (ctx : Section74Context n) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (D : ℕ) (L : StaticData74 n)
    (g : Fin L.G) (rows : List (List (ℕ × ℕ))) : Prop :=
  ∃ blks : List (List (List (ℕ × ℕ))), blks.length = 25 ∧
    (∀ o (h : o < blks.length),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D)
        (q5Interior L g (L.groupSize g)) blks[o]) ∧
    rows = blks.flatten

@[expose] public def Q5PieceInv (C C1 ε : ℝ) (m1 : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)
    (row : Fin n → List (ℕ × ℕ)) (D bT kT : ℕ) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (rows0 : List (List (ℕ × ℕ))) (i : ℕ)
    (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  i ≤ L.pieceGrpCount p ∧ Holds m 172 i ∧
  Holds m 171 (L.pieceGrpStart p + (L.pieceGrpCount p - i)) ∧
  ∃ gb : List (List (List (ℕ × ℕ))), gb.length = L.pieceGrpCount p - i ∧
    (∀ x (h : x < gb.length) (g : Fin L.G), (g : ℕ) = L.pieceGrpStart p + x →
      Q5GroupRows ctx prev order ground D L g gb[x]) ∧
    RowListBuild74 m bT kT (rows0 ++ gb.flatten) ∧
    Holds m 165 (rows0.length + gb.flatten.length) ∧
    gb.flatten.length ≤ 25 * q5SizeSum L p (L.pieceGrpCount p - i) ∧
    (gb.flatten.map List.length).sum ≤ 25 * (q5SizeSum L p (L.pieceGrpCount p - i) * D) ∧
    Same 163 165 m1 m ∧ Same 168 169 m1 m ∧ Same 173 cstackBase m1 m ∧
    Same (regionBase n .input) (regionBase n .sort) m1 m ∧
    Same (regionBase n .views) (bT + rows0.length + 1) m1 m ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (gb.flatten.map List.length).sum))
      (regionBase n .query) m1 m ∧
    Same (segBase n 27) (2 ^ wordWidth 96 n) m1 m ∧
    (a : ℝ) ≤ q5RunCost C ε n gb.flatten +
      ∑ x ∈ Finset.range (L.pieceGrpCount p - i),
        q5GroupCostAt C1 ε L ctx.point row (L.pieceGrpStart p + x)

public theorem q5PieceStep_spec {C C1 ε : ℝ} (rep : Q3Contract C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m1 : Mem (wordWidth 96 n)}
    (st1 : Static74 m1 ctx L) (npos : 1 ≤ n) {p : Fin L.count}
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (canon : ∀ v, L.pieceOf v = p → CanonicalRuns (row v) ∧ ∀ r ∈ row v, r.2 ≤ D)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m1 bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (room : rows0.length + 25 * (L.piece p).card ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + 25 * ((L.piece p).card * D)) ≤
      regionBase n .query)
    (c173 : Holds m1 173 p) (c174 : Holds m1 174 bS) (c175 : Holds m1 175 D)
    (c163 : Holds m1 163 bT) (c164 : Holds m1 164 kT)
    (c168 : Holds m1 168 (Nat.clog 2 (6 * n ^ 2 + 1)))
    {i : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : Q5PieceInv C C1 ε m1 ctx L p row D bT kT prev order ground rows0 (i + 1) m a) :
    MemSpec q5PieceBody m fun k m' ↦
      Q5PieceInv C C1 ε m1 ctx L p row D bT kT prev order ground rows0 i m' (a + k + 4) := by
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
  have costAt : q5GroupCostAt C1 ε L ctx.point row (L.pieceGrpStart p + j) =
      q5GroupCost C1 ε L ctx.point row g := by
    unfold q5GroupCostAt; rw [dif_pos gLt, gEq]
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
  have roomG : (rows0 ++ gb.flatten).length + 25 * (q5Interior L g (L.groupSize g)).length ≤
      kT := by
    rw [List.length_append]; omega
  have roomQG : bT + kT + 1 + 3 * (runsBefore (rows0 ++ gb.flatten) (rows0 ++ gb.flatten).length +
      25 * ((q5Interior L g (L.groupSize g)).length * D)) ≤ regionBase n .query := by
    rw [rbEq]; omega
  have rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D :=
    fun v hv' r hr ↦ ⟨(canon v hv').1.1 r hr, (canon v hv').2 r hr⟩
  unfold q5PieceBody
  refine MemSpec.bind (q5GroupOffsets_spec rep Cpos C1pos lin st npos hp
    (rows0 := rows0 ++ gb.flatten) Dpos Dle rowsOk (q5_count_of_canon hv Dle canon) stored big
    (src.of_same (sV.mono srcLow (by omega))) srcLow srcBelow lst roomG roomQG
    (by rw [hgv]; exact c171) (rd _ _ c173 (by omega)) (rd _ _ c174 (by omega))
    (rd _ _ c175 (by omega)) (rd _ _ c163 (by omega)) (rd _ _ c164 (by omega))
    (by rw [List.length_append]; exact c165) (rd _ _ c168 (by omega))) ?_
  rintro k₁ m₂ ⟨blks, bl, typ, lst₂, c165₂, fl, fs, t1, t2, t3, tIn, tV, tQ, tB, cost⟩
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
  have hfl : (gb ++ [blks.flatten]).flatten = gb.flatten ++ blks.flatten := by simp
  have bTlow : 172 < bT := by omega
  refine ⟨by omega, by rw [hm₃]; q5_read [Nat.add_sub_cancel], ?_, gb ++ [blks.flatten], ?_,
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
      exact ⟨blks, bl, typ, rfl⟩
  · rw [hfl, ← List.append_assoc]
    exact lst₂.of_same (sm _ _ (Or.inl (by omega)))
  · rw [hfl, List.length_append, ← Nat.add_assoc]
    have h165 : Holds m₂ 165 ((rows0 ++ gb.flatten).length + blks.flatten.length) := c165₂
    rw [List.length_append] at h165
    exact h165.of_same (sm 165 166 (Or.inr (by omega))) (by omega) le_rfl (by omega)
  · rw [hfl, List.length_append, show L.pieceGrpCount p - i = j + 1 by omega, sumSucc]
    omega
  · rw [hfl, List.map_append, List.sum_append, show L.pieceGrpCount p - i = j + 1 by omega, a3]
    omega
  · intro c fc lc uc
    rw [hfl, List.map_append, List.sum_append] at lc
    rw [keep c fc (by omega) (by omega), tQ.read fc (by rw [rbEq]; omega) uc]
    exact sQ.read fc (by omega) uc
  · rw [hfl, q5RunCost_append, show L.pieceGrpCount p - i = j + 1 by omega,
      Finset.sum_range_succ, costAt]
    unfold q5GroupCost
    push_cast
    linarith

@[expose] public def Q5PieceOut (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) (D bT kT : ℕ) (prev : Fin n → Set (Fin n)) (order : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (rows0 : List (List (ℕ × ℕ))) (m m' : Mem (wordWidth 96 n))
    (gb : List (List (List (ℕ × ℕ)))) : Prop :=
  gb.length = L.pieceGrpCount p ∧
  (∀ x (h : x < gb.length) (g : Fin L.G), (g : ℕ) = L.pieceGrpStart p + x →
    Q5GroupRows ctx prev order ground D L g gb[x]) ∧
  RowListBuild74 m' bT kT (rows0 ++ gb.flatten) ∧
  Holds m' 165 (rows0.length + gb.flatten.length) ∧
  gb.flatten.length ≤ 25 * (L.piece p).card ∧
  (gb.flatten.map List.length).sum ≤ 25 * ((L.piece p).card * D) ∧
  Holds m' 168 (Nat.clog 2 (6 * n ^ 2 + 1)) ∧
  Same 163 165 m m' ∧ Same 173 cstackBase m m' ∧ Same 176 256 m m' ∧
  Same (regionBase n .input) (regionBase n .sort) m m' ∧
  Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
  Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (gb.flatten.map List.length).sum))
    (regionBase n .query) m m' ∧
  Same (segBase n 27) (2 ^ wordWidth 96 n) m m'

public theorem q5Piece_spec {C C1 ε : ℝ} (rep : Q3Contract C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {p : Fin L.count}
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (canon : ∀ v, L.pieceOf v = p → CanonicalRuns (row v) ∧ ∀ r ∈ row v, r.2 ≤ D)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + 25 * (L.piece p).card ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + 25 * ((L.piece p).card * D)) ≤
      regionBase n .query)
    (c173 : Holds m 173 p) (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length) :
    MemSpec q5Piece m fun k m' ↦ ∃ gb : List (List (List (ℕ × ℕ))),
      Q5PieceOut ctx L p D bT kT prev order ground rows0 m m' gb ∧
      (k : ℝ) ≤ q5RunCost C ε n gb.flatten +
        ∑ g ∈ q5PieceGroups L p, q5GroupCost C1 ε L ctx.point row g +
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
  unfold q5Piece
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
    (Q5PieceInv C C1 ε m₁ ctx L p row D bT kT prev order ground rows0) (by omega) ?_ ?_
    (N := L.pieceGrpCount p) (a := 0) ?_) ?_
  · rintro i m' a ⟨hi, c172', -⟩
    exact ⟨by omega, c172'⟩
  · intro i m' a hI
    exact q5PieceStep_spec rep Cpos C1pos lin st1 npos Dpos Dle canon stored big
      (src.of_same (sm _ _ (Or.inl (by omega)))) srcLow srcBelow room roomQ
      (rd _ _ c173 (by omega) (by omega)) (rd _ _ c174 (by omega) (by omega))
      (rd _ _ c175 (by omega) (by omega)) (rd _ _ c163 (by omega) (by omega))
      (rd _ _ c164 (by omega) (by omega)) c168 hI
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
    refine ⟨gb, ⟨gl, gtyp, lst, c165', flen, fsum, c168.of_same s2 (by omega) le_rfl (by omega),
      (sm 163 165 (Or.inr ⟨by omega, by omega⟩)).trans s1, s173,
      s173.mono (by omega) (by unfold cstackBase; omega), (sm _ _ (Or.inl (by omega))).trans sIn,
      (sm _ _ (Or.inl (by omega))).trans sV, (sm _ _ (Or.inl (by omega))).trans sQ,
      (sm _ _ (Or.inl (by omega))).trans sB⟩, ?_⟩
    have hs : ∑ x ∈ Finset.range (L.pieceGrpCount p),
        q5GroupCostAt C1 ε L ctx.point row (L.pieceGrpStart p + x) =
        ∑ g ∈ q5PieceGroups L p, q5GroupCost C1 ε L ctx.point row g := by
      unfold q5GroupCostAt
      exact q5_sum_pieceGroups hv p _
    rw [hs] at clk
    have e : (4 * Nat.clog 2 (6 * n ^ 2 + 1) + 112 + k : ℕ) =
        (4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115 : ℕ) + a' := by omega
    rw [e]
    push_cast
    linarith

public theorem q5Piece_spec_total {C C1 ε : ℝ} (rep : Q3Contract C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {p : Fin L.count}
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (canon : ∀ v, L.pieceOf v = p → CanonicalRuns (row v) ∧ ∀ r ∈ row v, r.2 ≤ D)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + 25 * (L.piece p).card ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + 25 * ((L.piece p).card * D)) ≤
      regionBase n .query)
    (c173 : Holds m 173 p) (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length) :
    MemSpec q5Piece m fun k m' ↦ ∃ gb : List (List (List (ℕ × ℕ))),
      Q5PieceOut ctx L p D bT kT prev order ground rows0 m m' gb ∧
      (k : ℝ) ≤ (C * (n : ℝ) ^ ε + 200) *
          ((((gb.flatten.map List.length).sum : ℕ) : ℝ) + gb.flatten.length) +
        25 * q5RecSlope C1 ε n * ((∑ v ∈ L.piece p, (row v).length : ℕ) : ℝ) +
        7000 * ((L.piece p).card : ℝ) +
        (L.pieceGrpCount p : ℝ) * (25 * q5RecConst C1 ε n + 2953) +
        ((4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115 : ℕ) : ℝ) := by
  refine MemSpec.mono (q5Piece_spec rep Cpos C1pos lin st npos Dpos Dle canon stored big src
    srcLow srcBelow list room roomQ c173 c174 c175 c163 c164 c165) ?_
  rintro k m' ⟨gb, out, cost⟩
  refine ⟨gb, out, ?_⟩
  have agg := q5_groupCost_sum_le st.valid (ε := ε) C1pos.le p row
  rw [q5RunCost_eq] at cost
  linarith

end pieceLoop

#print axioms q5PieceSetup_spec
#print axioms mem_q5PieceGroups
#print axioms mem_q5PieceGroups'
#print axioms q5_sum_pieceGroups
#print axioms q5PieceGroups_card
#print axioms q5_piece_filter
#print axioms q5_card_piece
#print axioms q5_groupRecords_length
#print axioms q5_records_piece
#print axioms q5_count_of_canon
#print axioms gridOffsetCell_inj
#print axioms q5Src_inj
#print axioms q5Src_mem
#print axioms q5_sum_src_le
#print axioms q5_src_records_le
#print axioms q5_src_sizes_le
#print axioms q5RecTerm_eq
#print axioms q5RecSlope_nonneg
#print axioms q5SrcCost_le
#print axioms q5_sum_srcCost_le
#print axioms q5SizeSum_total
#print axioms q5_groupCost_sum_le
#print axioms q5RunCost_eq
#print axioms q5PieceStep_spec
#print axioms q5Piece_spec
#print axioms q5Piece_spec_total

end BaselineAudit
