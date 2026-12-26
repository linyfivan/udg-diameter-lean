module

public import Grow74Step5TypedPieceAudit

namespace BeyondImp035Step5
open BaselineAudit UDG.Ram

@[expose] public def Grow74Step5TypedAnySpec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) :
    Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → i < ctx.σ → Static74 m ctx L →
    RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowS v) ∧
      ∀ x ∈ rowS v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p) (prev p v) (rowS v)) →
    PieceScratch74 ctx L p ord m →
    Holds m ctl74Piece p → Holds m ctl74Item (i + 1) →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec prog m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (Kof n) ctx L prev ord (i + 1) p (∑ v ∈ L.piece p, (rowS v).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + cg

public theorem grow74Step5TypedSpec_of_any {prog : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (h : Grow74Step5TypedAnySpec prog Kof cg) : Grow74Step5TypedSpec prog Kof cg := by
  intro n ctx L i p ord prev rowS m npos hi _hp st src canon stored scratch c178 c182 c175
  exact h ctx L i p ord prev rowS m npos hi st src canon stored scratch c178 c182 c175

public theorem grow74Step5TypedAny_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) :
    Grow74Step5TypedAnySpec q5TypedPiece74 (fun n ↦ queryConsts74 T C C1 ε n cU)
      q5TypedGlue74 := by
  intro n ctx L i p ord prev rowS m npos hi st src canon stored scratch c178 c182 c175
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
  have c178' : Holds m 178 p := c178
  have c182' : Holds m 182 (i + 1) := c182
  have c175' : Holds m 175 (pieceGround74 ctx L p).card := c175

  have srcCells : rowListCells (L.pieceRows74 p rowS) ≤ seg n := by
    have h := rowListCells_le_slot (n := n) (rows := L.pieceRows74 p rowS)
      (by rw [StaticData74.pieceRows74_length]; exact Pn) fun r hr ↦ by
        rcases q5_pieceRows_mem hv hr with rfl | ⟨v, hvp, rfl⟩
        · exact ⟨by simp [CanonicalRuns], by simp⟩
        · obtain ⟨c1, c2⟩ := canon v ((L.mem_piece).mpr hvp)
          exact ⟨c1, fun x hx ↦ (c2 x hx).trans Dn⟩
    nlinarith
  unfold q5TypedPiece74
  refine MemSpec.bind (q5TypedSetup74_spec st c178') ?_
  rintro k₁ m₁ ⟨d173, d174, d163, d164, d165, dhd, keep₁, rfl⟩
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
  refine MemSpec.bind (q5TypedLoop74_spec rep Cpos C1pos lin st₁ (by omega) tFits (rows0 := [])
    (prev := prev) (ord := ord) Dpos Dn canon' stored' le_rfl src₁ (by omega) (by omega) list₁
    (by simp) (by simp [runsBefore]; omega) d173 d174 (rd₁ _ _ c175' (by omega) (by omega)) d163
    d164 d165 (rd₁ _ _ c182' (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨gb, gl, gtyp, lst, c165₂, flen, fsum, s1, s3, sIn, sV, sQ, sB, cost₂⟩

  have ff : List.Forall₂ (List.Forall₂ (Q5TypedRowOk74 ctx L prev ord (i + 1) p
      (pieceGround74 ctx L p).card)) ((List.range (L.pieceGrpCount p)).map (q5GroupInt74 L p))
      gb := by
    refine List.forall₂_iff_get.mpr ⟨by simp [gl], fun x h₁ h₂ ↦ ?_⟩
    have hx : L.pieceGrpStart p + x < L.G := by
      have := hv.pieceGrp_le p; simp at h₁; omega
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    unfold q5GroupInt74
    rw [dif_pos hx]
    exact gtyp x h₂ ⟨_, hx⟩ rfl
  have fa := List.rel_flatten ff
  rw [q5_groupInts_eq hv p] at fa
  obtain ⟨out, hF, hout⟩ := q5_forall₂_fun [] (q5PieceInterior74_nodup p _) fa
  rw [hF] at lst c165₂ sQ cost₂ fsum
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_map] at lst c165₂
  have st₂ : Static74 m₂ ctx L := st₁.of_same (by omega)
    (s3.mono (by unfold low74Dir; omega) le_rfl) (sIn.mono (by omega) (by omega))
    (sIn.mono (by omega) (by omega))
  have fr₂ : FrameOn (q5W74 n) m₁ m₂ := by
    intro x fx nx
    unfold q5W74 at nx
    by_cases a1 : x < 256
    · exact s3.read fx (by omega) (by unfold cstackBase; omega)
    by_cases a2 : x < 7 * seg n
    · exact sIn.read fx (by omega) (by omega)
    by_cases a3 : x < 15 * seg n
    · exact sV.read fx (by omega) (by simp; omega)
    by_cases a4 : x < 23 * seg n
    · exact sQ.read fx (by simp only [List.length_nil, runsBefore_zero, Nat.zero_add]; omega)
        (by omega)
    · exact sB.read fx (by omega) fx
  have old : ∀ k ≤ (q5PieceInterior74 L p (L.piece p).card).length,
      Holds m₂ (slotBase74 n 2 + k)
        (runsBefore ((q5PieceInterior74 L p (L.piece p).card).map out) k) :=
    fun k hk ↦ lst.header (by simpa using hk)
  refine MemSpec.mono (q5HdrPass74_spec st₂ (bT := slotBase74 n 2) (by omega) (by omega)
    (d163.of_same s1 (by omega) le_rfl (by omega)) (d164.of_same s1 (by omega) (by omega) (by omega))
    c165₂ (d173.of_same s3 (by omega) le_rfl (by unfold cstackBase; omega)) old) ?_
  rintro k₃ m₃ ⟨hdr, fr₃, cost₃⟩
  have rl := q5_rows_rowList74 lst hdr (fr₃.same fun x l u h ↦ by beta_reduce at h; omega)
  have frAll : FrameOn (q5W74 n) m m₃ :=
    (fr₁.trans fr₂).trans (fr₃.mono fun x h ↦ by beta_reduce at h; unfold q5W74; omega)
  refine ⟨⟨61 + (k₂ + k₃) - q5TypedGlue74,
    ((q5PieceInterior74 L p (L.piece p).card).map out).length, out⟩, ⟨?_, ?_, ?_⟩, rl,
    q5W74_static st frAll, frAll.mono fun x h ↦ ?_, ?_⟩
  · exact q5_typed_cost74 st Cpos C1pos p (i + 1) rowS out cost₂ cost₃
  · show ((q5PieceInterior74 L p (L.piece p).card).map out).length ≤ 25 * (L.piece p).card
    have := q5PieceInterior74_length_le L p (L.piece p).card
    simp only [List.length_map]
    omega
  · intro s hs
    have hsI : s ∈ q5PieceInterior74 L p (L.piece p).card :=
      (mem_q5PieceInterior74 hv p s).mpr
        ⟨(L.mem_piece).mp (Finset.mem_sdiff.mp hs).1, (Finset.mem_sdiff.mp hs).2⟩
    obtain ⟨loc, -, can, stops⟩ := hout s hsI
    exact ⟨can, stops, loc⟩
  · unfold q5W74 at h
    beta_reduce
    unfold cstackBase
    rw [hSo, hV, hs2, bQ, h27]
    omega
  · show 61 + (k₂ + k₃) ≤ 61 + (k₂ + k₃) - q5TypedGlue74 + q5TypedGlue74
    unfold q5TypedGlue74
    omega

public theorem grow74Step5Typed_spec_of_any {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) :
    Grow74Step5TypedSpec q5TypedPiece74 (fun n ↦ queryConsts74 T C C1 ε n cU) q5TypedGlue74 :=
  grow74Step5TypedSpec_of_any (grow74Step5TypedAny_spec rep Cpos C1pos lin T cU)

section sel
variable {n : ℕ}

@[expose] public noncomputable def selected35 (ctx : Section74Context n) (L : StaticData74 n) :
    Finset (Fin L.count) :=
  open Classical in
  Finset.univ.filter fun p ↦ ((ctx.Δ ^ 2 ≤ (L.piece p).card ∨ ctx.Δ ≤ L.pieceBdCount p) ∧
    L.Retained ctx.graph ctx.Δ p)

public theorem mem_selected35 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count} :
    p ∈ selected35 ctx L ↔ (ctx.Δ ^ 2 ≤ (L.piece p).card ∨ ctx.Δ ≤ L.pieceBdCount p) ∧
      L.Retained ctx.graph ctx.Δ p := by
  classical
  unfold selected35
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

public theorem largePieces74_subset_selected35 (ctx : Section74Context n) (L : StaticData74 n) :
    largePieces74 ctx L ⊆ selected35 ctx L := by
  classical
  intro p hp
  unfold largePieces74 at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact mem_selected35.mpr ⟨Or.inl hp.1, hp.2⟩

public theorem pieceBdCount_le_B (L : StaticData74 n) (p : Fin L.count) :
    L.pieceBdCount p ≤ L.B := by
  unfold StaticData74.pieceBdCount
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L.B)) _

public theorem delta_le_of_selected35 {ctx : Section74Context n} {L : StaticData74 n}
    (hv : L.Valid ctx.point ctx.Δ) {p : Fin L.count} (hp : p ∈ selected35 ctx L) : ctx.Δ ≤ n := by
  rcases (mem_selected35.mp hp).1 with hl | hb
  · have hc : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
    rcases Nat.eq_zero_or_pos ctx.Δ with h | h
    · omega
    · nlinarith
  · exact hb.trans ((pieceBdCount_le_B L p).trans hv.B_le)

@[expose] public def Grow74Step5TypedSel35Spec (prog : Stmt) (Kof : ℕ → RoundConsts74) (cg : ℕ) :
    Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (i : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (prev : Fin L.count → Fin n → Set (Fin n))
    (rowS : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → i < ctx.σ → p ∈ selected35 ctx L → Static74 m ctx L →
    RowList74 m (slotBase74 n 1) (L.pieceRows74 p rowS) →
    (∀ v ∈ L.piece p, CanonicalRuns (rowS v) ∧
      ∀ x ∈ rowS v, x.2 ≤ (pieceGround74 ctx L p).card) →
    (∀ v ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p) (prev p v) (rowS v)) →
    PieceScratch74 ctx L p ord m →
    Holds m ctl74Piece p → Holds m ctl74Item (i + 1) →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec prog m fun k m' ↦ ∃ q : Q5Run74 n,
      q.Ok (Kof n) ctx L prev ord (i + 1) p (∑ v ∈ L.piece p, (rowS v).length) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
        (regionBase n .query ≤ a ∧ a < segBase n 27)) m m' ∧
      k ≤ q.cost + cg

public theorem grow74Step5TypedSel35Spec_of_any {prog : Stmt} {Kof : ℕ → RoundConsts74} {cg : ℕ}
    (h : Grow74Step5TypedAnySpec prog Kof cg) : Grow74Step5TypedSel35Spec prog Kof cg := by
  intro n ctx L i p ord prev rowS m npos hi _hp st src canon stored scratch c178 c182 c175
  exact h ctx L i p ord prev rowS m npos hi st src canon stored scratch c178 c182 c175

public theorem grow74Step5TypedSel35_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) (cU : ℕ) :
    Grow74Step5TypedSel35Spec q5TypedPiece74 (fun n ↦ queryConsts74 T C C1 ε n cU)
      q5TypedGlue74 :=
  grow74Step5TypedSel35Spec_of_any (grow74Step5TypedAny_spec rep Cpos C1pos lin T cU)

end sel

end BeyondImp035Step5

#print axioms BeyondImp035Step5.grow74Step5TypedSpec_of_any
#print axioms BeyondImp035Step5.grow74Step5TypedAny_spec
#print axioms BeyondImp035Step5.grow74Step5Typed_spec_of_any
#print axioms BeyondImp035Step5.mem_selected35
#print axioms BeyondImp035Step5.largePieces74_subset_selected35
#print axioms BeyondImp035Step5.pieceBdCount_le_B
#print axioms BeyondImp035Step5.delta_le_of_selected35
#print axioms BeyondImp035Step5.grow74Step5TypedSel35Spec_of_any
#print axioms BeyondImp035Step5.grow74Step5TypedSel35_spec
