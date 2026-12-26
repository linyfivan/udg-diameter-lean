module

public import Round74TypeAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

section statement
variable {n : ℕ}

@[expose] public noncomputable def pieceOutRow74 {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (conv : RoundConversion → ConvRun74 ctx L p) (v : Fin n) :
    List (ℕ × ℕ) :=
  if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ)) (.boundaryToCumulative ctx.σ)
    true v
  else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ) true v

@[expose] public def round74PiecePost (Kof : ℕ → RoundConsts74) (cU cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (c ans : ℕ) (m : Mem (wordWidth 96 n)) : ℕ → Mem (wordWidth 96 n) → Prop :=
  fun k m' ↦ ∃ (conv : RoundConversion → ConvRun74 ctx L p)
      (q : ℕ → Q5Run74 n) (unionCost : ℕ → Fin n → ℕ) (bdCost : Fin n → ℕ),
      (∀ step ∈ roundConversionList ctx.σ, step ≠ .previousToAuxiliary 1 →
        (conv step).Ok j (view74Draw ctx j raw) step) ∧
      conv (.previousToAuxiliary 1) = ConvRun74.empty ∧
      (∀ i ∈ List.range ctx.σ, (q i).Ok (Kof n) ctx L
        (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
        (viewOrder74 ctx j raw (.search (i + 1))) (i + 1) p
        (∑ v ∈ L.piece p, (convOut74 (conv (.oldToSearch (i + 1))) (.oldToSearch (i + 1))
          true v).length)) ∧
      (∀ i ∈ List.range ctx.σ, ∀ v ∈ L.piece p \ L.bd, unionCost i v ≤ cU *
        ((convOut74 (conv (.previousToAuxiliary (i + 1))) (.previousToAuxiliary (i + 1))
          true v).length +
        (convOut74 (conv (.typedToAuxiliary (i + 1))) (.typedToAuxiliary (i + 1))
          true v).length + 1)) ∧
      (∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
        76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
        220 * (convOut74 (conv (.oldToBoundary ctx.σ)) (.oldToBoundary ctx.σ) true s).length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 510) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + (p : ℕ)) c ∧
      RowList74 m' (regionBase n (bank74 (j + 1)) + c) (L.pieceRows74 p fun v ↦
        if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
          (.boundaryToCumulative ctx.σ) true v
        else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
          true v) ∧
      (∀ v ∈ L.piece p,
        LocalRuns (viewOrder74 ctx j raw (.cumulative ctx.σ)) (pieceGround74 ctx L p)
          (clipRow74 ctx L j p (.cumulative ctx.σ) v)
          (if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
            (.boundaryToCumulative ctx.σ) true v
          else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v)) ∧
      (∀ v ∈ L.piece p,
        CanonicalRuns (if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
            (.boundaryToCumulative ctx.σ) true v
          else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v) ∧
        ∀ x ∈ (if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
            (.boundaryToCumulative ctx.σ) true v
          else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v), x.2 ≤ (pieceGround74 ctx L p).card) ∧
      Holds m' ctl74NextCur (c + rowListCells (L.pieceRows74 p fun v ↦
        if v ∈ L.bd then convOut74 (conv (.boundaryToCumulative ctx.σ))
          (.boundaryToCumulative ctx.σ) true v
        else convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
          true v)) ∧
      Holds m' dir74Ans (max ans (pieceReadout74 ctx L j p)) ∧
      Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
      FrameOn (fun a ↦ a < 176 ∨ a = ctl74Item ∨ a = ctl74ItemLeft ∨ a = ctl74NextCur ∨
        (ctl74ConvStep ≤ a ∧ a ≤ ctl74ConvClass) ∨ a = dir74Ans ∨ (cstackBase ≤ a ∧ a < seg n) ∨
        (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨
        a = regionBase n (bank74 (j + 1)) + (p : ℕ) ∨
        (regionBase n (bank74 (j + 1)) + c ≤ a ∧ a < regionBase n (bank74 (j + 1)) + seg n)) m m' ∧
      k ≤ ((roundConversionList ctx.σ).map fun step ↦ (conv step).cost).sum +
        ((List.range ctx.σ).map fun i ↦ (q i).cost + ∑ v ∈ L.piece p \ L.bd, unionCost i v).sum +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p,
          ((convOut74 (conv (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ)
            true v).length +
          (convOut74 (conv (.boundaryToCumulative ctx.σ)) (.boundaryToCumulative ctx.σ)
            true v).length))

@[expose] public def Round74PiecePre (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) :
    Prop :=
  0 < n ∧ p ∈ largePieces74 ctx L ∧ Static74 m ctx L ∧ ViewsReady74 ctx j raw m ∧
    ViewFacts74 ctx j raw ∧
    regionBase n (bank74 j) + bankTable74 n ≤ Sb ∧
    Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n ∧
    RowList74 m Sb (L.pieceRows74 p prow) ∧
    (∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
      (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (prow v)) ∧
    bankTable74 n ≤ c ∧
    c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n ∧
    Holds m ctl74Piece p ∧ Holds m ctl74PieceBase Sb ∧ Holds m ctl74NextCur c ∧
    Holds m dir74Ans ans

public theorem round74PieceSpec_iff (prog : Stmt) (Kof : ℕ → RoundConsts74) (cU cg : ℕ) :
    Round74PieceSpec prog Kof cU cg ↔
      ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
        (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
        (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
        0 < n → p ∈ largePieces74 ctx L → Static74 m ctx L → ViewsReady74 ctx j raw m →
        ViewFacts74 ctx j raw →
        regionBase n (bank74 j) + bankTable74 n ≤ Sb →
        Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n →
        RowList74 m Sb (L.pieceRows74 p prow) →
        (∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
          (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
          LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
            (clipRow74 ctx L j p .previousFull v) (prow v)) →
        bankTable74 n ≤ c →
        c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n →
        Holds m ctl74Piece p → Holds m ctl74PieceBase Sb → Holds m ctl74NextCur c →
        Holds m dir74Ans ans →
        MemSpec prog m (round74PiecePost Kof cU cg ctx L raw j p c ans m) :=
  Iff.rfl

@[expose] public def Round74PieceSpecAt (prog : Stmt) (Kof : ℕ → RoundConsts74) (cU cg : ℕ) :
    Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    Holds m ctl74Round j → ans < 2 ^ wordWidth 96 n →
    Round74PiecePre ctx L raw j p Sb c ans prow m →
    MemSpec prog m (round74PiecePost Kof cU cg ctx L raw j p c ans m)

public theorem Round74PieceSpecAt.spec {prog : Stmt} {Kof : ℕ → RoundConsts74} {cU cg : ℕ}
    (h : Round74PieceSpecAt prog Kof cU cg)
    (pre : ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
      (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
      (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
      Round74PiecePre ctx L raw j p Sb c ans prow m →
        Holds m ctl74Round j ∧ ans < 2 ^ wordWidth 96 n) :
    Round74PieceSpec prog Kof cU cg := by
  rw [round74PieceSpec_iff]
  intro n ctx L raw j p Sb c ans prow m h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  have P : Round74PiecePre ctx L raw j p Sb c ans prow m :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  obtain ⟨jc, ha⟩ := pre ctx L raw j p Sb c ans prow m P
  exact h ctx L raw j p Sb c ans prow m jc ha P

end statement

#print axioms round74PieceSpec_iff
#print axioms Round74PieceSpecAt.spec

section logic
variable {n : ℕ}

public theorem clipRow74_cum_bd (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (s : Fin n) :
    clipRow74 ctx L j p (.cumulative ctx.σ) s =
      pieceBoundary ctx.graph (ctx.radius j) ↑(pieceGround74 ctx L p)
        (fun v ↦ clipRow74 ctx L j p .previousFull v) s := by
  unfold clipRow74 pieceBoundary
  rw [roundBallRow_allTypes ctx.graph ctx.kind ctx.cover (radius74_pos ctx j)]
  simp only [roundBallRow]
  rw [signedBall_boundary_insert]

public theorem clipRow74_step13 (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (s : Fin n) (ord : Fin n ≃ Fin n) {as : List (ℕ × ℕ)}
    (posA : ∀ x ∈ as, x.1 < x.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (old : LocalRuns ord (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) as) :
    LocalRuns ord (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) s)
        (bdInsertRow as ctx.graph (ctx.radius j) s ord (pieceGround74 ctx L p)) ∧
      CanonicalRuns (bdInsertRow as ctx.graph (ctx.radius j) s ord (pieceGround74 ctx L p)) := by
  obtain ⟨posB, sortB, cover, -⟩ := bdInsert_unitRuns (layerPositions ctx.graph (ctx.radius j)
    s ord (pieceGround74 ctx L p))
  obtain ⟨rep, can, -⟩ := pieceBoundary_localRuns ctx.graph (ctx.radius j) ord
    (pieceGround74 ctx L p) (fun v ↦ clipRow74 ctx L j p .previousFull v) s posA sortA posB sortB
    old cover
  rw [clipRow74_cum_bd]
  exact ⟨rep, can⟩

public theorem canonicalRuns_sorted {as : List (ℕ × ℕ)} (h : CanonicalRuns as) :
    as.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
  h.2.imp_of_mem fun {a b} ha _ hab ↦ by have := h.1 a ha; omega

public theorem bdInsertRow_stop_le {as : List (ℕ × ℕ)} (G : SimpleGraph (Fin n)) (r : ℤ)
    (s : Fin n) (ord : Fin n ≃ Fin n) (ground : Finset (Fin n)) (hA : CanonicalRuns as)
    (stopA : ∀ x ∈ as, x.2 ≤ ground.card) :
    ∀ x ∈ bdInsertRow as G r s ord ground, x.2 ≤ ground.card := by
  obtain ⟨posB, sortB, cover, -⟩ := bdInsert_unitRuns (layerPositions G r s ord ground)
  obtain ⟨pos, -, cov, -⟩ := unionRuns_correct hA.1 posB (canonicalRuns_sorted hA) sortB
  unfold bdInsertRow
  intro x hx
  have px := pos x hx
  have mem : x.2 - 1 ∈ runSet (unionRuns as (unitRuns (layerPositions G r s ord ground).sort)) :=
    ⟨x, hx, by omega, by omega⟩
  rw [cov] at mem
  rcases mem with ⟨y, hy, -, h2⟩ | h
  · have := stopA y hy
    omega
  · rw [cover] at h
    have := layerPositions_lt G r s ord ground (Finset.mem_coe.mp h)
    omega

end logic

end BaselineAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

section readout
variable {n : ℕ}

public theorem localRank_surj74 (ord : Fin n ≃ Fin n) (ground : Finset (Fin n)) {k : ℕ}
    (hk : k < ground.card) : ∃ x ∈ ground, localRank ord ground x = k := by
  classical
  have sub : ground.image (localRank ord ground) ⊆ Finset.range ground.card := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (localRank_lt_card ord ground hx)
  have card : (ground.image (localRank ord ground)).card = ground.card :=
    Finset.card_image_of_injOn (localRank_injOn ord ground)
  have eq : ground.image (localRank ord ground) = Finset.range ground.card :=
    Finset.eq_of_subset_of_card_le sub (by rw [card, Finset.card_range])
  have : k ∈ ground.image (localRank ord ground) := by rw [eq]; exact Finset.mem_range.mpr hk
  obtain ⟨x, hx, e⟩ := Finset.mem_image.mp this
  exact ⟨x, hx, e⟩

public theorem canonical_full74 {runs : List (ℕ × ℕ)} {R : ℕ} (hc : CanonicalRuns runs)
    (hs : ∀ x ∈ runs, x.2 ≤ R) (hR : 0 < R) (cov : ∀ k < R, k ∈ runSet runs) :
    runs = [(0, R)] := by
  cases runs with
  | nil =>
    obtain ⟨r, hr, -⟩ := cov 0 hR
    simp at hr
  | cons a rest =>
    have pw : ∀ b ∈ rest, a.2 < b.1 := (List.pairwise_cons.mp hc.2).1
    have pa := hc.1 a (by simp)
    have sa := hs a (by simp)
    have a1 : a.1 = 0 := by
      obtain ⟨r, hr, h1, h2⟩ := cov 0 hR
      rcases List.mem_cons.mp hr with rfl | hr'
      · omega
      · have := pw r hr'
        omega
    have a2 : a.2 = R := by
      by_contra hne
      obtain ⟨r, hr, h1, h2⟩ := cov a.2 (by omega)
      rcases List.mem_cons.mp hr with rfl | hr'
      · omega
      · have := pw r hr'
        omega
    cases rest with
    | nil => rw [← a1, ← a2]
    | cons b rest' =>
      have := pw b (by simp)
      have := hc.1 b (by simp)
      have := hs b (by simp)
      omega

public theorem notFull74_iff {ord : Fin n ≃ Fin n} {ground : Finset (Fin n)} {X : Set (Fin n)}
    {runs : List (ℕ × ℕ)} (lr : LocalRuns ord ground X runs) (hc : CanonicalRuns runs)
    (hs : ∀ x ∈ runs, x.2 ≤ ground.card) :
    X ≠ ↑ground ↔ (ground.card ≠ 0 ∧ runs ≠ [(0, ground.card)]) := by
  unfold LocalRuns at lr
  constructor
  · intro hne
    refine ⟨fun h0 ↦ hne ?_, fun hr ↦ hne ?_⟩
    · rw [Finset.card_eq_zero.mp h0] at lr ⊢
      rw [lr]
      simp
    · rw [lr, hr]
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, runSet,
        List.mem_singleton, Set.mem_ofPred_eq, exists_eq_left]
      constructor
      · exact fun h ↦ h.1
      · exact fun h ↦ ⟨h, Nat.zero_le _, localRank_lt_card ord ground h⟩
  · rintro ⟨h0, hr⟩ heq
    apply hr
    refine canonical_full74 hc hs (Nat.pos_of_ne_zero h0) fun k hk ↦ ?_
    obtain ⟨x, hx, rfl⟩ := localRank_surj74 ord ground hk
    have : x ∈ X := by rw [heq]; exact hx
    rw [lr] at this
    exact this.2

public theorem notFull74_machine {runs : List (ℕ × ℕ)} {R : ℕ} (hc : CanonicalRuns runs)
    (hs : ∀ x ∈ runs, x.2 ≤ R) :
    (R ≠ 0 ∧ runs ≠ [(0, R)]) ↔
      (match runs with
        | [] => R ≠ 0
        | a :: _ => ¬ (runs.length ≤ 1 ∧ a.1 ≤ 0 ∧ R ≤ a.2)) := by
  cases runs with
  | nil => simp
  | cons a rest =>
    have pa := hc.1 a (by simp)
    have sa := hs a (by simp)
    simp only [List.length_cons]
    constructor
    · rintro ⟨-, hr⟩ ⟨h1, h2, h3⟩
      apply hr
      have : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this]
      congr 1
      exact Prod.ext (by omega) (by simp; omega)
    · intro h
      refine ⟨by omega, fun hr ↦ h ?_⟩
      have e := List.cons.inj hr
      rw [e.1, e.2]
      simp

end readout

#print axioms localRank_surj74
#print axioms canonical_full74
#print axioms notFull74_iff
#print axioms notFull74_machine

@[expose] public def pcConvSet (s v1 v2 srcCell dstCell code : ℕ) : Stmt :=
  .seq (storeConstCell s 185) (.seq (storeConstCell v1 186) (.seq (storeConstCell v2 187)
  (.seq (copyWordCell srcCell 188) (.seq (copyWordCell dstCell 189) (storeConstCell code 190)))))

@[expose] public def pcInit : Stmt :=
  .seq (addConstCell 157 193 1) (.seq (bumpCell 158 227 157 8) (.seq (bumpCell 158 158 178 1)
  (.seq (derefWordCell 158 16 150) (.seq (copyWordCell 150 133) (.seq (copyWordCell 241 132)
  (.seq (rowListInit 128) (.seq (storeConstCell 140 135) (.seq (storeConstCell 0 136)
    (whileCell 150 (.seq (rowListAppend 128) (subConstCell 150 150 1)))))))))))

@[expose] public def pcTypes (typeProg : Stmt) : Stmt :=
  .seq (storeConstCell 1 182) (.seq (storeConstCell 36 183)
    (whileCell 183 (.seq typeProg (.seq (addConstCell 182 182 1) (subConstCell 183 183 1)))))

@[expose] public def pcOTB (convProg : Stmt) : Stmt := .seq (pcConvSet 0 0 2 181 238 2) convProg

@[expose] public def pcBTC (convProg : Stmt) : Stmt := .seq (pcConvSet 1 2 144 239 246 2) convProg

@[expose] public def s13Setup : Stmt :=
  .seq (addConstCell 157 193 1) (.seq (bumpCell 158 227 157 7) (.seq (bumpCell 158 158 178 1)
  (.seq (derefWordCell 158 16 152) (.seq (copyWordCell 152 151) (.seq (bumpCell 158 158 157 1)
  (.seq (derefWordCell 158 16 150) (.seq (copyWordCell 150 166) (.seq (copyWordCell 150 169)
  (.seq (copyWordCell 176 161) (.seq (copyWordCell 235 162) (.seq (bumpCell 163 162 193 4)
  (.seq (addConstCell 163 163 2) (.seq (copyWordCell 236 164) (.seq (copyWordCell 238 165)
  (.seq (copyWordCell 239 168) (.seq (copyWordCell 168 132) (copyWordCell 150 133)))))))))))))))))

@[expose] public def pcPrologue : Stmt :=
  .seq (addConstCell 157 193 1) (.seq (bumpCell 158 227 157 3) (.seq (bumpCell 158 158 151 1)
  (.seq (derefWordCell 158 16 160) (.seq (bumpCell 158 227 157 2) (.seq (bumpCell 158 158 160 1)
  (.seq (derefWordCell 158 16 154) (subCells 155 151 152)))))))

@[expose] public def s13Interior : Stmt :=
  .seq (copyWordCell 168 132) (.seq (copyWordCell 169 133) (.seq (copyWordCell 155 134)
  (.seq (storeConstCell 140 135) (.seq (storeConstCell 0 136) (rowListAppend 128)))))

@[expose] public def s13Boundary : Stmt :=
  .seq (copyWordCell 155 167) (.seq (copyWordCell 155 170) boundary74Insert)

@[expose] public def s13Body : Stmt :=
  .seq pcPrologue (.seq (iteCell 154 s13Interior s13Boundary)
    (.seq (addConstCell 151 151 1) (subConstCell 150 150 1)))

@[expose] public def pcStep13 : Stmt :=
  .seq s13Setup (.seq (rowListInit 128) (whileCell 150 s13Body))

@[expose] public def mgBank : Stmt :=
  .seq (halveCell 154 176) (.seq (order74OpCells .add 155 154 154) (.seq (subCells 156 176 155)
  (.seq (iteCell 156 (copyWordCell 234 157) (copyWordCell 233 157))
  (.seq (order74OpCells .add 156 157 180) (.seq (order74OpCells .add 158 157 178)
    (storeWordDeref 180 158 0))))))

@[expose] public def mgSetup : Stmt :=
  .seq (addConstCell 157 193 1) (.seq (bumpCell 158 227 157 7) (.seq (bumpCell 158 158 178 1)
  (.seq (derefWordCell 158 16 152) (.seq (copyWordCell 152 151) (.seq (bumpCell 158 158 157 1)
  (.seq (derefWordCell 158 16 150) (.seq (copyWordCell 150 153) (.seq (storeConstCell 0 159)
  (.seq (copyWordCell 156 132) (copyWordCell 150 133))))))))))

@[expose] public def mgCheck : Stmt :=
  iteCell 136 (iteCell 175 skipStmt (storeConstCell 1 159))
    (.seq (storeConstCell 1 145) (.seq (storeConstCell 0 146)
    (.seq (order74OpCells .le 147 136 145) (.seq (derefWordCell 135 0 148)
    (.seq (order74OpCells .le 148 148 146) (.seq (order74OpCells .mul 147 147 148)
    (.seq (derefWordCell 135 1 148) (.seq (order74OpCells .le 148 175 148)
    (.seq (order74OpCells .mul 147 147 148)
      (iteCell 147 (storeConstCell 1 159) skipStmt))))))))))

@[expose] public def mgBody : Stmt :=
  .seq pcPrologue (.seq (iteCell 154 (copyWordCell 241 132) (copyWordCell 246 132))
  (.seq (copyWordCell 153 133) (.seq (copyWordCell 155 134) (.seq (copyWordCell 236 135)
  (.seq (rowListRead 128) (.seq mgCheck (.seq (copyWordCell 156 132) (.seq (copyWordCell 153 133)
  (.seq (copyWordCell 155 134) (.seq (rowListAppend 128)
    (.seq (addConstCell 151 151 1) (subConstCell 150 150 1))))))))))))

@[expose] public def pcMerge : Stmt :=
  .seq mgBank (.seq mgSetup (.seq (rowListInit 128) (whileCell 150 mgBody)))

@[expose] public def pcAns : Stmt :=
  .seq (order74OpCells .add 157 202 176) (.seq (addConstCell 157 157 2)
  (.seq (order74OpCells .le 158 157 208) (iteCell 158 (copyWordCell 157 208) skipStmt)))

@[expose] public def pcFinish : Stmt :=
  .seq (order74OpCells .add 157 156 153) (.seq (derefWordCell 157 0 158)
  (.seq (bumpCell 157 180 153 1) (.seq (addConstCell 157 157 1) (.seq (bumpCell 180 157 158 3)
    (iteCell 159 skipStmt pcAns)))))

@[expose] public def round74PieceOf (typeProg convProg : Stmt) : Stmt :=
  .seq pcInit (.seq (pcTypes typeProg) (.seq (pcOTB convProg) (.seq pcStep13
    (.seq (pcBTC convProg) (.seq pcMerge pcFinish)))))

@[expose] public def round74Piece : Stmt := round74PieceOf round74Type round74Conv

section glue
variable {w : ℕ}

private theorem pc_frame_of {c C lo hi : ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (k : Keeps c lo hi m m') (s : Same 0 C m m')
    (hW : ∀ i, (C ≤ i ∧ i < c) ∨ (lo ≤ i ∧ i < hi) → W i) : FrameOn W m m' := by
  intro i fi wi
  by_cases h1 : i < C
  · exact s.read fi (Nat.zero_le _) h1
  · refine k.read fi ?_ ?_
    · by_contra h2
      exact wi (hW i (Or.inl ⟨by omega, by omega⟩))
    · by_contra h2
      exact wi (hW i (Or.inr ⟨by omega, by omega⟩))

private theorem pc_hold {a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

public theorem pcConvSet_spec {m : Mem w} {s v1 v2 srcCell dstCell code S D : ℕ}
    (big : 256 < 2 ^ w) (hsc : srcCell < 185 ∨ (190 < srcCell ∧ srcCell < 256))
    (hdc : dstCell < 185 ∨ (190 < dstCell ∧ dstCell < 256))
    (cS : Holds m srcCell S) (cD : Holds m dstCell D)
    (small : s < 256 ∧ v1 < 256 ∧ v2 < 256 ∧ code < 256) :
    MemSpec (pcConvSet s v1 v2 srcCell dstCell code) m fun k m' ↦
      Holds m' 185 s ∧ Holds m' 186 v1 ∧ Holds m' 187 v2 ∧ Holds m' 188 S ∧ Holds m' 189 D ∧
      Holds m' 190 code ∧ FrameOn (fun a ↦ 185 ≤ a ∧ a ≤ 190) m m' ∧ k = 20 := by
  obtain ⟨k1, k2, k3, k4⟩ := small
  have s1 : srcCell ≠ 185 ∧ srcCell ≠ 186 ∧ srcCell ≠ 187 ∧ srcCell < 256 := by omega
  have d1 : dstCell ≠ 185 ∧ dstCell ≠ 186 ∧ dstCell ≠ 187 ∧ dstCell ≠ 188 ∧ dstCell < 256 := by
    omega
  obtain ⟨s185, s186, s187, sLt⟩ := s1
  obtain ⟨d185, d186, d187, d188, dLt⟩ := d1
  unfold pcConvSet
  mstep storeConstCell_spec (k := s) (dst := 185)
  mstep storeConstCell_spec (k := v1) (dst := 186)
  mstep storeConstCell_spec (k := v2) (dst := 187)
  mstep copyWordCell_spec (src := srcCell) (dst := 188) (by cell_read)
  mstep copyWordCell_spec (src := dstCell) (dst := 189) (by cell_read)
  mlast storeConstCell_spec (k := code) (dst := 190)
  exact ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by vr_frame, rfl⟩

public theorem pcPrologue_spec {m : Mem w} {n S pos ps v bdv : ℕ}
    (big : 256 ≤ S) (fit : S + 4 * (n + 1) + 16 < 2 ^ w) (hpos : pos < n) (hv : v < n)
    (hps : ps ≤ pos)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cpos : Holds m 151 pos) (cps : Holds m 152 ps)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v) (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv) :
    MemSpec pcPrologue m fun k m' ↦
      Holds m' 160 v ∧ Holds m' 154 bdv ∧ Holds m' 155 (pos - ps) ∧
      FrameOn (fun a ↦ a = 154 ∨ a = 155 ∨ a = 157 ∨ a = 158 ∨ a = 160) m m' ∧ k = 62 := by
  unfold pcPrologue
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 3) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 3 * (n + 1)) (b := pos) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 3 * (n + 1) + pos) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 2 * (n + 1)) (b := v) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 2 * (n + 1) + v) (by cell_read) (by cell_read)
  mlast subCells_spec (a := pos) (b := ps) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

public theorem s13Setup_spec {m : Mem w} {n S p ps P j PB LB S1 S2 : ℕ}
    (big : 256 ≤ S) (fitS : S + 8 * (n + 1) + p + 16 < 2 ^ w) (_fitB : PB + 4 * n + 2 < 2 ^ w)
    (vals : j < 2 ^ w ∧ LB < 2 ^ w ∧ S1 < 2 ^ w ∧ S2 < 2 ^ w ∧ ps < 2 ^ w ∧ P < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cp : Holds m 178 p) (cj : Holds m 176 j)
    (cPB : Holds m 235 PB) (cLB : Holds m 236 LB) (c1 : Holds m 238 S1) (c2 : Holds m 239 S2)
    (rps : Holds m (S + 7 * (n + 1) + p + 16) ps)
    (rpz : Holds m (S + 7 * (n + 1) + p + (n + 1) + 16) P) :
    MemSpec s13Setup m fun k m' ↦
      Holds m' 150 P ∧ Holds m' 151 ps ∧ Holds m' 152 ps ∧ Holds m' 166 P ∧ Holds m' 169 P ∧
      Holds m' 161 j ∧ Holds m' 162 PB ∧ Holds m' 163 (PB + 4 * n + 2) ∧ Holds m' 164 LB ∧
      Holds m' 165 S1 ∧ Holds m' 168 S2 ∧ Holds m' 132 S2 ∧ Holds m' 133 P ∧
      FrameOn (fun a ↦ 128 ≤ a ∧ a < 176) m m' ∧ k ≤ 200 := by
  obtain ⟨-, -, -, -, -, -⟩ := vals
  unfold s13Setup
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 7) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 152) (dst := 151) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1) + p) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p + (n + 1)) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (src := 150) (dst := 166) (by cell_read)
  mstep copyWordCell_spec (src := 150) (dst := 169) (by cell_read)
  mstep copyWordCell_spec (src := 176) (dst := 161) (by cell_read)
  mstep copyWordCell_spec (src := 235) (dst := 162) (by cell_read)
  mstep bumpCell_spec (mult := 4) (a := PB) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (k := 2) (a := PB + 4 * n) (by cell_read)
  mstep copyWordCell_spec (src := 236) (dst := 164) (by cell_read)
  mstep copyWordCell_spec (src := 238) (dst := 165) (by cell_read)
  mstep copyWordCell_spec (src := 239) (dst := 168) (by cell_read)
  mstep copyWordCell_spec (src := 168) (dst := 132) (by cell_read)
  mlast copyWordCell_spec (src := 150) (dst := 133) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read,
    by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame,
    by omega⟩

end glue

section step13
variable {n : ℕ}

@[expose] public noncomputable def step13Row74 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) (p : Fin L.count) (ord : Fin n ≃ Fin n) (as0 : Fin n → List (ℕ × ℕ)) (v : Fin n) :
    List (ℕ × ℕ) :=
  if v ∈ L.bd then bdInsertRow (as0 v) ctx.graph (ctx.radius j) v ord (pieceGround74 ctx L p)
  else []

@[expose] public noncomputable def bdBound74 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) (p : Fin L.count) (as0 : Fin n → List (ℕ × ℕ)) (s : Fin n) : ℕ :=
  76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
    220 * (as0 s).length +
    570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
      (Nat.clog 2 (n + 2) + 1)) + 510

@[expose] public def s13W74 (n x : ℕ) : Prop :=
  (128 ≤ x ∧ x ≤ 151) ∨ x = 154 ∨ x = 155 ∨ x = 157 ∨ x = 158 ∨ x = 160 ∨ x = 167 ∨
    (170 ≤ x ∧ x ≤ 172) ∨ (regionBase n .leg ≤ x ∧ x < slotBase74 n 0) ∨
    (slotBase74 n 2 ≤ x ∧ x < slotBase74 n 2 + seg n)

public theorem s13W74_typeW (n x : ℕ) (h : s13W74 n x) : typeW74 n x := by
  have e1 : regionBase n .leg = 12 * seg n := rfl
  have e2 : slotBase74 n 0 = 13 * seg n := rfl
  have e3 : slotBase74 n 2 = 15 * seg n := rfl
  unfold s13W74 at h
  unfold typeW74
  omega

public theorem s13Interior_spec {w S2 P t : ℕ} {pre : List (List (ℕ × ℕ))} {m : Mem w}
    (big : 256 < 2 ^ w) (lo : 256 ≤ S2) (list : RowListBuild74 m S2 P pre) (hpre : pre.length = t)
    (room : t < P) (c168 : Holds m 168 S2) (c169 : Holds m 169 P) (c155 : Holds m 155 t) :
    MemSpec s13Interior m fun k m' ↦ RowListBuild74 m' S2 P (pre ++ [[]]) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 140) ∨
        (S2 + t + 1 ≤ a ∧ a < S2 + P + 1 + 3 * runsBefore pre pre.length)) m m' ∧ k ≤ 100 := by
  have fitL := list.2.1
  unfold s13Interior
  mstep copyWordCell_spec (src := 168) (dst := 132) c168
  mstep copyWordCell_spec (src := 169) (dst := 133) (by cell_read)
  mstep copyWordCell_spec (src := 155) (dst := 134) (by cell_read)
  mstep storeConstCell_spec (k := 140) (dst := 135)
  mstep storeConstCell_spec (k := 0) (dst := 136)
  refine MemSpec.mono (rowListAppend_spec_below (C := 128) (s := 140) (b := S2) (k := P)
    (rows := pre) (row := []) (by omega) (by simp; omega) (by omega) (by simp; omega)
    (list.of_same (by rl_same)) trivial (by cell_read) (by cell_read)
    (by rw [hpre]; cell_read) (by cell_read) (by simp only [List.length_nil]; cell_read)) ?_
  rintro k m' ⟨list', -, -, -, -, -, -, keep, same, cost⟩
  simp only [List.length_nil] at cost
  refine ⟨list', ?_, by omega⟩
  refine FrameOn.trans (m₂ := cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m 132
    (.word (BitVec.ofNat w S2))) 133 (.word (BitVec.ofNat w P))) 134 (.word (BitVec.ofNat w t)))
    135 (.word (BitVec.ofNat w 140))) 136 (.word (BitVec.ofNat w 0))) (by vr_frame) ?_
  refine pc_frame_of keep same fun i h ↦ ?_
  rw [hpre] at h ⊢
  simp only [List.length_nil, Nat.add_zero] at h
  omega

public theorem pc_lay (n : ℕ) :
    regionBase n .leg = 12 * seg n ∧ slotBase74 n 0 = 13 * seg n ∧
    slotBase74 n 1 = 14 * seg n ∧ slotBase74 n 2 = 15 * seg n ∧
    regionBase n .piece = 11 * seg n ∧ pieceMem74 n = 11 * seg n ∧
    pieceRankB74 n = 11 * seg n + 4 * n + 2 ∧ bdScratch74 n = 12 * seg n ∧
    512 * (n + 2) ^ 2 ≤ seg n ∧ 256 + n ≤ seg n ∧ 256 * seg n ≤ 2 ^ wordWidth 96 n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, quadratic_le_seg n, low_le_seg n, segments_fit n⟩

public theorem s13Boundary_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) {v : Fin n} (hv : v ∈ L.bd) {P t : ℕ}
    {rowsS pre : List (List (ℕ × ℕ))} {a : List (ℕ × ℕ)}
    (listS : RowListBuild74 m (slotBase74 n 1) P rowsS) (ht : t < rowsS.length)
    (hrow : rowsS[t] = a) (ca : CanonicalRuns a) (alen : a.length ≤ n + 1)
    (sfit : slotBase74 n 1 + P + 1 + 3 * runsBefore rowsS rowsS.length ≤ slotBase74 n 1 + seg n)
    (dest : RowListBuild74 m (slotBase74 n 2) P pre) (hpre : pre.length = t) (room : t < P)
    (dfit : slotBase74 n 2 + P + 1 + 3 * (runsBefore pre pre.length + (n + 1) + n) ≤
      slotBase74 n 2 + seg n)
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c160 : Holds m 160 v) (c161 : Holds m 161 j) (c162 : Holds m 162 (pieceMem74 n))
    (c163 : Holds m 163 (pieceRankB74 n)) (c164 : Holds m 164 (bdScratch74 n))
    (c165 : Holds m 165 (slotBase74 n 1)) (c166 : Holds m 166 P)
    (c168 : Holds m 168 (slotBase74 n 2)) (c169 : Holds m 169 P) (c155 : Holds m 155 t)
    (memWords : ∀ x : Fin n, Holds m (pieceMem74 n + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (pieceRankB74 n + x)
      (localRank ord (pieceGround74 ctx L p) x)) :
    MemSpec s13Boundary m fun k m' ↦
      RowListBuild74 m' (slotBase74 n 2) P
        (pre ++ [bdInsertRow a ctx.graph (ctx.radius j) v ord (pieceGround74 ctx L p)]) ∧
      Static74 m' ctx L ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 150) ∨ x = 167 ∨ x = 170 ∨ x = 171 ∨ x = 172 ∨
        (bdScratch74 n ≤ x ∧ x < slotBase74 n 0) ∨
        (slotBase74 n 2 ≤ x ∧ x < slotBase74 n 2 + seg n)) m m' ∧
      k ≤ 76 * (boundaryInsertions ctx.graph (ctx.radius j) v Finset.univ).card +
        220 * a.length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) v (pieceGround74 ctx L p)).card *
          (Nat.clog 2 (n + 2) + 1)) + 518 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have bfs : regionBase n .bfsWork = 4 * seg n := (static74_bases n).2.2.2.1
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have fitS := listS.2.1
  have fitD := dest.2.1
  obtain ⟨bw1, bw2⟩ := bdInsert_width n
  unfold s13Boundary
  mstep copyWordCell_spec (src := 155) (dst := 167) c155
  mstep copyWordCell_spec (src := 155) (dst := 170) (by cell_read)
  have f₁ : FrameOn (fun x ↦ x = 167 ∨ x = 170) m
      (cellUpdate (cellUpdate m 167 (.word (BitVec.ofNat (wordWidth 96 n) t))) 170
        (.word (BitVec.ofNat (wordWidth 96 n) t))) := by vr_frame
  have st₁ := type74_static st f₁ fun x h ↦ by unfold typeW74; omega
  have hld : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → a ≠ 167 → a ≠ 170 →
      Holds (cellUpdate (cellUpdate m 167 (.word (BitVec.ofNat (wordWidth 96 n) t))) 170
        (.word (BitVec.ofNat (wordWidth 96 n) t))) a x :=
    fun a x h fa n1 n2 ↦ pc_hold f₁ h fa (by omega)
  have aS : (rowsS[t]'ht).length = a.length := by rw [hrow]
  refine MemSpec.mono (boundary74Insert_spec (j := j) (memBase := pieceMem74 n)
    (rankBase := pieceRankB74 n) (W := bdScratch74 n) (bS := slotBase74 n 1) (kS := P) (iS := t)
    (bC := slotBase74 n 2) (kC := P) st₁ ord (pieceGround74 ctx L p) hv (rowsS := rowsS)
    (rowsC := pre) ht (by rw [hrow]; exact ca.1) (by rw [hrow]; exact canonicalRuns_sorted ca)
    bw1 bw2 rFits (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by rw [aS]; omega)) (by omega) (by rw [aS]; omega) (by omega) (by rw [aS]; omega)
    (listS.of_same (f₁.same fun x l r ↦ by omega)) (dest.of_same (f₁.same fun x l r ↦ by omega))
    (hld _ _ c160 (by omega) (by omega) (by omega)) (hld _ _ c161 (by omega) (by omega) (by omega))
    (hld _ _ c162 (by omega) (by omega) (by omega)) (hld _ _ c163 (by omega) (by omega) (by omega))
    (hld _ _ c164 (by omega) (by omega) (by omega)) (hld _ _ c165 (by omega) (by omega) (by omega))
    (hld _ _ c166 (by omega) (by omega) (by omega)) (by vr_read)
    (hld _ _ c168 (by omega) (by omega) (by omega)) (hld _ _ c169 (by omega) (by omega) (by omega))
    (by rw [hpre]; vr_read)
    (fun x ↦ hld _ _ (memWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
      (by have := x.isLt; omega))
    (fun x ↦ hld _ _ (rankWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
      (by have := x.isLt; omega))) ?_
  rintro k m' ⟨listC, -, st', f', -, -, cost⟩
  rw [hrow] at listC
  refine ⟨listC, st', ?_, by rw [aS] at cost; omega⟩
  refine (f₁.mono fun x h ↦ by omega).trans (f'.mono fun x h ↦ ?_)
  rw [aS] at h
  omega

@[expose] public noncomputable def bdCostRow74 (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) (p : Fin L.count) (a : List (ℕ × ℕ)) (s : Fin n) : ℕ :=
  76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card + 220 * a.length +
    570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
      (Nat.clog 2 (n + 2) + 1)) + 510

public theorem bdIndexSucc_le74 (L : StaticData74 n) (v : Fin n) : L.bdIndexSucc v ≤ L.B := by
  unfold StaticData74.bdIndexSucc
  split_ifs with h
  · exact (Classical.choose h).isLt
  · exact Nat.zero_le _

public theorem static74_bdIdx16 {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (st : Static74 m ctx L) (v : Fin n) :
    Holds m (regionBase n .staticData + 2 * (n + 1) + v + 16) (L.bdIndexSucc v) := by
  have := st.bdIdx v
  unfold stVec at this
  rwa [show regionBase n .staticData + (16 + 2 * (n + 1)) + (v : ℕ) =
    regionBase n .staticData + 2 * (n + 1) + v + 16 by ring] at this

public theorem static74_member16 {w : ℕ} {m : Mem w} {ctx : Section74Context n}
    {L : StaticData74 n} (st : Static74 m ctx L) (i : Fin n) :
    Holds m (regionBase n .staticData + 3 * (n + 1) + i + 16) (L.member i) := by
  have := st.member i
  unfold stVec at this
  rwa [show regionBase n .staticData + (16 + 3 * (n + 1)) + (i : ℕ) =
    regionBase n .staticData + 3 * (n + 1) + i + 16 by ring] at this

public theorem s13Body_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) {v : Fin n} {pos ps t r P : ℕ}
    {rowsS pre : List (List (ℕ × ℕ))} {a : List (ℕ × ℕ)}
    (hpos : pos < n) (hps : ps ≤ pos) (hidx : pos - ps = t)
    (cv : Holds m (regionBase n .staticData + 3 * (n + 1) + pos + 16) v)
    (listS : RowListBuild74 m (slotBase74 n 1) P rowsS) (ht : t < rowsS.length)
    (hrow : rowsS[t] = a) (ca : CanonicalRuns a) (alen : a.length ≤ n + 1)
    (sfit : slotBase74 n 1 + P + 1 + 3 * runsBefore rowsS rowsS.length ≤ slotBase74 n 1 + seg n)
    (dest : RowListBuild74 m (slotBase74 n 2) P pre) (hpre : pre.length = t) (room : t < P)
    (dfit : slotBase74 n 2 + P + 1 + 3 * (runsBefore pre pre.length + (n + 1) + n) ≤
      slotBase74 n 2 + seg n)
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c150 : Holds m 150 (r + 1)) (c151 : Holds m 151 pos) (c152 : Holds m 152 ps)
    (c161 : Holds m 161 j) (c162 : Holds m 162 (pieceMem74 n))
    (c163 : Holds m 163 (pieceRankB74 n)) (c164 : Holds m 164 (bdScratch74 n))
    (c165 : Holds m 165 (slotBase74 n 1)) (c166 : Holds m 166 P)
    (c168 : Holds m 168 (slotBase74 n 2)) (c169 : Holds m 169 P)
    (memWords : ∀ x : Fin n, Holds m (pieceMem74 n + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (pieceRankB74 n + x)
      (localRank ord (pieceGround74 ctx L p) x)) :
    MemSpec s13Body m fun k m' ↦
      RowListBuild74 m' (slotBase74 n 2) P (pre ++
        [if v ∈ L.bd then bdInsertRow a ctx.graph (ctx.radius j) v ord (pieceGround74 ctx L p)
          else []]) ∧
      Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧ Static74 m' ctx L ∧ FrameOn (s13W74 n) m m' ∧
      k ≤ (if v ∈ L.bd then bdCostRow74 ctx L j p a v + 700 else 300) := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have fitS := listS.2.1
  have fitD := dest.2.1
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have bdLe := bdIndexSucc_le74 L v
  obtain ⟨-, bN, -⟩ := st.sizes
  have vLt := v.isLt
  unfold s13Body
  refine MemSpec.bind (pcPrologue_spec (by omega) (by omega) hpos vLt hps cn cS c151 c152 cv
    (static74_bdIdx16 st v)) ?_
  rintro k₁ m₁ ⟨c160', c154, c155, f₁, rfl⟩
  rw [hidx] at c155
  have st₁ := type74_static st f₁ fun x h ↦ by unfold typeW74; omega
  have up : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → a ≠ 154 → a ≠ 155 → a ≠ 157 →
      a ≠ 158 → a ≠ 160 → Holds m₁ a x := fun a x h fa n1 n2 n3 n4 n5 ↦
    pc_hold f₁ h fa (by omega)
  have listS₁ := listS.of_same (f₁.same fun x l r ↦ by omega)
  have dest₁ := dest.of_same (f₁.same fun x l r ↦ by omega)
  have branch : MemSpec (iteCell 154 s13Interior s13Boundary) m₁ fun k m₂ ↦
      RowListBuild74 m₂ (slotBase74 n 2) P (pre ++
        [if v ∈ L.bd then bdInsertRow a ctx.graph (ctx.radius j) v ord (pieceGround74 ctx L p)
          else []]) ∧ Static74 m₂ ctx L ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 150) ∨ x = 167 ∨ (170 ≤ x ∧ x ≤ 172) ∨
        (bdScratch74 n ≤ x ∧ x < slotBase74 n 0) ∨
        (slotBase74 n 2 ≤ x ∧ x < slotBase74 n 2 + seg n)) m₁ m₂ ∧
      k ≤ (if v ∈ L.bd then bdCostRow74 ctx L j p a v + 530 else 110) := by
    by_cases hb : v ∈ L.bd
    · have pos := L.bdIndexSucc_pos_iff.mpr hb
      simp only [hb, ↓reduceIte]
      refine MemSpec.iteCell_nonzero c154 (ofNat_word_ne_zero pos (by omega)) ?_ (by omega)
      refine MemSpec.mono (s13Boundary_spec st₁ j p ord hb listS₁ ht hrow ca alen sfit dest₁ hpre
        room dfit rFits c160' (up _ _ c161 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)) (up _ _ c162 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c163 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c164 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c165 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c166 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c168 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c169 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) c155
        (fun x ↦ up _ _ (memWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega))
        (fun x ↦ up _ _ (rankWords x) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega) (by have := x.isLt; omega) (by have := x.isLt; omega)
          (by have := x.isLt; omega))) ?_
      rintro k m₂ ⟨l, s, f, c⟩
      refine ⟨l, s, f.mono fun x h ↦ by omega, ?_⟩
      unfold bdCostRow74
      omega
    · have h0 : L.bdIndexSucc v = 0 := by
        by_contra h
        exact hb (L.bdIndexSucc_pos_iff.mp (Nat.pos_of_ne_zero h))
      simp only [hb, ↓reduceIte]
      rw [h0] at c154
      refine MemSpec.iteCell_zero c154 ?_ (by omega)
      refine MemSpec.mono (s13Interior_spec (by omega) (by omega) dest₁ hpre room
        (up _ _ c168 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        (up _ _ c169 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) c155) ?_
      rintro k m₂ ⟨l, f, c⟩
      refine ⟨l, type74_static st₁ f fun x h ↦ ?_, f.mono fun x h ↦ ?_, by omega⟩
      · unfold typeW74
        have d2 := dfit
        rw [hpre] at d2
        rcases h with h | h
        · omega
        · have := dest₁.1
          rw [hpre] at this
          right; right; right; right
          omega
      · have d2 := dfit
        rw [hpre] at d2
        rcases h with h | h
        · omega
        · have := dest₁.1
          rw [hpre] at h
          right; right; right
          omega
  refine MemSpec.bind branch ?_
  rintro k₂ m₂ ⟨dest₂, st₂, f₂, cost₂⟩
  have g151 : Holds m₂ 151 pos := pc_hold f₂ (up _ _ c151 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (by omega) (by omega)
  have g150 : Holds m₂ 150 (r + 1) := pc_hold f₂ (up _ _ c150 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)) (by omega) (by omega)
  mstep addConstCell_spec g151
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read g150)
  have f₃ : FrameOn (fun x ↦ x = 150 ∨ x = 151) m₂ (cellUpdate (cellUpdate m₂ 151
      (.word (BitVec.ofNat (wordWidth 96 n) (pos + 1)))) 150
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  refine ⟨dest₂.of_same (f₃.same fun x l r ↦ by omega), by vr_val, by vr_val,
    type74_static st₂ f₃ fun x h ↦ by unfold typeW74; omega, ?_, ?_⟩
  · refine (f₁.mono fun x h ↦ ?_).trans ((f₂.mono fun x h ↦ ?_).trans (f₃.mono fun x h ↦ ?_))
    · unfold s13W74; omega
    · unfold s13W74; omega
    · unfold s13W74; omega
  · by_cases hb : v ∈ L.bd
    · simp only [hb, ↓reduceIte] at cost₂ ⊢
      omega
    · simp only [hb, ↓reduceIte] at cost₂ ⊢
      omega

public theorem pc_sum {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (h : L.Valid point Δ) (p : Fin L.count) (f : Fin n → ℕ) :
    ∑ i ∈ Finset.range (L.piece p).card,
        (step11Pc L p f ((L.piece p).card - (i + 1)) + 4) =
      ∑ v ∈ L.piece p, f v + 4 * (L.piece p).card := by
  have reflect : ∑ i ∈ Finset.range (L.piece p).card,
      step11Pc L p f ((L.piece p).card - (i + 1)) =
      ∑ t ∈ Finset.range (L.piece p).card, step11Pc L p f t := by
    rw [← Finset.sum_range_reflect (step11Pc L p f) (L.piece p).card]
    exact Finset.sum_congr rfl (fun i _ ↦ by congr 1; omega)
  have pieceSum := StaticData74.sum_piece_positions h p f
  rw [Finset.sum_add_distrib, reflect, Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold step11Pc
  rw [pieceSum]
  omega

public theorem pc_sum_lengths_le (c : ℕ) :
    ∀ l : List (List (ℕ × ℕ)), (∀ r ∈ l, r.length ≤ c) → (l.map List.length).sum ≤ l.length * c
  | [], _ => by simp
  | r :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := pc_sum_lengths_le c l (fun x hx ↦ h x (by simp [hx]))
    have := h r (by simp)
    rw [Nat.succ_mul]
    omega

public theorem bdInsertRow_canonical {as : List (ℕ × ℕ)} (G : SimpleGraph (Fin n)) (r : ℤ)
    (s : Fin n) (ord : Fin n ≃ Fin n) (ground : Finset (Fin n)) (hA : CanonicalRuns as) :
    CanonicalRuns (bdInsertRow as G r s ord ground) := by
  obtain ⟨posB, sortB, -, -⟩ := bdInsert_unitRuns (layerPositions G r s ord ground)
  obtain ⟨pos, strict, -, -⟩ := unionRuns_correct hA.1 posB (canonicalRuns_sorted hA) sortB
  exact ⟨pos, strict⟩

public theorem row_len_le74 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {a : List (ℕ × ℕ)} (ca : CanonicalRuns a) (sa : ∀ x ∈ a, x.2 ≤ (pieceGround74 ctx L p).card) :
    a.length ≤ (n + 1) / 2 := by
  have hR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have := canonicalRuns_length_le ca sa
  have : ((pieceGround74 ctx L p).card + 1) / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right (by omega)
  omega

public theorem step13Row74_shape {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ}
    {p : Fin L.count} {ord : Fin n ≃ Fin n} {as0 : Fin n → List (ℕ × ℕ)} {v : Fin n}
    (ca : CanonicalRuns (as0 v)) (sa : ∀ x ∈ as0 v, x.2 ≤ (pieceGround74 ctx L p).card) :
    CanonicalRuns (step13Row74 ctx L j p ord as0 v) ∧
      ∀ x ∈ step13Row74 ctx L j p ord as0 v, x.2 ≤ (pieceGround74 ctx L p).card := by
  unfold step13Row74
  split_ifs
  · exact ⟨bdInsertRow_canonical _ _ _ _ _ ca, bdInsertRow_stop_le _ _ _ _ _ ca sa⟩
  · exact ⟨⟨by simp, by simp⟩, by simp⟩

public theorem s13Loop_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (as0 : Fin n → List (ℕ × ℕ))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (as0 v) ∧
      ∀ x ∈ as0 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (listS : RowList74 m (slotBase74 n 1) (L.pieceRows74 p as0))
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c150 : Holds m 150 (L.piece p).card) (c151 : Holds m 151 (L.pieceStart p))
    (c152 : Holds m 152 (L.pieceStart p))
    (c161 : Holds m 161 j) (c162 : Holds m 162 (pieceMem74 n))
    (c163 : Holds m 163 (pieceRankB74 n)) (c164 : Holds m 164 (bdScratch74 n))
    (c165 : Holds m 165 (slotBase74 n 1)) (c166 : Holds m 166 (L.piece p).card)
    (c168 : Holds m 168 (slotBase74 n 2)) (c169 : Holds m 169 (L.piece p).card)
    (memWords : ∀ x : Fin n, Holds m (pieceMem74 n + x)
      (if x ∈ pieceGround74 ctx L p then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (pieceRankB74 n + x)
      (localRank ord (pieceGround74 ctx L p) x))
    (dest : RowListBuild74 m (slotBase74 n 2) (L.piece p).card []) :
    MemSpec (whileCell 150 s13Body) m fun k m' ↦
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p (step13Row74 ctx L j p ord as0)) ∧
      Static74 m' ctx L ∧ FrameOn (s13W74 n) m m' ∧
      k ≤ ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p as0 s + 704 * (L.piece p).card + 3 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have nn : n * (n + 1) = n * n + n := by ring
  have PS := L.pieceStart_add_card_le p
  have valid := st.valid
  set P := (L.piece p).card with hP
  have lenS : (L.pieceRows74 p as0).length = P := L.pieceRows74_length p as0
  have lenU : (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).length = P :=
    L.pieceRows74_length p _
  have lenS1 : ∀ r ∈ L.pieceRows74 p as0, r.length ≤ n + 1 := by
    intro r hr
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    split_ifs with hh
    · have hv := (L.mem_piece).mpr ((valid.member_pieceOf_eq_iff p ⟨L.pieceStart p + t, hh⟩).mpr
        ⟨by show L.pieceStart p ≤ L.pieceStart p + t; omega,
          by show L.pieceStart p + t < L.pieceStart p + P; omega⟩)
      have := row_len_le74 (canon _ hv).1 (canon _ hv).2
      omega
    · simp
  have lS : RowListBuild74 m (slotBase74 n 1) P (L.pieceRows74 p as0) := by
    have h : RowListBuild74 m (slotBase74 n 1) (L.pieceRows74 p as0).length
      (L.pieceRows74 p as0) := listS
    rwa [lenS] at h
  have rbS : runsBefore (L.pieceRows74 p as0) (L.pieceRows74 p as0).length ≤ n * (n + 1) := by
    rw [runsBefore_length]
    have := pc_sum_lengths_le (n + 1) _ lenS1
    rw [lenS] at this
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  refine MemSpec.mono (MemSpec.countdown (N := P)
    (cost := fun i ↦ step11Pc L p (fun v ↦ if v ∈ L.bd then
      bdCostRow74 ctx L j p (as0 v) v + 700 else 300) (P - (i + 1)))
    (fun r m' ↦ r ≤ P ∧ Holds m' 150 r ∧ Holds m' 151 (L.pieceStart p + (P - r)) ∧
      RowListBuild74 m' (slotBase74 n 2) P
        ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - r)) ∧
      (∀ x ∈ (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - r),
        x.length ≤ n + 1) ∧
      Static74 m' ctx L ∧ FrameOn (s13W74 n) m m')
    (by omega) (fun r m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, c150, by simpa using c151, by simpa using dest, by simp, st, FrameOn.refl _ _⟩) ?_
  · rintro r m₁ ⟨hr, h150, h151, dest1, lens1, st₁, f1⟩
    have hpos : L.pieceStart p + (P - (r + 1)) < n := by omega
    have vPiece : L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ ∈ L.piece p := by
      rw [L.mem_piece]
      exact (valid.member_pieceOf_eq_iff p _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hrowS : (L.pieceRows74 p as0)[P - (r + 1)]'(by omega) =
        as0 (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p as0]
    have hrowU : (L.pieceRows74 p (step13Row74 ctx L j p ord as0))[P - (r + 1)]'(by omega) =
        step13Row74 ctx L j p ord as0 (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p _]
    have cv : Holds m (regionBase n .staticData + 3 * (n + 1) + (L.pieceStart p + (P - (r + 1)))
        + 16) (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) :=
      static74_member16 st ⟨L.pieceStart p + (P - (r + 1)), hpos⟩
    obtain ⟨v, hvdef⟩ : ∃ v, L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ = v := ⟨_, rfl⟩
    rw [hvdef] at vPiece hrowS hrowU cv
    have preLen : ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1))).length =
        P - (r + 1) := by
      rw [List.length_take, lenU]
      omega
    have rbLe : runsBefore ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1)))
        ((L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1))).length ≤
        (P - (r + 1)) * (n + 1) := by
      rw [runsBefore_length]
      have := pc_sum_lengths_le (n + 1) _ lens1
      rw [preLen] at this
      exact this
    have mulLe : (P - (r + 1) + 1) * (n + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    have aLen := row_len_le74 (canon v vPiece).1 (canon v vPiece).2
    have up : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → ¬ s13W74 n a → Holds m₁ a x :=
      fun a x h fa wa ↦ pc_hold f1 h fa wa
    refine MemSpec.mono (s13Body_spec (t := P - (r + 1)) (r := r) (P := P) st₁ j p ord
      (v := v) (a := as0 v) hpos (by omega) (by omega)
      (up _ _ cv (by omega) (by unfold s13W74; omega))
      (lS.of_same (f1.same fun x l r ↦ by unfold s13W74; omega)) (by omega) hrowS
      (canon v vPiece).1 (aLen.trans (Nat.div_le_self _ _)) (by omega) dest1 preLen (by omega) (by omega) rFits
      h150 h151 (up _ _ c152 (by omega) (by unfold s13W74; omega))
      (up _ _ c161 (by omega) (by unfold s13W74; omega))
      (up _ _ c162 (by omega) (by unfold s13W74; omega))
      (up _ _ c163 (by omega) (by unfold s13W74; omega))
      (up _ _ c164 (by omega) (by unfold s13W74; omega))
      (up _ _ c165 (by omega) (by unfold s13W74; omega))
      (up _ _ c166 (by omega) (by unfold s13W74; omega))
      (up _ _ c168 (by omega) (by unfold s13W74; omega))
      (up _ _ c169 (by omega) (by unfold s13W74; omega))
      (fun x ↦ up _ _ (memWords x) (by have := x.isLt; omega)
        (by have := x.isLt; unfold s13W74; omega))
      (fun x ↦ up _ _ (rankWords x) (by have := x.isLt; omega)
        (by have := x.isLt; unfold s13W74; omega))) ?_
    rintro k m₂ ⟨dest2, c150', c151', st₂, f2, cost2⟩
    have hout : (if v ∈ L.bd then bdInsertRow (as0 v) ctx.graph (ctx.radius j) v ord
        (pieceGround74 ctx L p) else []) = step13Row74 ctx L j p ord as0 v := rfl
    rw [hout] at dest2
    have takeEq : (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - r) =
        (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - (r + 1)) ++
          [step13Row74 ctx L j p ord as0 v] := by
      rw [show P - r = P - (r + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega),
        hrowU]
    refine ⟨⟨by omega, c150', ?_, by rw [takeEq]; exact dest2, ?_, st₂, f1.trans f2⟩, ?_⟩
    · rw [show L.pieceStart p + (P - r) = L.pieceStart p + (P - (r + 1)) + 1 by omega]
      exact c151'
    · rw [takeEq]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact lens1 x hx
      · rw [List.mem_singleton.mp hx]
        have := step13Row74_shape (j := j) (ord := ord) (canon v vPiece).1 (canon v vPiece).2
        have := row_len_le74 this.1 this.2
        omega
    · show k ≤ step11Pc L p _ (P - (r + 1))
      simp only [step11Pc, hpos, ↓reduceDIte, hvdef]
      exact cost2
  · rintro k m' ⟨⟨-, -, -, dest', -, st', f'⟩, hk⟩
    have e : (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).take (P - 0) =
        L.pieceRows74 p (step13Row74 ctx L j p ord as0) := by
      rw [Nat.sub_zero]
      exact List.take_of_length_le (by rw [lenU])
    rw [e] at dest'
    refine ⟨?_, st', f', ?_⟩
    · show RowListBuild74 m' (slotBase74 n 2)
        (L.pieceRows74 p (step13Row74 ctx L j p ord as0)).length _
      rw [lenU]
      exact dest'
    · rw [pc_sum valid p] at hk
      have hsum : ∑ v ∈ L.piece p, (if v ∈ L.bd then
          bdCostRow74 ctx L j p (as0 v) v + 700 else 300) ≤
          ∑ v ∈ L.piece p, ((if v ∈ L.bd then bdBound74 ctx L j p as0 v else 0) + 700) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        split_ifs
        · unfold bdCostRow74 bdBound74
          omega
        · omega
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul] at hsum
      omega

end step13

section merge
variable {n : ℕ}

@[expose] public noncomputable def nfFlag74 (R : ℕ) (rows : List (List (ℕ × ℕ))) : ℕ := by
  classical
  exact if ∃ r ∈ rows, R ≠ 0 ∧ r ≠ [(0, R)] then 1 else 0

public theorem nfFlag74_nil (R : ℕ) : nfFlag74 R [] = 0 := by
  simp [nfFlag74]

public theorem nfFlag74_snoc (R : ℕ) (rows : List (List (ℕ × ℕ))) (r : List (ℕ × ℕ)) :
    nfFlag74 R (rows ++ [r]) = if R ≠ 0 ∧ r ≠ [(0, R)] then 1 else nfFlag74 R rows := by
  unfold nfFlag74
  by_cases h : R ≠ 0 ∧ r ≠ [(0, R)]
  · rw [ite_eq_left h, ite_eq_left ⟨r, by simp, h⟩]
  · rw [ite_eq_right h]
    congr 1
    apply propext
    constructor
    · rintro ⟨x, hx, hn⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨x, hx, hn⟩
      · rw [List.mem_singleton.mp hx] at hn
        exact absurd hn h
    · rintro ⟨x, hx, hn⟩
      exact ⟨x, List.mem_append_left _ hx, hn⟩

public theorem mgCheck_spec {w : ℕ} {m : Mem w} {d R F : ℕ} {row : List (ℕ × ℕ)}
    (big : 256 < 2 ^ w) (hc : CanonicalRuns row) (hs : ∀ x ∈ row, x.2 ≤ R) (Rfit : R < 2 ^ w)
    (dlo : 256 ≤ d) (dfit : d + 2 < 2 ^ w) (lenFit : row.length < 2 ^ w)
    (words : RunPairWords m d row) (c136 : Holds m 136 row.length) (c135 : Holds m 135 d)
    (c175 : Holds m 175 R) (c159 : Holds m 159 F) :
    MemSpec mgCheck m fun k m' ↦
      Holds m' 159 (if R ≠ 0 ∧ row ≠ [(0, R)] then 1 else F) ∧
      FrameOn (fun a ↦ (145 ≤ a ∧ a ≤ 148) ∨ a = 159) m m' ∧ k ≤ 80 := by
  unfold mgCheck
  cases row with
  | nil =>
    refine MemSpec.iteCell_zero c136 ?_ (by omega)
    by_cases hR : R = 0
    · subst hR
      refine MemSpec.iteCell_zero c175 ?_ (by omega)
      refine MemSpec.mono (skipStmt_spec m) ?_
      rintro k m' ⟨rfl, rfl⟩
      exact ⟨by simpa using c159, FrameOn.refl _ _, by omega⟩
    · refine MemSpec.iteCell_nonzero c175 (ofNat_word_ne_zero (Nat.pos_of_ne_zero hR) Rfit) ?_
        (by omega)
      refine MemSpec.mono (storeConstCell_spec (k := 1) (dst := 159)) ?_
      rintro k m' ⟨rfl, rfl⟩
      have e : (R ≠ 0 ∧ ([] : List (ℕ × ℕ)) ≠ [(0, R)]) := ⟨hR, by simp⟩
      rw [ite_eq_left e]
      exact ⟨by vr_val, by vr_frame, by omega⟩
  | cons a rest =>
    obtain ⟨a1, a2⟩ := a
    obtain ⟨l1, l2, w1, w2, -⟩ := words
    have pa := hc.1 (a1, a2) (by simp)
    have sa := hs (a1, a2) (by simp)
    simp only at pa sa
    refine MemSpec.iteCell_nonzero c136 (ofNat_word_ne_zero (by simp) lenFit) ?_ (by omega)
    mstep storeConstCell_spec (k := 1) (dst := 145)
    mstep storeConstCell_spec (k := 0) (dst := 146)
    mstep piece74LeCells_spec (dst := 147) (aSlot := 136) (bSlot := 145)
      (a := (List.length ((a1, a2) :: rest))) (b := 1) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (ptrSlot := 135) (off := 0) (dst := 148) (p := d) (by cell_read)
      (by cell_read)
    mstep piece74LeCells_spec (dst := 148) (aSlot := 148) (bSlot := 146) (a := a1) (b := 0)
      (by cell_read) (by cell_read)
    mstep order74MulCells_spec (dst := 147) (aSlot := 147) (bSlot := 148)
      (a := if List.length ((a1, a2) :: rest) ≤ 1 then 1 else 0) (b := if a1 ≤ 0 then 1 else 0)
      (by cell_read) (by cell_read)
    mstep derefWordCell_spec (ptrSlot := 135) (off := 1) (dst := 148) (p := d) (by cell_read)
      (by cell_read)
    mstep piece74LeCells_spec (dst := 148) (aSlot := 175) (bSlot := 148) (a := R) (b := a2)
      (by cell_read) (by cell_read)
    mstep order74MulCells_spec (dst := 147) (aSlot := 147) (bSlot := 148)
      (a := (if List.length ((a1, a2) :: rest) ≤ 1 then 1 else 0) * (if a1 ≤ 0 then 1 else 0))
      (b := if R ≤ a2 then 1 else 0) (by cell_read) (by cell_read)
    have key := notFull74_machine (runs := (a1, a2) :: rest) hc hs
    simp only at key
    by_cases hfull : List.length ((a1, a2) :: rest) ≤ 1 ∧ a1 ≤ 0 ∧ R ≤ a2
    · have g1 : (if List.length ((a1, a2) :: rest) ≤ 1 then 1 else 0) *
          (if a1 ≤ 0 then 1 else 0) * (if R ≤ a2 then 1 else 0) = 1 := by
        rw [ite_eq_left hfull.1, ite_eq_left hfull.2.1, ite_eq_left hfull.2.2]
      have nf : ¬ (R ≠ 0 ∧ (a1, a2) :: rest ≠ [(0, R)]) := fun h ↦ key.mp h hfull
      rw [ite_eq_right nf]
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by rw [g1]; cell_read)
        (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
      refine MemSpec.mono (skipStmt_spec _) ?_
      rintro k m' ⟨rfl, rfl⟩
      exact ⟨by cell_read [Holds], by vr_frame, by omega⟩
    · have g0 : (if List.length ((a1, a2) :: rest) ≤ 1 then 1 else 0) *
          (if a1 ≤ 0 then 1 else 0) * (if R ≤ a2 then 1 else 0) = 0 := by
        by_cases h1 : List.length ((a1, a2) :: rest) ≤ 1 <;> by_cases h2 : a1 ≤ 0 <;>
          by_cases h3 : R ≤ a2 <;> simp_all
      have nf : R ≠ 0 ∧ (a1, a2) :: rest ≠ [(0, R)] := key.mpr hfull
      rw [ite_eq_left nf]
      refine MemSpec.iteCell_zero (by rw [g0]; cell_read) ?_ (by omega)
      refine MemSpec.mono (storeConstCell_spec (k := 1) (dst := 159)) ?_
      rintro k m' ⟨rfl, rfl⟩
      exact ⟨by vr_val, by vr_frame, by omega⟩

@[expose] public def mgTail : Stmt :=
  .seq (copyWordCell 153 133) (.seq (copyWordCell 155 134) (.seq (copyWordCell 236 135)
  (.seq (rowListRead 128) (.seq mgCheck (.seq (copyWordCell 156 132) (.seq (copyWordCell 153 133)
  (.seq (copyWordCell 155 134) (.seq (rowListAppend 128)
    (.seq (addConstCell 151 151 1) (subConstCell 150 150 1))))))))))

public theorem mgBody_eq :
    mgBody = .seq pcPrologue (.seq (iteCell 154 (copyWordCell 241 132) (copyWordCell 246 132))
      mgTail) := rfl

public theorem mgSel_spec {w bdv A B : ℕ} {m : Mem w} (big : 256 < 2 ^ w) (bdvFit : bdv < 2 ^ w)
    (c154 : Holds m 154 bdv) (h241 : Holds m 241 A) (h246 : Holds m 246 B) :
    MemSpec (iteCell 154 (copyWordCell 241 132) (copyWordCell 246 132)) m fun k m' ↦
      Holds m' 132 (if bdv = 0 then A else B) ∧ FrameOn (fun a ↦ a = 132) m m' ∧ k ≤ 8 := by
  by_cases hb : bdv = 0
  · subst hb
    refine MemSpec.iteCell_zero c154 ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec h241) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp only [↓reduceIte]; vr_read, by vr_frame, by omega⟩
  · refine MemSpec.iteCell_nonzero c154 (ofNat_word_ne_zero (Nat.pos_of_ne_zero hb) bdvFit) ?_
      (by omega)
    refine MemSpec.mono (copyWordCell_spec h246) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp only [hb, ↓reduceIte]; vr_read, by vr_frame, by omega⟩

public theorem mgTail_spec {w n P X t r pos lb D Dhi R F : ℕ}
    {rows pre : List (List (ℕ × ℕ))} {out : List (ℕ × ℕ)} {m : Mem w}
    (lbLow : 256 ≤ lb) (layX : lb + 3 * (n + 1) ≤ X) (Dlo : 256 ≤ D) (DhiLe : Dhi ≤ lb)
    (hiFit : lb + 3 * (n + 1) < 2 ^ w) (_posFit : pos + 1 < 2 ^ w)
    (src : RowListBuild74 m X P rows) (hi : t < rows.length) (hrow : rows[t] = out)
    (olen : out.length ≤ n + 1) (oc : CanonicalRuns out) (os : ∀ x ∈ out, x.2 ≤ R)
    (Rfit : R < 2 ^ w)
    (dest : RowListBuild74 m D P pre) (hpre : pre.length = t) (room : t < P)
    (win : D + P + 1 + 3 * (runsBefore pre pre.length + out.length) ≤ Dhi)
    (h132 : Holds m 132 X) (h150 : Holds m 150 (r + 1)) (h151 : Holds m 151 pos)
    (h153 : Holds m 153 P) (h155 : Holds m 155 t) (h156 : Holds m 156 D) (h159 : Holds m 159 F)
    (h175 : Holds m 175 R) (h236 : Holds m 236 lb) :
    MemSpec mgTail m fun k m' ↦
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
        (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m m' ∧
      k ≤ 100 * out.length + 300 := by
  have fitX := src.2.1
  have fitD := dest.2.1
  have pLe := src.1
  have eR := runsBefore_succ hi
  have mR := runsBefore_mono (rows := rows) (show t + 1 ≤ rows.length by omega)
  have oL : (rows[t]'hi).length = out.length := by rw [hrow]
  unfold mgTail
  mstep copyWordCell_spec (src := 153) (dst := 133) h153
  mstep copyWordCell_spec (src := 155) (dst := 134) (by cell_read)
  mstep copyWordCell_spec (src := 236) (dst := 135) (by cell_read)
  refine MemSpec.bind (rowListRead_spec_below (C := 128) (d := lb) (b := X) (k := P) (i := t)
    (by omega) (src.of_same (by rl_same)) hi (by omega) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)) ?_
  rintro k₂ m₂ ⟨words, cnt, -, -, b5, b6, b7, keep₂, same₂, cost₂⟩
  rw [hrow] at words cnt
  rw [oL] at keep₂ cost₂
  have f₂ := pc_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (lb ≤ x ∧ x < lb + 3 * (n + 1)))
    keep₂ same₂ fun x h ↦ by omega
  have g : ∀ a x, Holds m a x → a < 2 ^ w → 140 ≤ a → a < lb → a ≠ 133 → a ≠ 134 → a ≠ 135 →
      Holds m₂ a x := fun a x h fa l u n1 n2 n3 ↦
    pc_hold f₂ (by vr_read h) fa (by omega)
  have g150 := g _ _ h150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g151 := g _ _ h151 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g153 := g _ _ h153 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g155 := g _ _ h155 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g156 := g _ _ h156 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g159 := g _ _ h159 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have g175 := g _ _ h175 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine MemSpec.bind (mgCheck_spec (by omega) oc os Rfit lbLow (by omega) (by omega) words cnt b7
    g175 g159) ?_
  rintro k₃ m₃ ⟨c159, f₃, cost₃⟩
  have h : ∀ a x, Holds m₂ a x → a < 2 ^ w → ¬ ((145 ≤ a ∧ a ≤ 148) ∨ a = 159) → Holds m₃ a x :=
    fun a x h fa wa ↦ pc_hold f₃ h fa wa
  mstep copyWordCell_spec (src := 156) (dst := 132) (h _ _ g156 (by omega) (by omega))
  mstep copyWordCell_spec (src := 153) (dst := 133) (by vr_read (h _ _ g153 (by omega) (by omega)))
  mstep copyWordCell_spec (src := 155) (dst := 134) (by vr_read (h _ _ g155 (by omega) (by omega)))
  have words₃ : RunPairWords m₃ lb out :=
    runPairWords_of_same words (f₃.same fun x l r ↦ by omega) (by omega)
  refine MemSpec.bind (rowListAppend_spec_above (C := 128) (s := lb) (b := D) (k := P)
    (rows := pre) (row := out) (by omega) (by omega) (by omega) (by omega)
    (dest.of_same (Same.trans (Same.trans (by rl_same) (f₂.same fun x l r ↦ by omega))
      (Same.trans (f₃.same fun x l r ↦ by omega) (by rl_same))))
    (runPairWords_of_same words₃ (by rl_same) (by omega))
    (by vr_read) (by vr_read)
    (by rw [hpre]; vr_read)
    (by vr_read (h _ _ b7 (by omega) (by omega)))
    (by vr_read (h _ _ cnt (by omega) (by omega)))) ?_
  rintro k₄ m₄ ⟨dest₄, -, -, -, -, -, -, keep₄, same₄, cost₄⟩
  have f₄ := pc_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (D ≤ x ∧ x < Dhi)) keep₄ same₄
    fun x h ↦ by omega
  have k151 : Holds m₄ 151 pos := pc_hold f₄ (by vr_read (h _ _ g151 (by omega) (by omega)))
    (by omega) (by omega)
  have k150 : Holds m₄ 150 (r + 1) := pc_hold f₄ (by vr_read (h _ _ g150 (by omega) (by omega)))
    (by omega) (by omega)
  have k159 : Holds m₄ 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) :=
    pc_hold f₄ (by vr_read c159) (by omega) (by omega)
  mstep addConstCell_spec k151
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read k150)
  refine ⟨dest₄.of_same (by rl_same), by vr_val, by vr_val, by vr_read k159, ?_, by omega⟩
  refine FrameOn.update (FrameOn.update ?_ (by omega) (by omega)) (by omega) (by omega)
  have F₀ : FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
      (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m
      (cellUpdate (cellUpdate (cellUpdate m 133 (.word (BitVec.ofNat w P))) 134
        (.word (BitVec.ofNat w t))) 135 (.word (BitVec.ofNat w lb))) := by vr_frame
  refine F₀.trans ((f₂.mono fun x h ↦ by omega).trans ((f₃.mono fun x h ↦ by omega).trans ?_))
  refine FrameOn.trans (m₂ := cellUpdate (cellUpdate (cellUpdate m₃ 132 (.word (BitVec.ofNat w D)))
    133 (.word (BitVec.ofNat w P))) 134 (.word (BitVec.ofNat w t))) (by vr_frame)
    (f₄.mono fun x h ↦ by omega)

@[expose] public def mgW74 (n lb D Dhi x : ℕ) : Prop :=
  (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 154 ∨ x = 155 ∨ (157 ≤ x ∧ x ≤ 160) ∨
    (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)

public theorem mgBody_spec {w n S pos ps t r P A B lb D Dhi R F bdv v : ℕ}
    {rowsA rowsB pre : List (List (ℕ × ℕ))} {ra rb out : List (ℕ × ℕ)} {m : Mem w}
    (big : 256 ≤ S) (Sfit : S + 4 * (n + 1) + 16 < 2 ^ w) (hpos : pos < n) (hv : v < n)
    (hps : ps ≤ pos) (hidx : pos - ps = t) (bdvFit : bdv < 2 ^ w)
    (lbLow : 256 ≤ lb) (layA : lb + 3 * (n + 1) ≤ A) (layB : lb + 3 * (n + 1) ≤ B)
    (Dlo : 256 ≤ D) (DhiLe : Dhi ≤ lb) (hiFit : lb + 3 * (n + 1) < 2 ^ w)
    (srcA : RowListBuild74 m A P rowsA) (srcB : RowListBuild74 m B P rowsB)
    (hiA : t < rowsA.length) (hiB : t < rowsB.length) (hra : rowsA[t] = ra)
    (hrb : rowsB[t] = rb) (hout : out = if bdv = 0 then ra else rb)
    (olen : out.length ≤ n + 1) (oc : CanonicalRuns out) (os : ∀ x ∈ out, x.2 ≤ R)
    (Rfit : R < 2 ^ w)
    (dest : RowListBuild74 m D P pre) (hpre : pre.length = t) (room : t < P)
    (win : D + P + 1 + 3 * (runsBefore pre pre.length + out.length) ≤ Dhi)
    (h150 : Holds m 150 (r + 1)) (h151 : Holds m 151 pos) (h152 : Holds m 152 ps)
    (h153 : Holds m 153 P) (h156 : Holds m 156 D) (h159 : Holds m 159 F) (h175 : Holds m 175 R)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (h236 : Holds m 236 lb) (h241 : Holds m 241 A)
    (h246 : Holds m 246 B)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v) (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv) :
    MemSpec mgBody m fun k m' ↦
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (mgW74 n lb D Dhi) m m' ∧ k ≤ 100 * out.length + 400 := by
  have fitA := srcA.2.1
  have fitB := srcB.2.1
  rw [mgBody_eq]
  refine MemSpec.bind (pcPrologue_spec big Sfit hpos hv hps cn cS h151 h152 cv cb) ?_
  rintro k₁ m₁ ⟨c160, c154, c155, f₁, rfl⟩
  rw [hidx] at c155
  have up : ∀ a x, Holds m a x → a < 2 ^ w → a ≠ 154 → a ≠ 155 → a ≠ 157 → a ≠ 158 → a ≠ 160 →
      Holds m₁ a x := fun a x h fa n1 n2 n3 n4 n5 ↦ pc_hold f₁ h fa (by omega)
  refine MemSpec.bind (mgSel_spec (A := A) (B := B) (by omega) bdvFit c154
    (up _ _ h241 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (up _ _ h246 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨c132, f₂, cost₂⟩
  have up2 : ∀ a x, Holds m a x → a < 2 ^ w → a ≠ 154 → a ≠ 155 → a ≠ 157 → a ≠ 158 → a ≠ 160 →
      a ≠ 132 → Holds m₂ a x := fun a x h fa n1 n2 n3 n4 n5 n6 ↦
    pc_hold f₂ (up a x h fa n1 n2 n3 n4 n5) fa n6
  have sA : Same A (A + P + 1 + 3 * runsBefore rowsA rowsA.length) m m₂ :=
    (f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)
  have sB : Same B (B + P + 1 + 3 * runsBefore rowsB rowsB.length) m m₂ :=
    (f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)
  have dest₂ : RowListBuild74 m₂ D P pre := dest.of_same
    ((f₁.same fun x l r ↦ by have := dest.2.1; omega).trans
      (f₂.same fun x l r ↦ by have := dest.2.1; omega))
  have tail : ∀ (X : ℕ) (rows : List (List (ℕ × ℕ))), lb + 3 * (n + 1) ≤ X →
      RowListBuild74 m₂ X P rows → ∀ hi : t < rows.length, rows[t] = out →
      Holds m₂ 132 X →
      MemSpec mgTail m₂ fun k m' ↦
        RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
        Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
          (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m₂ m' ∧
        k ≤ 100 * out.length + 300 := fun X rows lay src hi hrow c ↦
    mgTail_spec lbLow lay Dlo DhiLe hiFit (by omega) src hi hrow olen oc os Rfit dest₂ hpre room
      win c (up2 _ _ h150 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega))
      (up2 _ _ h151 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h153 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (pc_hold f₂ c155 (by omega) (by omega))
      (up2 _ _ h156 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h159 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h175 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (up2 _ _ h236 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have post : ∀ k m', (RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧
      Holds m' 151 (pos + 1) ∧ Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ (145 ≤ x ∧ x ≤ 151) ∨ x = 159 ∨
        (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨ (D ≤ x ∧ x < Dhi)) m₂ m' ∧
      k ≤ 100 * out.length + 300) →
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 150 r ∧ Holds m' 151 (pos + 1) ∧
      Holds m' 159 (if R ≠ 0 ∧ out ≠ [(0, R)] then 1 else F) ∧
      FrameOn (mgW74 n lb D Dhi) m m' ∧ 62 + (k₂ + k) ≤ 100 * out.length + 400 := by
    rintro k m' ⟨a1, a2, a3, a4, f, c⟩
    refine ⟨a1, a2, a3, a4, ?_, by omega⟩
    refine (f₁.mono fun x h ↦ ?_).trans ((f₂.mono fun x h ↦ ?_).trans (f.mono fun x h ↦ ?_))
    · unfold mgW74; omega
    · unfold mgW74; omega
    · unfold mgW74; omega
  by_cases hb : bdv = 0
  · simp only [hb, ↓reduceIte] at c132 hout
    subst hout
    exact MemSpec.mono (tail A rowsA layA (srcA.of_same sA) hiA hra c132) post
  · simp only [hb, ↓reduceIte] at c132 hout
    subst hout
    exact MemSpec.mono (tail B rowsB layB (srcB.of_same sB) hiB hrb c132) post

public theorem mgLoop_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (outA outB : Fin n → List (ℕ × ℕ)) {R D Dhi : ℕ}
    (shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ R) (hR : R ≤ n)
    (srcA : RowList74 m (slotBase74 n 4) (L.pieceRows74 p outA))
    (srcB : RowList74 m (slotBase74 n 9) (L.pieceRows74 p outB))
    (Dlo : 8 * seg n ≤ D)
    (win : D + (L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2)) ≤ Dhi)
    (DhiLe : Dhi ≤ regionBase n .leg)
    (c150 : Holds m 150 (L.piece p).card) (c151 : Holds m 151 (L.pieceStart p))
    (c152 : Holds m 152 (L.pieceStart p)) (c153 : Holds m 153 (L.piece p).card)
    (c156 : Holds m 156 D) (c159 : Holds m 159 0) (c175 : Holds m 175 R)
    (dest : RowListBuild74 m D (L.piece p).card []) :
    MemSpec (whileCell 150 mgBody) m fun k m' ↦
      RowList74 m' D (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v) ∧
      Holds m' 159 (nfFlag74 R (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v)) ∧
      FrameOn (mgW74 n (regionBase n .leg) D Dhi) m m' ∧
      k ≤ ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length +
        404 * (L.piece p).card + 3 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have e4 : slotBase74 n 4 = 17 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have PS := L.pieceStart_add_card_le p
  have valid := st.valid
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c236 : Holds m 236 (regionBase n .leg) := db .leg
  have c241 : Holds m 241 (slotBase74 n 4) := db (.slot 4)
  have c246 : Holds m 246 (slotBase74 n 9) := db (.slot 9)
  obtain ⟨-, bN, -⟩ := st.sizes
  set P := (L.piece p).card with hP
  set g : Fin n → List (ℕ × ℕ) := fun v ↦ if v ∈ L.bd then outB v else outA v with hg
  have lenA : (L.pieceRows74 p outA).length = P := L.pieceRows74_length p outA
  have lenB : (L.pieceRows74 p outB).length = P := L.pieceRows74_length p outB
  have lenG : (L.pieceRows74 p g).length = P := L.pieceRows74_length p g
  have lA : RowListBuild74 m (slotBase74 n 4) P (L.pieceRows74 p outA) := by
    have h : RowListBuild74 m (slotBase74 n 4) (L.pieceRows74 p outA).length
      (L.pieceRows74 p outA) := srcA
    rwa [lenA] at h
  have lB : RowListBuild74 m (slotBase74 n 9) P (L.pieceRows74 p outB) := by
    have h : RowListBuild74 m (slotBase74 n 9) (L.pieceRows74 p outB).length
      (L.pieceRows74 p outB) := srcB
    rwa [lenB] at h
  have fitA := lA.2.1
  have fitB := lB.2.1
  have glen : ∀ r ∈ L.pieceRows74 p g, r.length ≤ (n + 1) / 2 := by
    intro r hr
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    split_ifs with hh
    · have hv := (L.mem_piece).mpr ((valid.member_pieceOf_eq_iff p ⟨L.pieceStart p + t, hh⟩).mpr
        ⟨by show L.pieceStart p ≤ L.pieceStart p + t; omega,
          by show L.pieceStart p + t < L.pieceStart p + P; omega⟩)
      have h1 : (g (L.member ⟨L.pieceStart p + t, hh⟩)).length ≤ (R + 1) / 2 :=
        canonicalRuns_length_le (shape _ hv).1 (shape _ hv).2
      have h2 : (R + 1) / 2 ≤ (n + 1) / 2 := Nat.div_le_div_right (by omega)
      omega
    · simp
  have nhalf : (n + 1) / 2 ≤ n + 1 := Nat.div_le_self _ _
  refine MemSpec.mono (MemSpec.countdown (N := P)
    (cost := fun i ↦ step11Pc L p (fun v ↦ 100 * (g v).length + 400) (P - (i + 1)))
    (fun r m' ↦ r ≤ P ∧ Holds m' 150 r ∧ Holds m' 151 (L.pieceStart p + (P - r)) ∧
      RowListBuild74 m' D P ((L.pieceRows74 p g).take (P - r)) ∧
      Holds m' 159 (nfFlag74 R ((L.pieceRows74 p g).take (P - r))) ∧
      FrameOn (mgW74 n (regionBase n .leg) D Dhi) m m')
    (by omega) (fun r m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, c150, by simpa using c151, by simpa using dest, by simpa [nfFlag74_nil] using c159,
      FrameOn.refl _ _⟩) ?_
  · rintro r m₁ ⟨hr, h150, h151, dest1, h159, f1⟩
    have hpos : L.pieceStart p + (P - (r + 1)) < n := by omega
    have vPiece : L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ ∈ L.piece p := by
      rw [L.mem_piece]
      exact (valid.member_pieceOf_eq_iff p _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hrowA : (L.pieceRows74 p outA)[P - (r + 1)]'(by omega) =
        outA (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p outA]
    have hrowB : (L.pieceRows74 p outB)[P - (r + 1)]'(by omega) =
        outB (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p outB]
    have hrowG : (L.pieceRows74 p g)[P - (r + 1)]'(by omega) =
        g (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p g]
    have cv : Holds m (regionBase n .staticData + 3 * (n + 1) + (L.pieceStart p + (P - (r + 1)))
        + 16) (L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩) :=
      static74_member16 st ⟨L.pieceStart p + (P - (r + 1)), hpos⟩
    obtain ⟨v, hvdef⟩ : ∃ v, L.member ⟨L.pieceStart p + (P - (r + 1)), hpos⟩ = v := ⟨_, rfl⟩
    rw [hvdef] at vPiece hrowA hrowB hrowG cv
    have cb := static74_bdIdx16 st v
    have bdLe := bdIndexSucc_le74 L v
    have vLt := v.isLt
    have hout : g v = if L.bdIndexSucc v = 0 then outA v else outB v := by
      rw [hg]
      by_cases hm : v ∈ L.bd
      · have := L.bdIndexSucc_pos_iff.mpr hm
        have hne : L.bdIndexSucc v ≠ 0 := by omega
        simp only [hm, hne, ↓reduceIte]
      · have h0 : L.bdIndexSucc v = 0 := by
          by_contra h
          exact hm (L.bdIndexSucc_pos_iff.mp (Nat.pos_of_ne_zero h))
        simp only [hm, h0, ↓reduceIte]
    have preLen : ((L.pieceRows74 p g).take (P - (r + 1))).length = P - (r + 1) := by
      rw [List.length_take, lenG]
      omega
    have lens1 : ∀ x ∈ (L.pieceRows74 p g).take (P - (r + 1)), x.length ≤ (n + 1) / 2 :=
      fun x hx ↦ glen x (List.mem_of_mem_take hx)
    have rbLe : runsBefore ((L.pieceRows74 p g).take (P - (r + 1)))
        ((L.pieceRows74 p g).take (P - (r + 1))).length ≤ (P - (r + 1)) * ((n + 1) / 2) := by
      rw [runsBefore_length]
      have := pc_sum_lengths_le ((n + 1) / 2) _ lens1
      rw [preLen] at this
      exact this
    have gLen : (g v).length ≤ (n + 1) / 2 := by
      rw [← hrowG]; exact glen _ (List.getElem_mem _)
    have mulLe : (P - (r + 1) + 1) * ((n + 1) / 2) ≤ P * ((n + 1) / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    have up : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n →
        ¬ mgW74 n (regionBase n .leg) D Dhi a → Holds m₁ a x :=
      fun a x h fa wa ↦ pc_hold f1 h fa wa
    refine MemSpec.mono (mgBody_spec (n := n) (t := P - (r + 1)) (r := r) (P := P)
      (A := slotBase74 n 4) (B := slotBase74 n 9) (lb := regionBase n .leg) (D := D) (Dhi := Dhi)
      (R := R) (F := nfFlag74 R ((L.pieceRows74 p g).take (P - (r + 1)))) (v := v)
      (rowsA := L.pieceRows74 p outA) (rowsB := L.pieceRows74 p outB)
      (pre := (L.pieceRows74 p g).take (P - (r + 1))) (out := g v)
      (by omega) (by omega) hpos vLt (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (lA.of_same (f1.same fun x l r ↦ by unfold mgW74; omega))
      (lB.of_same (f1.same fun x l r ↦ by unfold mgW74; omega))
      (by omega) (by omega) hrowA hrowB hout (by omega) (by rw [hg]; exact (shape v vPiece).1)
      (by rw [hg]; exact (shape v vPiece).2) (by omega) dest1 preLen (by omega) (by omega)
      h150 h151 (up _ _ c152 (by omega) (by unfold mgW74; omega))
      (up _ _ c153 (by omega) (by unfold mgW74; omega))
      (up _ _ c156 (by omega) (by unfold mgW74; omega)) h159
      (up _ _ c175 (by omega) (by unfold mgW74; omega))
      (up _ _ cn (by omega) (by unfold mgW74; omega))
      (up _ _ cS (by omega) (by unfold mgW74; omega))
      (up _ _ c236 (by omega) (by unfold mgW74; omega))
      (up _ _ c241 (by omega) (by unfold mgW74; omega))
      (up _ _ c246 (by omega) (by unfold mgW74; omega))
      (up _ _ cv (by omega) (by unfold mgW74; omega))
      (up _ _ cb (by omega) (by unfold mgW74; omega))) ?_
    rintro k m₂ ⟨dest2, c150', c151', c159', f2, cost2⟩
    have takeEq : (L.pieceRows74 p g).take (P - r) =
        (L.pieceRows74 p g).take (P - (r + 1)) ++ [g v] := by
      rw [show P - r = P - (r + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega),
        hrowG]
    refine ⟨⟨by omega, c150', ?_, by rw [takeEq]; exact dest2, ?_, f1.trans f2⟩, ?_⟩
    · rw [show L.pieceStart p + (P - r) = L.pieceStart p + (P - (r + 1)) + 1 by omega]
      exact c151'
    · rw [takeEq, nfFlag74_snoc]
      exact c159'
    · show k ≤ step11Pc L p _ (P - (r + 1))
      simp only [step11Pc, hpos, ↓reduceDIte, hvdef]
      exact cost2
  · rintro k m' ⟨⟨-, -, -, dest', f159, f'⟩, hk⟩
    have e : (L.pieceRows74 p g).take (P - 0) = L.pieceRows74 p g := by
      rw [Nat.sub_zero]
      exact List.take_of_length_le (by rw [lenG])
    rw [e] at dest' f159
    refine ⟨?_, f159, f', ?_⟩
    · show RowListBuild74 m' D (L.pieceRows74 p g).length _
      rw [lenG]
      exact dest'
    · rw [pc_sum valid p, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hk
      show k ≤ ∑ v ∈ L.piece p, 100 * (g v).length + 404 * P + 3
      omega

end merge

section types
variable {n : ℕ}

@[expose] public def stepType74 : RoundConversion → ℕ
  | .oldToSearch t => t
  | .searchToTyped t => t
  | .previousToAuxiliary t => t
  | .typedToAuxiliary t => t
  | .auxiliaryToCumulative t => t
  | .oldToBoundary _ => 0
  | .boundaryToCumulative _ => 0

public theorem stepType74_typeSteps {t : ℕ} {step : RoundConversion} (h : step ∈ typeSteps74 t) :
    stepType74 step = t := by
  simp only [typeSteps74, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

@[expose] public def TypesDone74 (Kof : ℕ → RoundConsts74) (cU : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) (p : Fin L.count) (d : ℕ) (conv : RoundConversion → ConvRun74 ctx L p)
    (q : ℕ → Q5Run74 n) (uc : ℕ → Fin n → ℕ) : Prop :=
  (∀ i < d, ∀ step ∈ typeSteps74 (i + 1), step ≠ .previousToAuxiliary 1 →
    (conv step).Ok j (view74Draw ctx j raw) step) ∧
  (0 < d → conv (.previousToAuxiliary 1) = ConvRun74.empty) ∧
  (∀ i < d, (q i).Ok (Kof n) ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
    (viewOrder74 ctx j raw (.search (i + 1))) (i + 1) p
    (∑ v ∈ L.piece p, (convOut74 (conv (.oldToSearch (i + 1))) (.oldToSearch (i + 1))
      true v).length)) ∧
  (∀ i < d, ∀ v ∈ L.piece p \ L.bd, uc i v ≤ cU *
    ((convOut74 (conv (.previousToAuxiliary (i + 1))) (.previousToAuxiliary (i + 1))
      true v).length +
    (convOut74 (conv (.typedToAuxiliary (i + 1))) (.typedToAuxiliary (i + 1))
      true v).length + 1))

@[expose] public def typeCost74 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    (conv : RoundConversion → ConvRun74 ctx L p) (q : ℕ → Q5Run74 n) (uc : ℕ → Fin n → ℕ)
    (i : ℕ) : ℕ :=
  ((typeSteps74 (i + 1)).map fun step ↦ (conv step).cost).sum + (q i).cost +
    ∑ v ∈ L.piece p \ L.bd, uc i v

@[expose] public def CumOk74 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (d : ℕ) (crow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) : Prop :=
  RowList74 m (slotBase74 n (cumSlot74 d)) (L.pieceRows74 p crow) ∧
  (∀ v ∈ L.piece p \ L.bd, CanonicalRuns (crow v) ∧
    (∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
    LocalRuns (viewOrder74 ctx j raw (.cumulative d)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative d) v) (crow v)) ∧
  (∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
    ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
  (∀ v ∈ L.piece p ∩ L.bd, crow v = [])

@[expose] public def typesW74 (n a : ℕ) : Prop := typeW74 n a ∨ a = 182 ∨ a = 183

public theorem pc_static {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (st : Static74 m ctx L) (f : FrameOn W m m')
    (hW : ∀ a, W a → a < 192 ∨ a = 208 ∨ (256 ≤ a ∧ a < seg n) ∨ 5 * seg n ≤ a) :
    Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := segments_fit n
  have low := low_le_seg n
  refine st.of_frameOn (by omega) f (fun i h1 h2 h3 hw ↦ ?_) (fun i h1 h2 hw ↦ ?_)
    (fun i h1 h2 hw ↦ ?_)
  · have := hW i hw
    unfold low74Dir at h1
    unfold cstackBase at h2
    unfold dir74Ans at h3
    omega
  · have := hW i hw
    omega
  · have := hW i hw
    omega

public theorem typesW74_ok (n a : ℕ) (h : typesW74 n a) :
    a < 192 ∨ a = 208 ∨ (256 ≤ a ∧ a < seg n) ∨ 5 * seg n ≤ a := by
  unfold typesW74 typeW74 at h
  omega

public theorem typesBody_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cU cgT : ℕ}
    (hT : Round74TypeSpec typeProg Kof cU cgT) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    {i r : ℕ} (npos : 0 < n) (hi : i < ctx.σ) (hp : p ∈ largePieces74 ctx L)
    (st : Static74 m ctx L) (vr : ViewsReady74 ctx j raw m) (vf : ViewFacts74 ctx j raw)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
      (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (prow v))
    {conv : RoundConversion → ConvRun74 ctx L p} {q : ℕ → Q5Run74 n} {uc : ℕ → Fin n → ℕ}
    {crow : Fin n → List (ℕ × ℕ)} (done : TypesDone74 Kof cU ctx L raw j p i conv q uc)
    (cum : CumOk74 ctx L raw j p i crow m)
    (c178 : Holds m 178 p) (c181 : Holds m 181 Sb) (c182 : Holds m 182 (i + 1))
    (c183 : Holds m 183 (r + 1)) :
    MemSpec (.seq typeProg (.seq (addConstCell 182 182 1) (subConstCell 183 183 1))) m
      fun k m' ↦ ∃ (conv' : RoundConversion → ConvRun74 ctx L p) (q' : ℕ → Q5Run74 n)
        (uc' : ℕ → Fin n → ℕ),
        TypesDone74 Kof cU ctx L raw j p (i + 1) conv' q' uc' ∧
        CumOk74 ctx L raw j p (i + 1) (convOut74 (conv' (.auxiliaryToCumulative (i + 1)))
          (.auxiliaryToCumulative (i + 1)) true) m' ∧
        (∀ i' < i, typeCost74 conv' q' uc' i' = typeCost74 conv q uc i') ∧
        k ≤ typeCost74 conv' q' uc' i + cgT * (n + 1) + 12 ∧
        Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
        RowList74 m' Sb (L.pieceRows74 p prow) ∧ Holds m' 178 p ∧ Holds m' 181 Sb ∧
        Holds m' 182 (i + 1 + 1) ∧ Holds m' 183 r ∧ FrameOn (typesW74 n) m m' := by
  have hbig := word_big n
  obtain ⟨clist, cint, ccan, cbd⟩ := cum
  refine MemSpec.bind (hT ctx L raw j i p Sb prow crow m npos hi hp st vr vf bLo bHi plist pfacts
    clist cint cbd c178 c182 c181) ?_
  rintro k₁ m₁ ⟨cv, qv, uv, okT, emptyT, qT, ucT, cumList', cumLR', cumCan', cumBd', plist',
    st₁, vr₁, fT, costT⟩
  have fT' : FrameOn (typesW74 n) m m₁ := fT.mono fun a h ↦ by
    unfold typesW74 typeW74
    unfold ctl74ConvStep ctl74ConvClass cstackBase at h
    have e1 : regionBase n .sort = 7 * seg n := rfl
    have e2 : regionBase n .views = 8 * seg n := rfl
    have e3 : regionBase n .piece = 11 * seg n := rfl
    have e4 : segBase n 27 = 27 * seg n := rfl
    omega
  have keep : ∀ a x, Holds m a x → 176 ≤ a → a < 185 → Holds m₁ a x := fun a x h l u ↦
    pc_hold fT h (by omega) (by
      have e1 : regionBase n .sort = 7 * seg n := rfl
      have e3 : regionBase n .piece = 11 * seg n := rfl
      have low := low_le_seg n
      unfold ctl74ConvStep ctl74ConvClass cstackBase
      omega)
  mstep addConstCell_spec (keep _ _ c182 (by omega) (by omega))
  mlast subConstCell_spec (a := r + 1) (k := 1) (by vr_read (keep _ _ c183 (by omega) (by omega)))
  have f₂ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m₁ (cellUpdate (cellUpdate m₁ 182
      (.word (BitVec.ofNat (wordWidth 96 n) (i + 1 + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := by vr_frame
  set conv' : RoundConversion → ConvRun74 ctx L p :=
    fun step ↦ if stepType74 step = i + 1 then cv step else conv step with hconv'
  have cE : ∀ step ∈ typeSteps74 (i + 1), conv' step = cv step := fun step hs ↦ by
    simp only [hconv', stepType74_typeSteps hs, ↓reduceIte]
  have cO : ∀ i' < i, ∀ step ∈ typeSteps74 (i' + 1), conv' step = conv step :=
    fun i' hi' step hs ↦ by
      simp only [hconv', stepType74_typeSteps hs]
      rw [ite_eq_right (by omega)]
  have mem : ∀ t, RoundConversion.oldToSearch t ∈ typeSteps74 t ∧
      RoundConversion.previousToAuxiliary t ∈ typeSteps74 t ∧
      RoundConversion.typedToAuxiliary t ∈ typeSteps74 t ∧
      RoundConversion.auxiliaryToCumulative t ∈ typeSteps74 t := fun t ↦ by
    simp [typeSteps74]
  refine ⟨conv', Function.update q i qv, Function.update uc i uv, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    pc_static st₁ f₂ (fun a h ↦ by omega), ?_, ?_, ?_, ?_, by vr_val, by vr_val, ?_⟩
  · intro i' hi' step hs hne
    by_cases h : i' < i
    · rw [cO i' h step hs]
      exact done.1 i' h step hs hne
    · have e : i' = i := by omega
      subst e
      rw [cE step hs]
      exact okT step hs hne
  · intro _
    by_cases h0 : i = 0
    · subst h0
      rw [cE _ (mem 1).2.1]
      exact emptyT rfl
    · have e : conv' (.previousToAuxiliary 1) = conv (.previousToAuxiliary 1) :=
        ite_eq_right (show ¬ (stepType74 (.previousToAuxiliary 1) = i + 1) by
          simp only [stepType74]; omega)
      rw [e]
      exact done.2.1 (by omega)
  · intro i' hi'
    by_cases h : i' < i
    · rw [Function.update_of_ne (by omega), cO i' h _ (mem _).1]
      exact done.2.2.1 i' h
    · have e : i' = i := by omega
      subst e
      rw [Function.update_self, cE _ (mem _).1]
      exact qT
  · intro i' hi' v hv
    by_cases h : i' < i
    · rw [Function.update_of_ne (by omega), cO i' h _ (mem _).2.1, cO i' h _ (mem _).2.2.1]
      exact done.2.2.2 i' h v hv
    · have e : i' = i := by omega
      subst e
      rw [Function.update_self, cE _ (mem _).2.1, cE _ (mem _).2.2.1]
      exact ucT v hv
  · rw [cE _ (mem _).2.2.2]
    have sm : Same (slotBase74 n (cumSlot74 (i + 1))) (slotBase74 n (cumSlot74 (i + 1)) + seg n)
        m₁ (cellUpdate (cellUpdate m₁ 182 (.word (BitVec.ofNat (wordWidth 96 n) (i + 1 + 1)))) 183
          (.word (BitVec.ofNat (wordWidth 96 n) (r + 1 - 1)))) := f₂.same fun a l u h ↦ by
      have low := low_le_seg n
      have := cumSlot74_base n (i + 1)
      omega
    refine ⟨cumList'.of_same (sm.mono le_rfl ?_), fun v hv ↦ ⟨(cumCan' v
      (Finset.mem_sdiff.mp hv).1).1, (cumCan' v (Finset.mem_sdiff.mp hv).1).2, cumLR' v hv⟩,
      cumCan', cumBd'⟩
    exact Nat.add_le_add_left (type74_cells st₁ cumCan') _
  · intro i' hi'
    unfold typeCost74
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have e : (typeSteps74 (i' + 1)).map (fun step ↦ (conv' step).cost) =
        (typeSteps74 (i' + 1)).map (fun step ↦ (conv step).cost) :=
      List.map_congr_left fun step hs ↦ congrArg ConvRun74.cost (cO i' hi' step hs)
    rw [e]
  · unfold typeCost74
    rw [Function.update_self, Function.update_self]
    have e : (typeSteps74 (i + 1)).map (fun step ↦ (conv' step).cost) =
        (typeSteps74 (i + 1)).map (fun step ↦ (cv step).cost) :=
      List.map_congr_left fun step hs ↦ congrArg ConvRun74.cost (cE step hs)
    rw [e]
    omega
  · have vv : regionBase n .views = 8 * seg n := rfl
    have low := low_le_seg n
    exact type74_viewsReady st.sigma_eq.le vr₁ (f₂.same fun a l u h ↦ by omega)
  · have bw := bank74_window n j
    have pv : regionBase n .piece = 11 * seg n := rfl
    have low := low_le_seg n
    exact plist'.of_same (f₂.same fun a l u h ↦ by unfold bankTable74 at bLo; omega)
  · vr_read (keep _ _ c178 (by omega) (by omega))
  · vr_read (keep _ _ c181 (by omega) (by omega))
  · exact fT'.trans (f₂.mono fun a h ↦ by unfold typesW74; omega)

@[expose] public noncomputable def emptyData74 {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} : (RoundConversion → ConvRun74 ctx L p) × (ℕ → Q5Run74 n) ×
      (ℕ → Fin n → ℕ) :=
  (fun _ ↦ ConvRun74.empty, fun _ ↦ ⟨0, 0, fun _ ↦ []⟩, fun _ _ ↦ 0)

public theorem typesLoop_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cU cgT : ℕ}
    (hT : Round74TypeSpec typeProg Kof cU cgT) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ largePieces74 ctx L)
    (st : Static74 m ctx L) (vr : ViewsReady74 ctx j raw m) (vf : ViewFacts74 ctx j raw)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
      (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (prow v))
    (cum0 : CumOk74 ctx L raw j p 0 (fun _ ↦ []) m)
    (c178 : Holds m 178 p) (c181 : Holds m 181 Sb) (c182 : Holds m 182 1)
    (c183 : Holds m 183 ctx.σ) :
    MemSpec (whileCell 183 (.seq typeProg (.seq (addConstCell 182 182 1)
      (subConstCell 183 183 1)))) m fun k m' ↦
      ∃ (conv : RoundConversion → ConvRun74 ctx L p) (q : ℕ → Q5Run74 n) (uc : ℕ → Fin n → ℕ),
        TypesDone74 Kof cU ctx L raw j p ctx.σ conv q uc ∧
        CumOk74 ctx L raw j p ctx.σ (convOut74 (conv (.auxiliaryToCumulative ctx.σ))
          (.auxiliaryToCumulative ctx.σ) true) m' ∧
        k ≤ ((List.range ctx.σ).map (typeCost74 conv q uc)).sum +
          (cgT * (n + 1) + 16) * ctx.σ + 3 ∧
        Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧
        RowList74 m' Sb (L.pieceRows74 p prow) ∧ Holds m' 178 p ∧ Holds m' 181 Sb ∧
        FrameOn (typesW74 n) m m' := by
  have hbig := word_big n
  have σ36 := st.sigma_eq
  set K := cgT * (n + 1) + 16 with hK
  refine MemSpec.mono (MemSpec.whileCell_acc (N := ctx.σ) (a := 0)
    (fun r m' a ↦ r ≤ ctx.σ ∧ Holds m' 183 r ∧ Holds m' 182 (ctx.σ - r + 1) ∧
      Static74 m' ctx L ∧ ViewsReady74 ctx j raw m' ∧ RowList74 m' Sb (L.pieceRows74 p prow) ∧
      Holds m' 178 p ∧ Holds m' 181 Sb ∧ FrameOn (typesW74 n) m m' ∧
      ∃ (conv : RoundConversion → ConvRun74 ctx L p) (q : ℕ → Q5Run74 n) (uc : ℕ → Fin n → ℕ)
        (crow : Fin n → List (ℕ × ℕ)),
        TypesDone74 Kof cU ctx L raw j p (ctx.σ - r) conv q uc ∧
        CumOk74 ctx L raw j p (ctx.σ - r) crow m' ∧
        (0 < ctx.σ - r → crow = convOut74 (conv (.auxiliaryToCumulative (ctx.σ - r)))
          (.auxiliaryToCumulative (ctx.σ - r)) true) ∧
        a ≤ ((List.range (ctx.σ - r)).map (typeCost74 conv q uc)).sum + K * (ctx.σ - r))
    (by omega) (fun r m' a h ↦ ⟨by omega, h.2.1⟩) ?_ ?_) ?_
  · rintro r m₁ a ⟨hr, h183, h182, st₁, vr₁, pl₁, h178, h181, f₁, conv, q, uc, crow, done,
      cum, crowEq, ha⟩
    have e1 : ctx.σ - (r + 1) + 1 = ctx.σ - r := by omega
    refine MemSpec.mono (typesBody_spec (i := ctx.σ - (r + 1)) (r := r) hT npos (by omega) hp
      st₁ vr₁ vf bLo bHi pl₁ pfacts done cum h178 h181 h182 h183) ?_
    rintro k m₂ ⟨conv', q', uc', done', cum', costEq, cost, st₂, vr₂, pl₂, h178', h181',
      h182', h183', f₂⟩
    rw [e1] at done' cum'
    have h182'' : Holds m₂ 182 (ctx.σ - r + 1) := by
      rw [show ctx.σ - r + 1 = ctx.σ - (r + 1) + 1 + 1 by omega]
      exact h182'
    refine ⟨by omega, h183', h182'', st₂, vr₂, pl₂, h178', h181', f₁.trans f₂, conv', q', uc', _, done', cum',
      fun _ ↦ rfl, ?_⟩
    have sumEq : ((List.range (ctx.σ - (r + 1))).map (typeCost74 conv' q' uc')).sum =
        ((List.range (ctx.σ - (r + 1))).map (typeCost74 conv q uc)).sum := by
      congr 1
      exact List.map_congr_left fun i hi ↦ costEq i (List.mem_range.mp hi)
    rw [← e1, List.range_succ, List.map_append, List.sum_append, sumEq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : K * (ctx.σ - (r + 1) + 1) = K * (ctx.σ - (r + 1)) + K := by ring
    omega
  · refine ⟨le_rfl, c183, by simpa using c182, st, vr, plist, c178, c181, FrameOn.refl _ _,
      (fun _ ↦ ConvRun74.empty), (fun _ ↦ (⟨0, 0, fun _ ↦ []⟩ : Q5Run74 n)), (fun _ _ ↦ 0),
      (fun _ ↦ ([] : List (ℕ × ℕ))), ?_, by simpa using cum0,
      (fun h ↦ by omega), (by simp)⟩
    rw [Nat.sub_self]
    exact ⟨fun i hi ↦ absurd hi (by omega), fun h ↦ absurd h (by omega),
      fun i hi ↦ absurd hi (by omega), fun i hi ↦ absurd hi (by omega)⟩
  · rintro k m' ⟨a', ⟨-, -, -, st', vr', pl', h178', h181', f', conv, q, uc, crow, done, cum,
      crowEq, ha⟩, hk⟩
    rw [Nat.sub_zero] at done cum crowEq ha
    rw [crowEq (by have := ctx.sigmaPos; omega)] at cum
    exact ⟨conv, q, uc, done, cum, by omega, st', vr', pl', h178', h181', f'⟩

end types

section init
variable {n : ℕ}

public theorem pieceRows74_nil (L : StaticData74 n) (p : Fin L.count) :
    L.pieceRows74 p (fun _ ↦ []) = List.replicate (L.piece p).card [] := by
  unfold StaticData74.pieceRows74
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

public theorem cumOk74_zero {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {p : Fin L.count} {m : Mem (wordWidth 96 n)}
    (h : RowList74 m (slotBase74 n 4) (L.pieceRows74 p (fun _ ↦ []))) :
    CumOk74 ctx L raw j p 0 (fun _ ↦ []) m := by
  refine ⟨h, fun v _ ↦ ⟨⟨by simp, by simp⟩, by simp, ?_⟩, fun v _ ↦ ⟨⟨by simp, by simp⟩, by simp⟩,
    fun _ _ ↦ rfl⟩
  unfold LocalRuns clipRow74
  simp [runSet]

public theorem pcInit_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (c178 : Holds m 178 p) :
    MemSpec pcInit m fun k m' ↦
      RowList74 m' (slotBase74 n 4) (L.pieceRows74 p (fun _ ↦ [])) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨
        (slotBase74 n 4 ≤ x ∧ x < slotBase74 n 4 + (L.piece p).card + 1)) m m' ∧
      k ≤ 110 * ((L.piece p).card + 1) := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have e4 : slotBase74 n 4 = 17 * seg n := rfl
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c241 : Holds m 241 (slotBase74 n 4) := db (.slot 4)
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  set P := (L.piece p).card with hP
  have rpz : Holds m (regionBase n .staticData + 8 * (n + 1) + p + 16) P := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 8 * (n + 1) + p + 16 by ring] at this
  unfold pcInit
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 8) (a := regionBase n .staticData) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := regionBase n .staticData + 8 * (n + 1)) (b := p)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := regionBase n .staticData + 8 * (n + 1) + p)
    (dst := 150) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 150) (dst := 133) (by cell_read)
  mstep copyWordCell_spec (src := 241) (dst := 132) (by cell_read)
  refine MemSpec.bind (rowListInit_spec (C := 128) (b := slotBase74 n 4) (k := P) (by omega)
    (by omega) (by cell_read) (by cell_read)) ?_
  rintro k₁ m₁ ⟨init, b4, k5, i6, keep₁, same₁, rfl⟩
  have f₁ := pc_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
    (slotBase74 n 4 ≤ x ∧ x < slotBase74 n 4 + 1)) keep₁ same₁ fun x h ↦ by omega
  have h150 : Holds m₁ 150 P := pc_hold f₁ (by vr_read) (by omega) (by omega)
  mstep storeConstCell_spec (k := 140) (dst := 135)
  mstep storeConstCell_spec (k := 0) (dst := 136)
  refine MemSpec.mono (MemSpec.countdown_const (c := 100) (N := P)
    (fun r m' ↦ r ≤ P ∧ Holds m' 150 r ∧ Holds m' 132 (slotBase74 n 4) ∧ Holds m' 133 P ∧
      Holds m' 134 (P - r) ∧ Holds m' 135 140 ∧ Holds m' 136 0 ∧
      RowListBuild74 m' (slotBase74 n 4) P (List.replicate (P - r) []) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 140) ∨ x = 150 ∨
        (slotBase74 n 4 ≤ x ∧ x < slotBase74 n 4 + P + 1)) m₁ m')
    (by omega) (fun r m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, by vr_read h150, by vr_read b4, by vr_read k5, by rw [Nat.sub_self]; vr_read i6,
      by vr_read, by vr_read, by rw [Nat.sub_self]; exact init.of_same (by rl_same),
      by vr_frame⟩) ?_
  · rintro r m₂ ⟨hr, h150', h132, h133, h134, h135, h136, lst, f₂⟩
    have rb : runsBefore (List.replicate (P - (r + 1)) ([] : List (ℕ × ℕ)))
        (List.replicate (P - (r + 1)) ([] : List (ℕ × ℕ))).length = 0 := by
      rw [runsBefore_length]
      simp
    refine MemSpec.bind (rowListAppend_spec_below (C := 128) (s := 140) (b := slotBase74 n 4)
      (k := P) (rows := List.replicate (P - (r + 1)) []) (row := []) (by omega) (by simp; omega)
      (by simp; omega) (by rw [rb]; simp; omega) lst trivial h132 h133
      (by rw [List.length_replicate]; exact h134) h135 (by simpa using h136)) ?_
    rintro k m₃ ⟨lst₃, -, d4, d5, d6, d7, d8, keep₃, same₃, cost₃⟩
    simp only [List.length_nil, List.length_replicate] at cost₃ d6 d8 keep₃
    have rb' : runsBefore (List.replicate (P - (r + 1)) ([] : List (ℕ × ℕ))) (P - (r + 1)) = 0 := by
      simpa using rb
    have f₃ := pc_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
      (slotBase74 n 4 ≤ x ∧ x < slotBase74 n 4 + P + 1)) keep₃ same₃ fun x h ↦ by omega
    have g150 : Holds m₃ 150 (r + 1) := pc_hold f₃ h150' (by omega) (by omega)
    mlast subConstCell_spec (a := r + 1) (k := 1) g150
    refine ⟨⟨by omega, by vr_val, by vr_read d4, by vr_read d5, ?_, by vr_read d7, by vr_read d8,
      ?_, ?_⟩, by omega⟩
    · have e : P - r = P - (r + 1) + 1 := by omega
      rw [e]
      vr_read d6
    · have e : List.replicate (P - r) ([] : List (ℕ × ℕ)) =
          List.replicate (P - (r + 1)) [] ++ [[]] := by
        rw [show P - r = P - (r + 1) + 1 by omega, List.replicate_succ']
      rw [e]
      exact lst₃.of_same (by rl_same)
    · refine (f₂.trans (f₃.mono fun x h ↦ by omega)).update (by omega) (by omega)
  · rintro k m' ⟨⟨-, -, -, -, -, -, -, lst, f'⟩, hk⟩
    rw [Nat.sub_zero] at lst
    refine ⟨?_, ?_, by omega⟩
    · rw [pieceRows74_nil]
      show RowListBuild74 m' (slotBase74 n 4) (List.replicate P []).length _
      rw [List.length_replicate]
      exact lst
    · refine FrameOn.trans (m₂ := m₁) ?_ ((f'.mono fun x h ↦ by omega).trans ?_)
      · exact FrameOn.trans (by vr_frame) (f₁.mono fun x h ↦ by omega)
      · exact FrameOn.refl _ _

end init

section calls
variable {n : ℕ}

public theorem pcConvCall {convProg : Stmt} {cgC : ℕ} (hC : Round74ConvSpec convProg cgC)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {step : RoundConversion} {p : Fin L.count} {src : Region74} {dst : Fin 10} {Ssrc : ℕ}
    {rowIn : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    {s v1 v2 srcCell dstCell code : ℕ}
    (hs : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1)
    (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L) (vr : ViewsReady74 ctx j raw m)
    (vf : ViewFacts74 ctx j raw) (hsrc : ConvSource74 j src dst)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ sel74 L step p, LocalRuns (viewOrder74 ctx j raw step.views.1)
      (pieceGround74 ctx L p) (movedRow74 ctx L j p step v) (rowIn v))
    (c178 : Holds m 178 p) (cS : Holds m srcCell Ssrc) (cD : Holds m dstCell (slotBase74 n dst))
    (hsc : srcCell < 185 ∨ (190 < srcCell ∧ srcCell < 256))
    (hdc : dstCell < 185 ∨ (190 < dstCell ∧ dstCell < 256))
    (eS : s = stepIdx74 step) (eV1 : v1 = viewIdx74 step.views.1)
    (eV2 : v2 = viewIdx74 step.views.2) (eC : code = classCode74 step.centerClass)
    (small : s < 256 ∧ v1 < 256 ∧ v2 < 256 ∧ code < 256) :
    MemSpec (.seq (pcConvSet s v1 v2 srcCell dstCell code) convProg) m fun k m' ↦
      ∃ c : ConvRun74 ctx L p, TypeConvOut74 ctx L raw j step p dst c m' ∧
        c.rowIn false = rowIn ∧ Static74 m' ctx L ∧ FrameOn (convW74 n dst) m m' ∧
        k ≤ c.cost + cgC + 20 := by
  have hbig := word_big n
  have low := low_le_seg n
  obtain ⟨-, hsv, -⟩ := convSource_place n j hsrc
  have vv : regionBase n .views = 8 * seg n := rfl
  refine MemSpec.bind (pcConvSet_spec (by omega) hsc hdc cS cD small) ?_
  rintro k₁ m₁ ⟨h185, h186, h187, h188, h189, h190, f₁, rfl⟩
  have sub₁ : ∀ a, (fun a ↦ 185 ≤ a ∧ a ≤ 190) a → typeW74 n a :=
    fun a h ↦ by beta_reduce at h; unfold typeW74; omega
  have st₁ := type74_static st f₁ sub₁
  have vr₁ := type74_viewsReady st.sigma_eq.le vr
    (((type74_mid f₁ sub₁).1).mono le_rfl (by
      have pv : regionBase n .piece = 11 * seg n := rfl
      omega))
  have list₁ := rowList_frame f₁ list fun a l u h ↦ by omega
  have c178₁ : Holds m₁ 178 p := holds_frame f₁ c178 (by omega) (by omega)
  refine MemSpec.mono (hC ctx L raw j step p src dst Ssrc rowIn m₁ hs hne hp st₁ vr₁ vf hsrc
    srcLo srcHi list₁ canon lr c178₁ (by rw [← eS]; exact h185) (by rw [← eV1]; exact h186)
    (by rw [← eV2]; exact h187) h188 h189 (by rw [← eC]; exact h190)) ?_
  rintro k₂ m₂ ⟨c, ok, rin, -, out, cn, lr2, scr, r175, st₂, f₂, hk⟩
  refine ⟨c, ⟨ok, out, cn, lr2, scr, r175⟩, rin, st₂, ?_, by omega⟩
  refine (f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_)
  · beta_reduce at h
    unfold convW74
    omega
  · beta_reduce at h
    unfold convW74
    omega

public theorem iteZeroWrites {w slot : ℕ} {x y : Stmt} {m : Mem w} {k₀ : ℕ} {m₀ : Mem w}
    (cell : m (BitVec.ofNat w slot) = some (.word 0)) (hx : MemSpec x m (Writes k₀ m₀))
    (fits : slot < 2 ^ w := by omega) : MemSpec (iteCell slot x y) m (Writes (k₀ + 4) m₀) :=
  MemSpec.iteCell_zero cell (MemSpec.mono hx fun _ _ h ↦ ⟨by rw [h.1], h.2⟩) fits

public theorem iteNonzeroWrites {w slot : ℕ} {x y : Stmt} {m : Mem w} {k₀ : ℕ} {m₀ : Mem w}
    {v : BitVec w} (cell : m (BitVec.ofNat w slot) = some (.word v)) (nz : v ≠ 0)
    (hy : MemSpec y m (Writes k₀ m₀)) (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m (Writes (k₀ + 3) m₀) :=
  MemSpec.iteCell_nonzero cell nz (MemSpec.mono hy fun _ _ h ↦ ⟨by rw [h.1], h.2⟩) fits

public theorem mgBank_spec {m : Mem (wordWidth 96 n)} {j c p PB NB : ℕ}
    (hj : j < 2 ^ wordWidth 96 n) (fitc : NB + c < 2 ^ wordWidth 96 n)
    (fitc' : PB + c < 2 ^ wordWidth 96 n) (fitp : NB + p < 2 ^ wordWidth 96 n)
    (fitp' : PB + p < 2 ^ wordWidth 96 n) (lowP : 256 ≤ PB) (lowN : 256 ≤ NB)
    (c176 : Holds m 176 j) (c178 : Holds m 178 p) (c180 : Holds m 180 c) (c233 : Holds m 233 PB)
    (c234 : Holds m 234 NB) :
    MemSpec mgBank m fun k m' ↦
      Holds m' 156 ((if (j + 1) % 2 = 0 then PB else NB) + c) ∧
      Holds m' ((if (j + 1) % 2 = 0 then PB else NB) + p) c ∧
      FrameOn (fun a ↦ (154 ≤ a ∧ a ≤ 158) ∨ a = (if (j + 1) % 2 = 0 then PB else NB) + p) m m' ∧
      k ≤ 70 := by
  have hbig := word_big n
  unfold mgBank
  mstep halveCell_spec (dst := 154) (aSlot := 176) (a := j) c176
  mstep order74AddCells_spec (dst := 155) (aSlot := 154) (bSlot := 154) (a := j / 2) (b := j / 2)
    (by cell_read) (by cell_read)
  mstep subCells_spec (dst := 156) (aSlot := 176) (bSlot := 155) (a := j) (b := j / 2 + j / 2)
    (by cell_read) (by cell_read)
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have hv : j - (j / 2 + j / 2) = 0 := by omega
    have e : (if (j + 1) % 2 = 0 then PB else NB) = NB := by
      rw [ite_eq_right (by omega)]
    mstep iteZeroWrites (by rw [cellUpdate_same, hv]; rfl)
      (copyWordCell_spec (src := 234) (dst := 157) (by cell_read))
    mstep order74AddCells_spec (dst := 156) (aSlot := 157) (bSlot := 180) (a := NB) (b := c)
      (by cell_read) (by cell_read)
    mstep order74AddCells_spec (dst := 158) (aSlot := 157) (bSlot := 178) (a := NB) (b := p)
      (by cell_read) (by cell_read)
    mlast storeWordDeref_spec (src := 180) (ptrSlot := 158) (off := 0) (p := NB + p)
      (by cell_read) (by cell_read)
    rw [e]
    refine ⟨?_, ?_, by vr_frame, by omega⟩
    · simp (disch := omega) only [Holds, Nat.add_zero, cellUpdate_other, cellUpdate_same]
    · simp (disch := omega) only [Holds, Nat.add_zero, cellUpdate_same]
  · have hv : j - (j / 2 + j / 2) = 1 := by omega
    have e : (if (j + 1) % 2 = 0 then PB else NB) = PB := by
      rw [ite_eq_left (by omega)]
    mstep iteNonzeroWrites (v := BitVec.ofNat _ 1) (by rw [cellUpdate_same, hv])
      (ofNat_word_ne_zero (by norm_num) (by omega))
      (copyWordCell_spec (src := 233) (dst := 157) (by cell_read))
    mstep order74AddCells_spec (dst := 156) (aSlot := 157) (bSlot := 180) (a := PB) (b := c)
      (by cell_read) (by cell_read)
    mstep order74AddCells_spec (dst := 158) (aSlot := 157) (bSlot := 178) (a := PB) (b := p)
      (by cell_read) (by cell_read)
    mlast storeWordDeref_spec (src := 180) (ptrSlot := 158) (off := 0) (p := PB + p)
      (by cell_read) (by cell_read)
    rw [e]
    refine ⟨?_, ?_, by vr_frame, by omega⟩
    · simp (disch := omega) only [Holds, Nat.add_zero, cellUpdate_other, cellUpdate_same]
    · simp (disch := omega) only [Holds, Nat.add_zero, cellUpdate_same]

public theorem mgSetup_spec {w : ℕ} {m : Mem w} {n S p ps P D : ℕ}
    (big : 256 ≤ S) (fitS : S + 8 * (n + 1) + p + 16 < 2 ^ w)
    (vals : D < 2 ^ w ∧ ps < 2 ^ w ∧ P < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cp : Holds m 178 p) (c156 : Holds m 156 D)
    (rps : Holds m (S + 7 * (n + 1) + p + 16) ps)
    (rpz : Holds m (S + 7 * (n + 1) + p + (n + 1) + 16) P) :
    MemSpec mgSetup m fun k m' ↦
      Holds m' 150 P ∧ Holds m' 151 ps ∧ Holds m' 152 ps ∧ Holds m' 153 P ∧ Holds m' 156 D ∧
      Holds m' 159 0 ∧ Holds m' 132 D ∧ Holds m' 133 P ∧
      FrameOn (fun a ↦ (132 ≤ a ∧ a ≤ 133) ∨ (150 ≤ a ∧ a ≤ 153) ∨ (157 ≤ a ∧ a ≤ 159)) m m' ∧
      k ≤ 120 := by
  obtain ⟨-, -, -⟩ := vals
  unfold mgSetup
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 7) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (src := 152) (dst := 151) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1) + p) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p + (n + 1)) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (src := 150) (dst := 153) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 159)
  mstep copyWordCell_spec (src := 156) (dst := 132) (by cell_read)
  mlast copyWordCell_spec (src := 150) (dst := 133) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read c156, by vr_read, by vr_read,
    by vr_read, by vr_frame, by omega⟩

public theorem pcAns_spec {w : ℕ} {m : Mem w} {r0 j ans : ℕ} (big : 256 < 2 ^ w)
    (fit : r0 + j + 2 < 2 ^ w) (aFit : ans < 2 ^ w)
    (c202 : Holds m 202 r0) (c176 : Holds m 176 j) (c208 : Holds m 208 ans) :
    MemSpec pcAns m fun k m' ↦ Holds m' 208 (max ans (r0 + j + 2)) ∧
      FrameOn (fun a ↦ a = 157 ∨ a = 158 ∨ a = 208) m m' ∧ k ≤ 40 := by
  unfold pcAns
  mstep order74AddCells_spec (dst := 157) (aSlot := 202) (bSlot := 176) (a := r0) (b := j)
    c202 c176
  mstep addConstCell_spec (dst := 157) (aSlot := 157) (k := 2) (a := r0 + j) (by cell_read)
  mstep piece74LeCells_spec (dst := 158) (aSlot := 157) (bSlot := 208) (a := r0 + j + 2) (b := ans)
    (by cell_read) (by cell_read)
  by_cases h : r0 + j + 2 ≤ ans
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by rw [cellUpdate_same, ite_eq_left h])
      (ofNat_word_ne_zero (by norm_num) (by omega)) ?_ (by omega)
    refine MemSpec.mono (skipStmt_spec _) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by rw [max_eq_left h]; vr_read c208, by vr_frame, by omega⟩
  · refine MemSpec.iteCell_zero (by rw [cellUpdate_same, ite_eq_right h]; rfl) ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec (src := 157) (dst := 208) (by cell_read)) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by rw [max_eq_right (by omega)]; vr_read, by vr_frame, by omega⟩

public theorem pcFinish_spec {w : ℕ} {m : Mem w} {D P c H F r0 j ans : ℕ} (big : 256 < 2 ^ w)
    (Dlo : 256 ≤ D) (fitD : D + P < 2 ^ w) (_fitC : c + P + 1 + 3 * H < 2 ^ w)
    (fit : r0 + j + 2 < 2 ^ w) (aFit : ans < 2 ^ w) (hF : F ≤ 1)
    (c156 : Holds m 156 D) (c153 : Holds m 153 P) (c180 : Holds m 180 c)
    (hdr : Holds m (D + P) H) (c159 : Holds m 159 F) (c202 : Holds m 202 r0)
    (c176 : Holds m 176 j) (c208 : Holds m 208 ans) :
    MemSpec pcFinish m fun k m' ↦
      Holds m' 180 (c + P + 1 + 3 * H) ∧
      Holds m' 208 (if F = 0 then ans else max ans (r0 + j + 2)) ∧
      FrameOn (fun a ↦ a = 157 ∨ a = 158 ∨ a = 180 ∨ a = 208) m m' ∧ k ≤ 120 := by
  unfold pcFinish
  mstep order74AddCells_spec (dst := 157) (aSlot := 156) (bSlot := 153) (a := D) (b := P)
    c156 c153
  mstep derefWordCell_spec (ptrSlot := 157) (off := 0) (dst := 158) (p := D + P) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 157) (aSlot := 180) (bSlot := 153) (mult := 1) (a := c) (b := P)
    (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 157) (aSlot := 157) (k := 1) (a := c + 1 * P) (by cell_read)
  mstep bumpCell_spec (dst := 180) (aSlot := 157) (bSlot := 158) (mult := 3) (a := c + 1 * P + 1)
    (b := H) (by cell_read) (by cell_read)
  have h180 : c + 1 * P + 1 + 3 * H = c + P + 1 + 3 * H := by ring
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hF with rfl | rfl
  · refine MemSpec.iteCell_zero (by cell_read) ?_ (by omega)
    refine MemSpec.mono (skipStmt_spec _) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by rw [← h180]; vr_read, by simp only [↓reduceIte]; vr_read c208, by vr_frame,
      by omega⟩
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by cell_read)
      (ofNat_word_ne_zero (by norm_num) (by omega)) ?_ (by omega)
    refine MemSpec.mono (pcAns_spec big fit aFit (by vr_read c202) (by vr_read c176)
      (by vr_read c208)) ?_
    rintro k m' ⟨a208, f, ck⟩
    refine ⟨?_, by simpa using a208, ?_, by omega⟩
    · rw [← h180]
      exact (f.read (by omega) (by omega)).trans (by vr_read)
    · exact FrameOn.trans (by vr_frame) (f.mono fun a h ↦ by omega)

end calls

section phases
variable {n : ℕ}

@[expose] public def PieceKeep74 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) (Sb c ans : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) :
    Prop :=
  Static74 m ctx L ∧ ViewsReady74 ctx j raw m ∧ RowList74 m Sb (L.pieceRows74 p prow) ∧
    Holds m 176 j ∧ Holds m 178 p ∧ Holds m 180 c ∧ Holds m 181 Sb ∧ Holds m 208 ans

public theorem PieceKeep74.frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m m' : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (h : PieceKeep74 ctx L raw j p Sb c ans prow m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (f : FrameOn W m m') (hW : ∀ a, W a → typesW74 n a) :
    PieceKeep74 ctx L raw j p Sb c ans prow m' := by
  obtain ⟨st, vr, pl, h176, h178, h180, h181, h208⟩ := h
  have hbig := word_big n
  have low := low_le_seg n
  have bw := bank74_window n j
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have sv : regionBase n .sort = 7 * seg n := rfl
  have off : ∀ a, (176 ≤ a ∧ a < 182) ∨ a = 208 ∨ (regionBase n .views ≤ a ∧
      a < regionBase n .piece) → ¬ W a := fun a ha hw ↦ by
    have := hW a hw
    unfold typesW74 typeW74 at this
    omega
  refine ⟨pc_static st f fun a h ↦ typesW74_ok n a (hW a h),
    type74_viewsReady st.sigma_eq.le vr (f.same fun a l u ↦ off a (by omega)),
    pl.of_same (f.same fun a l u ↦ off a (by unfold bankTable74 at bLo; omega)),
    pc_hold f h176 (by omega) (off _ (by omega)), pc_hold f h178 (by omega) (off _ (by omega)),
    pc_hold f h180 (by omega) (off _ (by omega)), pc_hold f h181 (by omega) (off _ (by omega)),
    pc_hold f h208 (by omega) (off _ (by omega))⟩

public theorem pcTypes_spec {typeProg : Stmt} {Kof : ℕ → RoundConsts74} {cU cgT : ℕ}
    (hT : Round74TypeSpec typeProg Kof cU cgT) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {p : Fin L.count} {Sb c ans : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ largePieces74 ctx L) (vf : ViewFacts74 ctx j raw)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
      (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (prow v))
    (keep : PieceKeep74 ctx L raw j p Sb c ans prow m)
    (cum0 : CumOk74 ctx L raw j p 0 (fun _ ↦ []) m) :
    MemSpec (pcTypes typeProg) m fun k m' ↦
      ∃ (conv : RoundConversion → ConvRun74 ctx L p) (q : ℕ → Q5Run74 n) (uc : ℕ → Fin n → ℕ),
        TypesDone74 Kof cU ctx L raw j p ctx.σ conv q uc ∧
        CumOk74 ctx L raw j p ctx.σ (convOut74 (conv (.auxiliaryToCumulative ctx.σ))
          (.auxiliaryToCumulative ctx.σ) true) m' ∧
        k ≤ ((List.range ctx.σ).map (typeCost74 conv q uc)).sum +
          (cgT * (n + 1) + 16) * ctx.σ + 9 ∧
        PieceKeep74 ctx L raw j p Sb c ans prow m' ∧ FrameOn (typesW74 n) m m' := by
  have hbig := word_big n
  obtain ⟨st, vr, pl, h176, h178, h180, h181, h208⟩ := keep
  have σ36 := st.sigma_eq
  unfold pcTypes
  mstep storeConstCell_spec (k := 1) (dst := 182)
  mstep storeConstCell_spec (k := 36) (dst := 183)
  have f₀ : FrameOn (fun a ↦ a = 182 ∨ a = 183) m (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) :=
    by vr_frame
  have f₁ := f₀.mono (W' := typesW74 n) fun a h ↦ by unfold typesW74; omega
  have keep₁ := PieceKeep74.frame ⟨st, vr, pl, h176, h178, h180, h181, h208⟩ bLo bHi f₁
    fun a h ↦ h
  obtain ⟨st₁, vr₁, pl₁, -, h178₁, -, h181₁, -⟩ := keep₁
  have cum₁ : CumOk74 ctx L raw j p 0 (fun _ ↦ []) (cellUpdate (cellUpdate m 182
      (.word (BitVec.ofNat (wordWidth 96 n) 1))) 183 (.word (BitVec.ofNat (wordWidth 96 n) 36))) := by
    obtain ⟨l, a, b, d⟩ := cum0
    have low := low_le_seg n
    have := cumSlot74_base n 0
    exact ⟨l.of_same (f₀.same fun x lo hi h ↦ by
      have := type74_cells st (fun v _ ↦ ⟨(⟨by simp, by simp⟩ : CanonicalRuns []), by simp⟩)
        (p := p) (row := fun _ ↦ [])
      omega), a, b, d⟩
  refine MemSpec.mono (typesLoop_spec hT npos hp st₁ vr₁ vf bLo bHi pl₁ pfacts cum₁ h178₁ h181₁
    (by vr_read) (by rw [σ36]; vr_read)) ?_
  rintro k m' ⟨conv, q, uc, done, cum, cost, st', vr', pl', h178', h181', f'⟩
  refine ⟨conv, q, uc, done, cum, by omega, ?_, f₁.trans f'⟩
  exact PieceKeep74.frame ⟨st, vr, pl, h176, h178, h180, h181, h208⟩ bLo bHi (f₁.trans f')
    fun a h ↦ h

public theorem pcStep13_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (ord : Fin n ≃ Fin n) (as0 : Fin n → List (ℕ × ℕ))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (as0 v) ∧
      ∀ x ∈ as0 v, x.2 ≤ (pieceGround74 ctx L p).card)
    (listS : RowList74 m (slotBase74 n 1) (L.pieceRows74 p as0))
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ wordWidth 96 n)
    (c176 : Holds m 176 j) (c178 : Holds m 178 p) (scr : PieceScratch74 ctx L p ord m) :
    MemSpec pcStep13 m fun k m' ↦
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p (step13Row74 ctx L j p ord as0)) ∧
      Static74 m' ctx L ∧ FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ s13W74 n x) m m' ∧
      k ≤ ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p as0 s + 704 * (L.piece p).card + 221 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c235 : Holds m 235 (regionBase n .piece) := db .piece
  have c236 : Holds m 236 (regionBase n .leg) := db .leg
  have c238 : Holds m 238 (slotBase74 n 1) := db (.slot 1)
  have c239 : Holds m 239 (slotBase74 n 2) := db (.slot 2)
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  obtain ⟨memW, rankW⟩ := scr
  unfold pcStep13
  refine MemSpec.bind (s13Setup_spec (by omega) (by omega) (by omega)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ cn cS c178 c176 c235 c236 c238
    c239 rps rpz) ?_
  rintro k₁ m₁ ⟨a150, a151, a152, a166, a169, a161, a162, a163, a164, a165, a168, a132, a133, f₁,
    cost₁⟩
  refine MemSpec.bind (rowListInit_spec (C := 128) (b := slotBase74 n 2) (k := (L.piece p).card)
    (by omega) (by omega) a132 a133) ?_
  rintro k₂ m₂ ⟨init₂, -, -, -, keep₂, same₂, rfl⟩
  have f₂ := pc_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
    (slotBase74 n 2 ≤ x ∧ x < slotBase74 n 2 + 1)) keep₂ same₂ fun x h ↦ by omega
  have up2 : ∀ a x, Holds m₁ a x → 140 ≤ a → a < slotBase74 n 2 → Holds m₂ a x :=
    fun a x h l r ↦ pc_hold f₂ h (by omega) (by omega)
  have F₁₂ : FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨
      (slotBase74 n 2 ≤ x ∧ x < slotBase74 n 2 + 1)) m m₂ :=
    (f₁.mono fun x h ↦ by omega).trans (f₂.mono fun x h ↦ by omega)
  have st₂ := pc_static st F₁₂ fun a h ↦ by omega
  have up12 : ∀ a x, Holds m a x → 176 ≤ a → a < slotBase74 n 2 → Holds m₂ a x :=
    fun a x h l r ↦ pc_hold F₁₂ h (by omega) (by omega)
  refine MemSpec.mono (s13Loop_spec st₂ j p ord as0 canon
    (listS.of_same (F₁₂.same fun x l r ↦ by
      have := type74_cells st canon
      omega)) rFits
    (up2 _ _ a150 (by omega) (by omega)) (up2 _ _ a151 (by omega) (by omega))
    (up2 _ _ a152 (by omega) (by omega)) (up2 _ _ a161 (by omega) (by omega))
    (by rw [eM]; exact up2 _ _ (by rw [← eP]; exact a162) (by omega) (by omega))
    (by rw [eR]; exact up2 _ _ (by rw [← eP]; exact a163) (by omega) (by omega))
    (by rw [eW]; exact up2 _ _ (by rw [← eL]; exact a164) (by omega) (by omega))
    (up2 _ _ a165 (by omega) (by omega)) (up2 _ _ a166 (by omega) (by omega))
    (up2 _ _ a168 (by omega) (by omega)) (up2 _ _ a169 (by omega) (by omega))
    (fun x ↦ pc_hold F₁₂ (memW x) (by have := x.isLt; omega) (by have := x.isLt; omega))
    (fun x ↦ pc_hold F₁₂ (rankW x) (by have := x.isLt; omega) (by have := x.isLt; omega))
    init₂) ?_
  rintro k m' ⟨rows, st', f', cost⟩
  refine ⟨rows, st', (F₁₂.mono fun x h ↦ ?_).trans (f'.mono fun x h ↦ Or.inr h), by omega⟩
  unfold s13W74
  omega

public theorem bank74_succ_base (n j : ℕ) :
    (if (j + 1) % 2 = 0 then regionBase n .persist else regionBase n .next) =
      regionBase n (bank74 (j + 1)) := by
  unfold bank74
  split_ifs <;> rfl

public theorem pcMerge_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count)
    (outA outB : Fin n → List (ℕ × ℕ)) {c : ℕ}
    (shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ (pieceGround74 ctx L p).card)
    (srcA : RowList74 m (slotBase74 n 4) (L.pieceRows74 p outA))
    (srcB : RowList74 m (slotBase74 n 9) (L.pieceRows74 p outB))
    (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (hj : j < 2 ^ wordWidth 96 n)
    (c176 : Holds m 176 j) (c178 : Holds m 178 p) (c180 : Holds m 180 c)
    (c175 : Holds m 175 (pieceGround74 ctx L p).card) :
    MemSpec pcMerge m fun k m' ↦
      RowList74 m' (regionBase n (bank74 (j + 1)) + c)
        (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v) ∧
      Holds m' (regionBase n (bank74 (j + 1)) + p) c ∧
      Holds m' 156 (regionBase n (bank74 (j + 1)) + c) ∧ Holds m' 153 (L.piece p).card ∧
      Holds m' 159 (nfFlag74 (pieceGround74 ctx L p).card
        (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v)) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ x = regionBase n (bank74 (j + 1)) + p ∨
        (regionBase n (bank74 (j + 1)) + c ≤ x ∧ x < regionBase n (bank74 (j + 1)) + seg n) ∨
        (regionBase n .leg ≤ x ∧ x < regionBase n .leg + 3 * (n + 1))) m m' ∧
      k ≤ ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length +
        404 * (L.piece p).card + 250 := by
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have bw := bank74_window n j
  have b1 := bank74_window n (j + 1)
  have vv : regionBase n .views = 8 * seg n := rfl
  have ePe : regionBase n .persist = 9 * seg n := rfl
  have eNe : regionBase n .next = 10 * seg n := rfl
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have cn : Holds m 193 n := dn
  have cS : Holds m 227 (regionBase n .staticData) := db .staticData
  have c233 : Holds m 233 (regionBase n .persist) := db .persist
  have c234 : Holds m 234 (regionBase n .next) := db .next
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  have hR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  unfold bankTable74 at cLo
  set B := regionBase n (bank74 (j + 1)) with hB
  set P := (L.piece p).card with hP
  have hBv : B = 9 * seg n ∨ B = 10 * seg n := by
    rw [hB, ← bank74_succ_base]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  unfold pcMerge
  refine MemSpec.bind (mgBank_spec (PB := regionBase n .persist) (NB := regionBase n .next) hj
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c176 c178 c180 c233 c234) ?_
  rintro k₁ m₁ ⟨h156, hptr, f₁, cost₁⟩
  rw [bank74_succ_base] at h156 hptr f₁
  have up1 : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → (a < 154 ∨ 158 < a) → a ≠ B + p →
      Holds m₁ a x := fun a x h fa o ne ↦ pc_hold f₁ h fa (by omega)
  refine MemSpec.bind (mgSetup_spec (D := B + c) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
    (up1 _ _ cn (by omega) (by omega) (by omega)) (up1 _ _ cS (by omega) (by omega) (by omega))
    (up1 _ _ c178 (by omega) (by omega) (by omega)) h156
    (up1 _ _ rps (by omega) (by omega) (by omega)) (up1 _ _ rpz (by omega) (by omega) (by omega)))
    ?_
  rintro k₂ m₂ ⟨a150, a151, a152, a153, a156, a159, a132, a133, f₂, cost₂⟩
  refine MemSpec.bind (rowListInit_spec (C := 128) (b := B + c) (k := P) (by omega) (by omega)
    a132 a133) ?_
  rintro k₃ m₃ ⟨init₃, -, -, -, keep₃, same₃, rfl⟩
  have f₃ := pc_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (B + c ≤ x ∧ x < B + c + 1)) keep₃
    same₃ fun x h ↦ by omega
  have F : FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ x = B + p ∨ (B + c ≤ x ∧ x < B + c + 1)) m m₃ :=
    ((f₁.mono fun x h ↦ by omega).trans (f₂.mono fun x h ↦ by omega)).trans
      (f₃.mono fun x h ↦ by omega)
  have st₃ := pc_static st F fun a h ↦ by omega
  have up3 : ∀ a x, Holds m₂ a x → 140 ≤ a → a < 176 → Holds m₃ a x :=
    fun a x h l r ↦ pc_hold f₃ h (by omega) (by omega)
  have g : ∀ a x, Holds m a x → a < 2 ^ wordWidth 96 n → ¬ ((128 ≤ a ∧ a < 176) ∨ a = B + p ∨
      (B + c ≤ a ∧ a < B + c + 1)) → Holds m₃ a x := fun a x h fa wa ↦ pc_hold F h fa wa
  have lenA := type74_cells st (fun v hv ↦ ⟨(shape v hv).1, (shape v hv).2⟩) (p := p)
    (row := fun v ↦ if v ∈ L.bd then outB v else outA v)
  refine MemSpec.mono (mgLoop_spec st₃ p outA outB (R := (pieceGround74 ctx L p).card)
    (D := B + c) (Dhi := B + c + P + 1 + 3 * (P * ((n + 1) / 2))) shape hR
    (srcA.of_same (F.same fun x l r ↦ by
      have := srcA.2.1
      have e4 : slotBase74 n 4 = 17 * seg n := rfl
      omega))
    (srcB.of_same (F.same fun x l r ↦ by
      have := srcB.2.1
      have e9 : slotBase74 n 9 = 22 * seg n := rfl
      omega))
    (by omega) le_rfl (by omega)
    (up3 _ _ a150 (by omega) (by omega)) (up3 _ _ a151 (by omega) (by omega))
    (up3 _ _ a152 (by omega) (by omega)) (up3 _ _ a153 (by omega) (by omega))
    (up3 _ _ a156 (by omega) (by omega)) (up3 _ _ a159 (by omega) (by omega))
    (pc_hold f₃ (pc_hold f₂ (pc_hold f₁ c175 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)) init₃) ?_
  rintro k m' ⟨rows, flag, f', cost⟩
  have notW : ∀ a, (a = B + p ∨ a = 153 ∨ a = 156) → ¬ mgW74 n (regionBase n .leg) (B + c)
      (B + c + P + 1 + 3 * (P * ((n + 1) / 2))) a := fun a h hw ↦ by
    unfold mgW74 at hw
    omega
  have ptr₃ : Holds m₃ (B + p) c :=
    pc_hold f₃ (pc_hold f₂ hptr (by omega) (by omega)) (by omega) (by omega)
  refine ⟨rows, pc_hold f' ptr₃ (by omega) (notW _ (Or.inl rfl)),
    pc_hold f' (up3 _ _ a156 (by omega) (by omega)) (by omega) (notW _ (Or.inr (Or.inr rfl))),
    pc_hold f' (up3 _ _ a153 (by omega) (by omega)) (by omega) (notW _ (Or.inr (Or.inl rfl))),
    flag, (F.mono fun x h ↦ by omega).trans (f'.mono fun x h ↦ ?_), by omega⟩
  unfold mgW74 at h
  omega

end phases

section assembly
variable {n : ℕ}

public theorem mem_pieceRows74_iff {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (h : L.Valid point Δ) (p : Fin L.count) (g : Fin n → List (ℕ × ℕ)) {r : List (ℕ × ℕ)} :
    r ∈ L.pieceRows74 p g ↔ ∃ v ∈ L.piece p, r = g v := by
  have PS := L.pieceStart_add_card_le p
  constructor
  · intro hr
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    have hh : L.pieceStart p + t < n := by omega
    simp only [hh, ↓reduceDIte]
    refine ⟨_, (L.mem_piece).mpr ((h.member_pieceOf_eq_iff p ⟨L.pieceStart p + t, hh⟩).mpr
      ⟨by show L.pieceStart p ≤ L.pieceStart p + t; omega,
        by show L.pieceStart p + t < L.pieceStart p + (L.piece p).card; omega⟩), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' := (h.member_pieceOf_eq_iff p (L.member.symm v)).mp (by
      rw [Equiv.apply_symm_apply]; exact (L.mem_piece).mp hv)
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range]
    refine ⟨(L.member.symm v : ℕ) - L.pieceStart p, by omega, ?_⟩
    have hh : L.pieceStart p + ((L.member.symm v : ℕ) - L.pieceStart p) < n := by omega
    simp only [hh, ↓reduceDIte]
    have e : (⟨L.pieceStart p + ((L.member.symm v : ℕ) - L.pieceStart p), hh⟩ : Fin n) =
        L.member.symm v := Fin.ext (by simp only; omega)
    rw [e, Equiv.apply_symm_apply]

public theorem readout74_eq {ctx : Section74Context n} {L : StaticData74 n} {w : ℕ}
    {m : Mem w} (st : Static74 m ctx L) (j : ℕ) (p : Fin L.count) (g : Fin n → List (ℕ × ℕ))
    (ord : Fin n ≃ Fin n)
    (lr : ∀ v ∈ L.piece p, LocalRuns ord (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ctx.σ) v) (g v))
    (shape : ∀ v ∈ L.piece p, CanonicalRuns (g v) ∧
      ∀ x ∈ g v, x.2 ≤ (pieceGround74 ctx L p).card) (ans : ℕ) :
    (if nfFlag74 (pieceGround74 ctx L p).card (L.pieceRows74 p g) = 0 then ans
      else max ans (ctx.E - 4 * ctx.Δ + j + 2)) = max ans (pieceReadout74 ctx L j p) := by
  classical
  have key : (∃ r ∈ L.pieceRows74 p g, (pieceGround74 ctx L p).card ≠ 0 ∧
      r ≠ [(0, (pieceGround74 ctx L p).card)]) ↔
      ∃ v ∈ L.piece p, clipRow74 ctx L j p (.cumulative ctx.σ) v ≠ ↑(pieceGround74 ctx L p) := by
    constructor
    · rintro ⟨r, hr, h⟩
      obtain ⟨v, hv, rfl⟩ := (mem_pieceRows74_iff st.valid p g).mp hr
      exact ⟨v, hv, (notFull74_iff (lr v hv) (shape v hv).1 (shape v hv).2).mpr h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨g v, (mem_pieceRows74_iff st.valid p g).mpr ⟨v, hv, rfl⟩,
        (notFull74_iff (lr v hv) (shape v hv).1 (shape v hv).2).mp h⟩
  have rad : (ctx.radius j).toNat + 1 = ctx.E - 4 * ctx.Δ + j + 2 := by
    rw [← bdInsert_radius]
    simp only [Int.toNat_natCast]
  unfold nfFlag74 pieceReadout74
  by_cases hk : ∃ v ∈ L.piece p, clipRow74 ctx L j p (.cumulative ctx.σ) v ≠
      ↑(pieceGround74 ctx L p)
  · rw [ite_eq_left (key.mpr hk), ite_eq_left hk, rad]
    simp
  · have hk' := mt key.mp hk
    rw [ite_eq_right hk', ite_eq_right hk]
    simp

@[expose] public def convAll74 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    (convT : RoundConversion → ConvRun74 ctx L p) (c1 c2 : ConvRun74 ctx L p) :
    RoundConversion → ConvRun74 ctx L p
  | .oldToBoundary _ => c1
  | .boundaryToCumulative _ => c2
  | .oldToSearch t => convT (.oldToSearch t)
  | .searchToTyped t => convT (.searchToTyped t)
  | .previousToAuxiliary t => convT (.previousToAuxiliary t)
  | .typedToAuxiliary t => convT (.typedToAuxiliary t)
  | .auxiliaryToCumulative t => convT (.auxiliaryToCumulative t)

public theorem convAll74_type {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    (convT : RoundConversion → ConvRun74 ctx L p) (c1 c2 : ConvRun74 ctx L p) {t : ℕ}
    {step : RoundConversion} (h : step ∈ typeSteps74 t) : convAll74 convT c1 c2 step = convT step := by
  simp only [typeSteps74, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem sum_flatMap_range (N : ℕ) (g : ℕ → List RoundConversion) (f : RoundConversion → ℕ) :
    (((List.range N).flatMap g).map f).sum = ((List.range N).map fun i ↦ ((g i).map f).sum).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih,
      List.map_append, List.sum_append]
    simp

public theorem sum_roundConversionList (σ : ℕ) (f : RoundConversion → ℕ) :
    ((roundConversionList σ).map f).sum = f (.oldToBoundary σ) + f (.boundaryToCumulative σ) +
      ((List.range σ).map fun i ↦ ((typeSteps74 (i + 1)).map f).sum).sum := by
  unfold roundConversionList
  rw [List.map_append, List.sum_append, sum_flatMap_range]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, typeSteps74]
  omega

public theorem pc_cost_le {n P cgT cgC cg G A : ℕ} (hP : P ≤ n)
    (hcg : cgT + 2 * cgC + 2000 ≤ cg) (hG : G ≤ 100 * A) :
    110 * (P + 1) + (cgT * (n + 1) + 16) * 36 + 9 + (cgC + 20) + (704 * P + 221) + (cgC + 20) +
      (G + 404 * P + 250) + 120 ≤ cg * ((36 + 1) * (n + 1) + A) := by
  have h1 : cg * ((36 + 1) * (n + 1) + A) = 36 * (cg * (n + 1)) + cg * (n + 1) + cg * A := by ring
  have h2 : cgT * (n + 1) + 2000 * (n + 1) + 2 * cgC * (n + 1) ≤ cg * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hcg
    nlinarith
  have h3 : 2 * cgC ≤ 2 * cgC * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : 100 * A ≤ cg * A := Nat.mul_le_mul_right A (by omega)
  have h5 : (cgT * (n + 1) + 16) * 36 = 36 * (cgT * (n + 1)) + 576 := by ring
  nlinarith

end assembly

section main
variable {n : ℕ}

private theorem pc_E_lt {w : ℕ} {m : Mem w} {ctx : Section74Context n} {L : StaticData74 n}
    (h : Static74 m ctx L) (npos : 0 < n) : ctx.E < n := by
  rw [h.E_eq]
  have conn : ctx.graph.Connected := h.valid.connected
  have bot : (⊥ : ℕ) < n := by rw [Nat.bot_eq_zero]; exact npos
  unfold StaticData74.E
  refine (Finset.sup_lt_iff bot).mpr fun v _ ↦ ?_
  unfold StaticData74.ecc
  exact (Finset.sup_lt_iff bot).mpr fun t _ ↦ piece74_dist_lt conn v t

public theorem pc_rFits {w : ℕ} {m : Mem w} {ctx : Section74Context n} {L : StaticData74 n}
    (st : Static74 m ctx L) (npos : 0 < n) {p : Fin L.count} (hp : p ∈ largePieces74 ctx L)
    (j : Fin ctx.rounds) :
    ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n ∧ (j : ℕ) < 2 ^ wordWidth 96 n := by
  have hE := pc_E_lt st npos
  have hΔ := delta_le_of_large ctx L hp
  have hj := j.isLt
  have hr : ctx.rounds = 5 * ctx.Δ + 1 := rfl
  have quad := quadratic_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  rw [sq] at quad
  have hX : ctx.E - 4 * ctx.Δ ≤ ctx.E := Nat.sub_le _ _
  constructor <;> omega

public theorem pieceBack74 {Kof : ℕ → RoundConsts74} {cU cgT cgC cg : ℕ}
    (hcg : cgT + 2 * cgC + 2000 ≤ cg) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {p : Fin L.count} {c ans K : ℕ} {m m₅ m₂ : Mem (wordWidth 96 n)}
    {convT : RoundConversion → ConvRun74 ctx L p} {q : ℕ → Q5Run74 n} {uc : ℕ → Fin n → ℕ}
    {c1 c2 : ConvRun74 ctx L p}
    (st : Static74 m ctx L) (st₅ : Static74 m₅ ctx L) (vr₅ : ViewsReady74 ctx j raw m₅)
    (hans : ans < 2 ^ wordWidth 96 n) (cLo : bankTable74 n ≤ c)
    (cHi : c + ((L.piece p).card + 1 + 3 * ((L.piece p).card * ((n + 1) / 2))) ≤ seg n)
    (rF : ctx.E - 4 * ctx.Δ + j + 2 < 2 ^ wordWidth 96 n) (hjw : (j : ℕ) < 2 ^ wordWidth 96 n)
    (h176₅ : Holds m₅ 176 j) (h178₅ : Holds m₅ 178 p) (h180₅ : Holds m₅ 180 c)
    (h208₅ : Holds m₅ 208 ans) (r2 : Holds m₅ 175 (pieceGround74 ctx L p).card)
    (done : TypesDone74 Kof cU ctx L raw j p ctx.σ convT q uc)
    (ok1 : c1.Ok j (view74Draw ctx j raw) (.oldToBoundary ctx.σ))
    (ok2 : c2.Ok j (view74Draw ctx j raw) (.boundaryToCumulative ctx.σ))
    (cumσ : CumOk74 ctx L raw j p ctx.σ (convOut74 (convT (.auxiliaryToCumulative ctx.σ))
      (.auxiliaryToCumulative ctx.σ) true) m₂)
    (cumList₅ : RowList74 m₅ (slotBase74 n 4) (L.pieceRows74 p
      (convOut74 (convT (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ) true)))
    (out2 : RowList74 m₅ (slotBase74 n 9)
      (L.pieceRows74 p (convOut74 c2 (.boundaryToCumulative ctx.σ) true)))
    (cn2 : ∀ v ∈ L.piece p, CanonicalRuns (convOut74 c2 (.boundaryToCumulative ctx.σ) true v) ∧
      ∀ x ∈ convOut74 c2 (.boundaryToCumulative ctx.σ) true v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr2 : ∀ v ∈ sel74 L (.boundaryToCumulative ctx.σ) p,
      LocalRuns (viewOrder74 ctx j raw (RoundConversion.boundaryToCumulative ctx.σ).views.2)
        (pieceGround74 ctx L p) (movedRow74 ctx L j p (.boundaryToCumulative ctx.σ) v)
        (convOut74 c2 (.boundaryToCumulative ctx.σ) true v))
    (F5 : FrameOn (typesW74 n) m m₅)
    (hK : K ≤ 110 * ((L.piece p).card + 1) + (((List.range ctx.σ).map
        (typeCost74 convT q uc)).sum + (cgT * (n + 1) + 16) * ctx.σ + 9) + (c1.cost + cgC + 20) +
      (∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p (convOut74 c1 (.oldToBoundary ctx.σ) true) s +
        704 * (L.piece p).card + 221) + (c2.cost + cgC + 20)) :
    MemSpec (.seq pcMerge pcFinish) m₅ fun k m' ↦
      round74PiecePost Kof cU cg ctx L raw j p c ans m (K + k) m' := by
  have hbig := word_big n
  have σ36 := st.sigma_eq
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e4 : slotBase74 n 4 = 17 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  obtain ⟨-, cumInt, cumAll, -⟩ := cumσ

  set outA := convOut74 (convT (.auxiliaryToCumulative ctx.σ)) (.auxiliaryToCumulative ctx.σ) true
    with hA
  set outB := convOut74 c2 (.boundaryToCumulative ctx.σ) true with hB
  have shape : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then outB v else outA v) ∧
      ∀ x ∈ (if v ∈ L.bd then outB v else outA v), x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb]; exact cn2 v hv
    · rw [ite_eq_right hb]; exact cumAll v hv
  have lrAll : ∀ v ∈ L.piece p, LocalRuns (viewOrder74 ctx j raw (.cumulative ctx.σ))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v)
      (if v ∈ L.bd then outB v else outA v) := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [ite_eq_left hb]; exact lr2 v (Finset.mem_inter.mpr ⟨hv, hb⟩)
    · rw [ite_eq_right hb]; exact (cumInt v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)).2.2
  obtain ⟨-, -, -, -, db₅⟩ := st₅.dirs.dir
  have r0₅ : Holds m₅ 202 (ctx.E - 4 * ctx.Δ) := st₅.dirs.r0

  refine MemSpec.bind (pcMerge_spec st₅ j p outA outB shape cumList₅ out2 cLo cHi hjw h176₅
    h178₅ h180₅ r2) ?_
  rintro k₆ m₆ ⟨bankList, ptr, h156, h153, h159, f₆, cost₆⟩
  set B := regionBase n (bank74 (j + 1)) with hBdef
  have b1 := bank74_window n (j + 1)
  have vv : regionBase n .views = 8 * seg n := rfl
  have off6 : ∀ a, a = 176 ∨ a = 180 ∨ a = 202 ∨ a = 208 ∨
      (regionBase n .views ≤ a ∧ a < regionBase n .views + seg n) →
      ¬ ((128 ≤ a ∧ a < 176) ∨ a = B + p ∨ (B + c ≤ a ∧ a < B + seg n) ∨
        (regionBase n .leg ≤ a ∧ a < regionBase n .leg + 3 * (n + 1))) := fun a h hw ↦ by
    unfold bankTable74 at cLo
    obtain ⟨cN, -, -⟩ := st.sizes
    have := p.isLt
    omega
  have lenG : (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v).length =
      (L.piece p).card := L.pieceRows74_length p _
  have hdr := bankList.header (i := (L.pieceRows74 p fun v ↦
    if v ∈ L.bd then outB v else outA v).length) le_rfl
  have bfit := bankList.2.1
  rw [lenG] at hdr bfit
  have flagLe : nfFlag74 (pieceGround74 ctx L p).card
      (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v) ≤ 1 := by
    unfold nfFlag74; split_ifs <;> omega

  refine MemSpec.mono (pcFinish_spec (by omega) (by omega) (by omega) (by omega) rF hans flagLe
    h156 h153 (pc_hold f₆ h180₅ (by omega) (off6 _ (by omega))) hdr h159
    (pc_hold f₆ r0₅ (by omega) (off6 _ (by omega))) (pc_hold f₆ h176₅ (by omega) (off6 _ (by omega)))
    (pc_hold f₆ h208₅ (by omega) (off6 _ (by omega)))) ?_
  rintro k₇ m₇ ⟨h180', h208', f₇, cost₇⟩
  have off7 : ∀ a, ¬ (a = 157 ∨ a = 158 ∨ a = 180 ∨ a = 208) → a < 2 ^ wordWidth 96 n →
      m₇ (BitVec.ofNat _ a) = m₆ (BitVec.ofNat _ a) := fun a h fa ↦ f₇.read fa h
  have st₆ := pc_static st₅ f₆ fun a h ↦ by omega
  have st₇ := pc_static st₆ f₇ fun a h ↦ by omega
  have vr₇ : ViewsReady74 ctx j raw m₇ := type74_viewsReady σ36.le vr₅
    ((f₆.same fun a l u ↦ off6 a (by omega)).trans (f₇.same fun a l u h ↦ by omega))
  obtain ⟨cN, -, -⟩ := st.sizes
  have pL := p.isLt
  refine ⟨convAll74 convT c1 c2, q, uc, bdBound74 ctx L j p (convOut74 c1 (.oldToBoundary ctx.σ) true),
    ?_, done.2.1 (by have := ctx.sigmaPos; omega), fun i hi ↦ done.2.2.1 i (List.mem_range.mp hi),
    fun i hi ↦ done.2.2.2 i (List.mem_range.mp hi), fun s _ ↦ le_rfl,
    (f₇.read (by omega) (by omega)).trans ptr,
    bankList.of_same (f₇.same fun a l u h ↦ by omega), lrAll, shape, ?_, ?_, st₇, vr₇, ?_, ?_⟩
  · intro step hs hne
    rw [mem_roundConversionList] at hs
    have tOk : ∀ t, 0 < t → t ≤ ctx.σ → ∀ step ∈ typeSteps74 t, step ≠ .previousToAuxiliary 1 →
        (convT step).Ok j (view74Draw ctx j raw) step := fun t h1 h2 step hs hne ↦ by
      obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
      exact done.1 i (by omega) step hs hne
    cases step with
    | oldToSearch t => exact tOk t hs.1 hs.2 _ (by simp [typeSteps74]) hne
    | searchToTyped t => exact tOk t hs.1 hs.2 _ (by simp [typeSteps74]) hne
    | previousToAuxiliary t => exact tOk t hs.1 hs.2 _ (by simp [typeSteps74]) hne
    | typedToAuxiliary t => exact tOk t hs.1 hs.2 _ (by simp [typeSteps74]) hne
    | auxiliaryToCumulative t => exact tOk t hs.1 hs.2 _ (by simp [typeSteps74]) hne
    | oldToBoundary t =>
      simp only [RoundConversion.inRound] at hs
      subst hs
      exact ok1
    | boundaryToCumulative t =>
      simp only [RoundConversion.inRound] at hs
      subst hs
      exact ok2
  · show Holds m₇ 180 (c + rowListCells (L.pieceRows74 p fun v ↦ if v ∈ L.bd then outB v else outA v))
    unfold rowListCells
    rw [lenG]
    simpa only [Nat.add_assoc] using h180'
  · show Holds m₇ 208 (max ans (pieceReadout74 ctx L j p))
    rw [← readout74_eq st j p _ _ lrAll shape ans]
    exact h208'
  · have tG : ∀ a, typesW74 n a → (a < 176 ∨ a = ctl74Item ∨ a = ctl74ItemLeft ∨
        a = ctl74NextCur ∨ (ctl74ConvStep ≤ a ∧ a ≤ ctl74ConvClass) ∨ a = dir74Ans ∨
        (cstackBase ≤ a ∧ a < seg n) ∨ (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
        (regionBase n .piece ≤ a ∧ a < segBase n 27) ∨ a = B + p ∨
        (B + c ≤ a ∧ a < B + seg n)) := fun a h ↦ by
      have e1 : regionBase n .sort = 7 * seg n := rfl
      have e3 : segBase n 27 = 27 * seg n := rfl
      unfold typesW74 typeW74 at h
      unfold ctl74Item ctl74ItemLeft ctl74NextCur ctl74ConvStep ctl74ConvClass dir74Ans cstackBase
      omega
    refine (F5.mono fun a h ↦ tG a h).trans ((f₆.mono fun a h ↦ ?_).trans (f₇.mono fun a h ↦ ?_))
    · have e3 : segBase n 27 = 27 * seg n := rfl
      unfold ctl74Item ctl74ItemLeft ctl74NextCur ctl74ConvStep ctl74ConvClass dir74Ans cstackBase
      omega
    · unfold ctl74Item ctl74ItemLeft ctl74NextCur ctl74ConvStep ctl74ConvClass dir74Ans cstackBase
      omega
  · have convSum := sum_roundConversionList ctx.σ fun step ↦ (convAll74 convT c1 c2 step).cost
    have tEq : ((List.range ctx.σ).map fun i ↦ ((typeSteps74 (i + 1)).map fun step ↦
        (convAll74 convT c1 c2 step).cost).sum) =
        (List.range ctx.σ).map fun i ↦ ((typeSteps74 (i + 1)).map fun step ↦
          (convT step).cost).sum :=
      List.map_congr_left fun i _ ↦ congrArg List.sum (List.map_congr_left fun step hs ↦
        congrArg ConvRun74.cost (convAll74_type convT c1 c2 hs))
    have tSplit : ((List.range ctx.σ).map (typeCost74 convT q uc)).sum =
        ((List.range ctx.σ).map fun i ↦ ((typeSteps74 (i + 1)).map fun step ↦
          (convT step).cost).sum).sum +
        ((List.range ctx.σ).map fun i ↦ (q i).cost + ∑ v ∈ L.piece p \ L.bd, uc i v).sum := by
      rw [← List.sum_map_add]
      congr 1
      exact List.map_congr_left fun i _ ↦ by unfold typeCost74; ring
    have gLe : ∑ v ∈ L.piece p, 100 * (if v ∈ L.bd then outB v else outA v).length ≤
        100 * ∑ v ∈ L.piece p, ((outA v).length + (outB v).length) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      split_ifs <;> omega
    have hP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
    have arith := pc_cost_le (cgT := cgT) (cgC := cgC) hP hcg gLe
    rw [tEq] at convSum
    show K + (k₆ + k₇) ≤
      ((roundConversionList ctx.σ).map fun step ↦ (convAll74 convT c1 c2 step).cost).sum +
        ((List.range ctx.σ).map fun i ↦ (q i).cost + ∑ v ∈ L.piece p \ L.bd, uc i v).sum +
        ∑ s ∈ L.piece p ∩ L.bd, bdBound74 ctx L j p (convOut74 c1 (.oldToBoundary ctx.σ) true) s +
        cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, ((outA v).length + (outB v).length))
    rw [convSum]
    rw [← σ36] at arith
    have ec1 : (convAll74 convT c1 c2 (.oldToBoundary ctx.σ)).cost = c1.cost := rfl
    have ec2 : (convAll74 convT c1 c2 (.boundaryToCumulative ctx.σ)).cost = c2.cost := rfl
    omega

public theorem round74PieceOf_spec {typeProg convProg : Stmt} {Kof : ℕ → RoundConsts74}
    {cU cgT cgC cg : ℕ} (hT : Round74TypeSpec typeProg Kof cU cgT)
    (hC : Round74ConvSpec convProg cgC) (hcg : cgT + 2 * cgC + 2000 ≤ cg) :
    Round74PieceSpecAt (round74PieceOf typeProg convProg) Kof cU cg := by
  intro n ctx L raw j p Sb c ans prow m c176 hans pre
  obtain ⟨npos, hp, st, vr, vf, bLo, bHi, plist, pfacts, cLo, cHi, c178, c181, c180, c208⟩ := pre
  have hbig := word_big n
  have σ36 := st.sigma_eq
  obtain ⟨eL, e0, e1, e2, eP, eM, eR, eW, quad, low, fit⟩ := pc_lay n
  have e4 : slotBase74 n 4 = 17 * seg n := rfl
  have e9 : slotBase74 n 9 = 22 * seg n := rfl
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  obtain ⟨rF, hjw⟩ := pc_rFits st npos hp j
  have bw := bank74_window n j
  have keep0 : PieceKeep74 ctx L raw j p Sb c ans prow m :=
    ⟨st, vr, plist, c176, c178, c180, c181, c208⟩
  unfold round74PieceOf

  refine MemSpec.bind (pcInit_spec st p c178) ?_
  rintro k₁ m₁ ⟨cum0list, f₁, cost₁⟩
  have keep₁ := keep0.frame bLo bHi f₁ fun a h ↦ by
    unfold typesW74 typeW74
    have := L.pieceStart_add_card_le p
    omega

  refine MemSpec.bind (pcTypes_spec hT npos hp vf bLo bHi pfacts keep₁ (cumOk74_zero cum0list)) ?_
  rintro k₂ m₂ ⟨convT, q, uc, done, cumσ, cost₂, keep₂, f₂⟩
  obtain ⟨st₂, vr₂, pl₂, h176₂, h178₂, h180₂, h181₂, h208₂⟩ := keep₂
  obtain ⟨cumList, cumInt, cumAll, cumBd⟩ := cumσ
  have slot4 : slotBase74 n (cumSlot74 ctx.σ) = slotBase74 n 4 := by rw [σ36]; rfl
  rw [slot4] at cumList
  have cum4 := type74_cells st₂ cumAll
  obtain ⟨-, -, -, -, db₂⟩ := st₂.dirs.dir

  refine MemSpec.bind (pcConvCall hC (step := .oldToBoundary ctx.σ) (src := bank74 j) (dst := 1)
    (Ssrc := Sb) (rowIn := prow) (s := 0) (v1 := 0) (v2 := 2) (srcCell := 181)
    (dstCell := 238) (code := 2)
    (by rw [mem_roundConversionList]; rfl) (fun h ↦ by cases h) hp st₂ vr₂ vf
    (convSource_bank j (by decide)) (by unfold bankTable74 at bLo; omega) bHi pl₂
    (fun v hv ↦ ⟨(pfacts v hv).1, (pfacts v hv).2.1⟩)
    (fun v hv ↦ (pfacts v (Finset.mem_inter.mp hv).1).2.2) h178₂ h181₂ (db₂ (.slot 1))
    (by omega) (by omega) rfl rfl rfl rfl (by omega)) ?_
  rintro k₃ m₃ ⟨c1, ⟨ok1, out1, cn1, lr1, scr1, r1⟩, rin1, st₃, f₃, cost₃⟩
  have keep₃ := PieceKeep74.frame ⟨st₂, vr₂, pl₂, h176₂, h178₂, h180₂, h181₂, h208₂⟩ bLo bHi f₃
    fun a h ↦ Or.inl (convW74_typeW n 1 a h)
  obtain ⟨-, vr₃, -, h176₃, h178₃, h180₃, -, h208₃⟩ := keep₃
  have cumList₃ := cumList.of_same (f₃.same fun a l u ↦
    convW74_off (k := 1) (k' := 4) (by decide) (by decide) cum4 a l u)

  refine MemSpec.bind (pcStep13_spec st₃ j p (viewOrder74 ctx j raw (.boundaryBridge ctx.σ))
    (convOut74 c1 (.oldToBoundary ctx.σ) true) cn1 out1 (by omega) h176₃ h178₃ scr1) ?_
  rintro k₄ m₄ ⟨rows13, st₄, f₄, cost₄⟩
  have sub₄ : ∀ a, ((128 ≤ a ∧ a < 176) ∨ s13W74 n a) → typesW74 n a := fun a h ↦ by
    rcases h with h | h
    · unfold typesW74 typeW74; omega
    · exact Or.inl (s13W74_typeW n a h)
  have keep₄ := PieceKeep74.frame ⟨st₃, vr₃, (by
      exact pl₂.of_same (f₃.same fun a l u h ↦ by
        unfold convW74 at h
        have := legEnd74_le n
        unfold bankTable74 at bLo
        omega)), h176₃, h178₃, h180₃, (by
      exact pc_hold f₃ h181₂ (by omega) (by unfold convW74; omega)),
      h208₃⟩ bLo bHi f₄ sub₄
  obtain ⟨-, vr₄, pl₄, h176₄, h178₄, h180₄, h181₄, h208₄⟩ := keep₄
  have cumList₄ := cumList₃.of_same (f₄.same fun a l u h ↦ by unfold s13W74 at h; omega)

  have lr13 : ∀ v ∈ sel74 L (.boundaryToCumulative ctx.σ) p,
      LocalRuns (viewOrder74 ctx j raw (RoundConversion.boundaryToCumulative ctx.σ).views.1)
        (pieceGround74 ctx L p) (movedRow74 ctx L j p (.boundaryToCumulative ctx.σ) v)
        (step13Row74 ctx L j p (viewOrder74 ctx j raw (.boundaryBridge ctx.σ))
          (convOut74 c1 (.oldToBoundary ctx.σ) true) v) := by
    intro v hv
    have hv' := Finset.mem_inter.mp hv
    have old := lr1 v hv
    unfold step13Row74
    rw [ite_eq_left hv'.2]
    exact (clipRow74_step13 ctx L j p v _ (cn1 v hv'.1).1.1
      (canonicalRuns_sorted (cn1 v hv'.1).1) old).1
  have shape13 : ∀ v ∈ L.piece p, CanonicalRuns (step13Row74 ctx L j p
      (viewOrder74 ctx j raw (.boundaryBridge ctx.σ)) (convOut74 c1 (.oldToBoundary ctx.σ) true) v) ∧
      ∀ x ∈ step13Row74 ctx L j p (viewOrder74 ctx j raw (.boundaryBridge ctx.σ))
        (convOut74 c1 (.oldToBoundary ctx.σ) true) v, x.2 ≤ (pieceGround74 ctx L p).card :=
    fun v hv ↦ step13Row74_shape (cn1 v hv).1 (cn1 v hv).2
  obtain ⟨-, -, -, -, db₄⟩ := st₄.dirs.dir

  refine MemSpec.bind (pcConvCall hC (step := .boundaryToCumulative ctx.σ) (src := .slot 2)
    (dst := 9) (Ssrc := slotBase74 n 2) (s := 1) (v1 := 2) (v2 := 144) (srcCell := 239)
    (dstCell := 246) (code := 2)
    (by rw [mem_roundConversionList]; rfl) (fun h ↦ by cases h) hp st₄ vr₄ vf
    (convSource_slot j (by decide) (by decide) (by decide)) le_rfl
    (Nat.add_le_add_left (type74_cells st₄ shape13) _) rows13 shape13 lr13 h178₄ (db₄ (.slot 2))
    (db₄ (.slot 9)) (by omega) (by omega) rfl rfl (by rw [σ36]; rfl) rfl (by omega)) ?_
  rintro k₅ m₅ ⟨c2, ⟨ok2, out2, cn2, lr2, scr2, r2⟩, rin2, st₅, f₅, cost₅⟩
  have keep₅ := PieceKeep74.frame ⟨st₄, vr₄, pl₄, h176₄, h178₄, h180₄, h181₄, h208₄⟩ bLo bHi f₅
    fun a h ↦ Or.inl (convW74_typeW n 9 a h)
  obtain ⟨-, vr₅, -, h176₅, h178₅, h180₅, -, h208₅⟩ := keep₅
  have cumList₅ := cumList₄.of_same (f₅.same fun a l u ↦
    convW74_off (k := 9) (k' := 4) (by decide) (by decide) cum4 a l u)
  have F5 : FrameOn (typesW74 n) m m₅ :=
    ((((f₁.mono fun a h ↦ by
      have := L.pieceStart_add_card_le p
      unfold typesW74 typeW74
      omega).trans f₂).trans
      (f₃.mono fun a h ↦ Or.inl (convW74_typeW n 1 a h))).trans (f₄.mono sub₄)).trans
      (f₅.mono fun a h ↦ Or.inl (convW74_typeW n 9 a h))
  refine MemSpec.mono (pieceBack74 (K := k₁ + (k₂ + (k₃ + (k₄ + k₅)))) hcg st st₅ vr₅ hans cLo
    cHi rF hjw h176₅ h178₅ h180₅ h208₅ r2 done ok1 ok2
    ⟨by rw [slot4]; exact cumList, cumInt, cumAll, cumBd⟩ cumList₅ out2 cn2 lr2 F5
    (by omega)) ?_
  intro k m' h
  rwa [show k₁ + (k₂ + (k₃ + (k₄ + (k₅ + k)))) = k₁ + (k₂ + (k₃ + (k₄ + k₅))) + k by omega]

public theorem round74Piece_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) :
    Round74PieceSpecAt round74Piece (fun n ↦ queryConsts74 T C C1 ε n 1000) 1000 8000 :=
  round74PieceOf_spec (round74Type_spec rep Cpos C1pos lin T) round74Conv_spec (by norm_num)

public theorem round74Piece_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ T : ℕ → ℕ,
      Round74PieceSpecAt round74Piece (fun n ↦ queryConsts74 T C C1 ε n 1000) 1000 8000 := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC ε hε
  exact ⟨C, C1, Cpos, C1pos, fun T ↦ round74Piece_spec rep Cpos.le C1pos lin T⟩

end main

#print axioms clipRow74_cum_bd
#print axioms clipRow74_step13
#print axioms canonicalRuns_sorted
#print axioms bdInsertRow_stop_le
#print axioms pcConvSet_spec
#print axioms pcPrologue_spec
#print axioms s13Setup_spec
#print axioms s13W74_typeW
#print axioms s13Interior_spec
#print axioms pc_lay
#print axioms s13Boundary_spec
#print axioms bdIndexSucc_le74
#print axioms static74_bdIdx16
#print axioms static74_member16
#print axioms s13Body_spec
#print axioms pc_sum
#print axioms pc_sum_lengths_le
#print axioms bdInsertRow_canonical
#print axioms row_len_le74
#print axioms step13Row74_shape
#print axioms s13Loop_spec
#print axioms nfFlag74_nil
#print axioms nfFlag74_snoc
#print axioms mgCheck_spec
#print axioms mgBody_eq
#print axioms mgSel_spec
#print axioms mgTail_spec
#print axioms mgBody_spec
#print axioms mgLoop_spec
#print axioms stepType74_typeSteps
#print axioms pc_static
#print axioms typesW74_ok
#print axioms typesBody_spec
#print axioms typesLoop_spec
#print axioms pieceRows74_nil
#print axioms cumOk74_zero
#print axioms pcInit_spec
#print axioms pcConvCall
#print axioms iteZeroWrites
#print axioms iteNonzeroWrites
#print axioms mgBank_spec
#print axioms mgSetup_spec
#print axioms pcAns_spec
#print axioms pcFinish_spec
#print axioms PieceKeep74.frame
#print axioms pcTypes_spec
#print axioms pcStep13_spec
#print axioms bank74_succ_base
#print axioms pcMerge_spec
#print axioms mem_pieceRows74_iff
#print axioms readout74_eq
#print axioms convAll74_type
#print axioms sum_flatMap_range
#print axioms sum_roundConversionList
#print axioms pc_cost_le
#print axioms pc_rFits
#print axioms pieceBack74
#print axioms round74PieceOf_spec
#print axioms round74Piece_spec
#print axioms round74Piece_constants

end BaselineAudit
