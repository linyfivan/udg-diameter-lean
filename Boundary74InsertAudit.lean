module

public import Boundary74LayerAudit
public import RowList74Audit
public import Order74SortAudit
public import View74RowsAudit
import all RealRam

namespace BaselineAudit
open UDG.Ram

section logic
variable {n : ℕ}

@[expose] public noncomputable def bdInsertRow (as : List (ℕ × ℕ)) (G : SimpleGraph (Fin n))
    (r : ℤ) (s : Fin n) (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) : List (ℕ × ℕ) :=
  unionRuns as (unitRuns (layerPositions G r s order ground).sort)

public theorem bdInsert_sorted {xs ord : List ℕ} (nd : xs.Nodup)
    (h : IsStableOrder (fun i ↦ xs.getD i 0 * 0 + xs.getD i 0) xs.length ord) :
    ord.map (fun i ↦ xs.getD i 0) = xs.toFinset.sort := by
  have perm : (ord.map (fun i ↦ xs.getD i 0)).Perm xs := by
    refine (h.1.map (fun i ↦ xs.getD i 0)).trans ?_
    refine List.Perm.of_eq (List.ext_getElem (by simp) fun i h1 h2 ↦ ?_)
    simp [List.getD_eq_getElem?_getD, h2]
  have pw : (ord.map (fun i ↦ xs.getD i 0)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine h.2.imp ?_
    intro a b hab
    unfold StableBefore at hab
    simp only [Nat.mul_zero, Nat.zero_add] at hab
    omega
  have nd' : (ord.map (fun i ↦ xs.getD i 0)).Nodup := perm.nodup_iff.mpr nd
  rw [← (List.toFinset_sort (· ≤ ·) nd').mpr pw, List.toFinset_eq_of_perm _ _ perm]

public theorem bdInsert_unitRuns (S : Finset ℕ) :
    (∀ x ∈ unitRuns S.sort, x.1 < x.2) ∧
      (unitRuns S.sort).Pairwise (fun a b ↦ a.1 ≤ b.1) ∧
      runSet (unitRuns S.sort) = (S : Set ℕ) ∧ (unitRuns S.sort).length = S.card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact Nat.lt_succ_self p
  · unfold unitRuns
    rw [List.pairwise_map]
    exact Finset.pairwise_sort _ _
  · rw [runSet_unitRuns]
    ext x
    simp
  · simp [unitRuns, Finset.length_sort]

public theorem bdInsertRow_spec (G : SimpleGraph (Fin n)) (r : ℤ) (order : Fin n ≃ Fin n)
    (ground : Finset (Fin n)) (prev : Fin n → Set (Fin n)) (s : Fin n) {as : List (ℕ × ℕ)}
    (posA : ∀ x ∈ as, x.1 < x.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (old : LocalRuns order ground (prev s) as) :
    LocalRuns order ground (pieceBoundary G r (ground : Set (Fin n)) prev s)
        (bdInsertRow as G r s order ground) ∧
      CanonicalRuns (bdInsertRow as G r s order ground) ∧
      (bdInsertRow as G r s order ground).length ≤
        as.length + (boundaryInsertions G r s ground).card := by
  obtain ⟨posB, sortB, cover, len⟩ := bdInsert_unitRuns (layerPositions G r s order ground)
  obtain ⟨rep, can, hl⟩ :=
    pieceBoundary_localRuns G r order ground prev s posA sortA posB sortB old cover
  refine ⟨rep, can, hl.trans ?_⟩
  rw [len, layerPositions_card]

end logic

public theorem bdInsert_static {w n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem w} (h : Static74 m ctx L) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    {S : ℕ → Prop} (f : FrameOn S m m')
    (off : ∀ i, S i → i < 192 ∨ regionBase n .bfsWork ≤ i) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have e1 : low74Dir = 192 := rfl
  have e2 : cstackBase = 256 := rfl
  refine h.of_same fits (f.same fun i l u hS ↦ ?_) (f.same fun i l u hS ↦ ?_)
    (f.same fun i l u hS ↦ ?_)
  all_goals (rcases off i hS with h' | h' <;> omega)

macro "bi_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

@[expose] public def bdInsertLayerSetup : Stmt :=
  .seq (copyWordCell 160 128) (.seq (bumpCell 129 dir74R0 161 1)
    (.seq (addConstCell 129 129 1) (.seq (copyWordCell 162 130)
    (.seq (copyWordCell 163 131) (copyWordCell 164 132)))))

@[expose] public def bdInsertLayer : Stmt :=
  .seq bdInsertLayerSetup (.seq (boundary74Layer 128) (copyWordCell 146 171))

public theorem bdInsertLayerSetup_spec {w s j r0 a b c : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (c160 : Holds m 160 s) (c161 : Holds m 161 j) (c202 : Holds m 202 r0)
    (c162 : Holds m 162 a) (c163 : Holds m 163 b) (c164 : Holds m 164 c) :
    MemSpec bdInsertLayerSetup m fun k m' ↦
      Holds m' 128 s ∧ Holds m' 129 (r0 + j + 1) ∧ Holds m' 130 a ∧ Holds m' 131 b ∧
      Holds m' 132 c ∧ FrameOn (fun i ↦ 128 ≤ i ∧ i < 133) m m' ∧ k = 30 := by
  unfold bdInsertLayerSetup
  rw [show dir74R0 = 202 from rfl]
  mstep copyWordCell_spec c160
  mstep bumpCell_spec (mult := 1) (a := r0) (b := j) (by vr_read c202) (by vr_read c161)
  mstep addConstCell_spec (k := 1) (a := r0 + 1 * j) (by vr_read)
  mstep copyWordCell_spec (by vr_read c162)
  mstep copyWordCell_spec (by vr_read c163)
  mlast copyWordCell_spec (by vr_read c164)
  exact ⟨by vr_read, by vr_val, by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

public theorem bdInsertLayer_spec {w n j r0 r memBase rankBase W : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem w} (h : Static74 m ctx L)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {s : Fin n} (hs : s ∈ L.bd)
    (hr : r0 + j + 1 = r) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (memLo : regionBase n .bfsWork ≤ memBase) (memHi : memBase + n ≤ W)
    (rankLo : regionBase n .bfsWork ≤ rankBase) (rankHi : rankBase + n ≤ W)
    (outFits : W + n < 2 ^ w) (rFits : r < 2 ^ w)
    (c160 : Holds m 160 s) (c161 : Holds m 161 j) (c202 : Holds m 202 r0)
    (c162 : Holds m 162 memBase) (c163 : Holds m 163 rankBase) (c164 : Holds m 164 W)
    (memWords : ∀ x : Fin n, Holds m (memBase + x) (if x ∈ ground then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (rankBase + x) (localRank order ground x)) :
    MemSpec bdInsertLayer m fun k m' ↦
      PositionWords W (layerRankList ctx.graph s r order ground) m' ∧
      Holds m' 171 (layerRankList ctx.graph s r order ground).length ∧
      Static74 m' ctx L ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 150) ∨ i = 171 ∨ (W ≤ i ∧ i < W + n)) m m' ∧
      k ≤ 76 * (boundaryInsertions ctx.graph (r : ℤ) s Finset.univ).card + 248 := by
  subst hr
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have big : 256 ≤ 2 ^ w := by omega
  unfold bdInsertLayer
  refine MemSpec.bind (bdInsertLayerSetup_spec big c160 c161 c202 c162 c163 c164) ?_
  rintro k₁ m₁ ⟨h128, h129, h130, h131, h132, f₁, rfl⟩
  have rd₁ : ∀ i, i < 2 ^ w → 133 ≤ i → m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i fi hi ↦ f₁.read fi (by omega)
  have st₁ : Static74 m₁ ctx L := bdInsert_static h fits f₁ fun i hi ↦ Or.inl (by omega)
  refine MemSpec.bind (boundary74Layer_spec (C := 128) st₁ order ground hs
    (by unfold low74Dir; omega) fits memLo memHi rankLo rankHi outFits rFits h128 h129 h130 h131
    h132 (fun x ↦ (rd₁ _ (by omega) (by omega)).trans (memWords x))
    (fun x ↦ (rd₁ _ (by omega) (by omega)).trans (rankWords x))) ?_
  rintro k₂ m₂ ⟨pw, c146, same₂, keep₂, st₂, cost₂⟩
  have lenLe : (layerRankList ctx.graph s (r0 + j + 1) order ground).length ≤ n := by
    have conn : ctx.graph.Connected := h.valid.connected
    obtain ⟨-, -, lenEq, -⟩ := layerRankList_spec conn s (r0 + j + 1) order ground
    rw [lenEq]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  mlast copyWordCell_spec c146
  have f₂ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 150) ∨ i = 171 ∨ (W ≤ i ∧ i < W + n)) m₁ m₂ := by
    intro i fi hi
    by_cases lo : i < 133
    · exact same₂.read fi (by omega) lo
    · exact keep₂.read fi (by omega) (by omega)
  have f₃ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 150) ∨ i = 171 ∨ (W ≤ i ∧ i < W + n)) m₂
      (cellUpdate m₂ 171
        (.word (BitVec.ofNat w (layerRankList ctx.graph s (r0 + j + 1) order ground).length))) :=
    FrameOn.update (FrameOn.refl _ _) (by omega) (Or.inr (Or.inl rfl))
  refine ⟨fun i hi ↦ ?_, by vr_read, bdInsert_static st₂ fits f₃ fun i hi ↦ ?_,
    ((f₁.mono fun i hi ↦ Or.inl (by omega)).trans f₂).trans f₃, by omega⟩
  · rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact pw i hi
  · rcases hi with hi | hi | hi <;> omega

@[expose] public def bdInsertSortSetup : Stmt :=
  .seq (copyWordCell 171 128)
  (.seq (subCells 129 128 128)
  (.seq (copyWordCell 164 130)
  (.seq (copyWordCell 164 131)
  (.seq (order74OpCells .add 132 dir74Clog dir74Clog)
  (.seq (bumpCell 133 164 dir74N 1)
  (.seq (addConstCell 133 133 1)
  (.seq (bumpCell 134 164 dir74N 2)
  (.seq (addConstCell 134 134 4)
  (.seq (bumpCell 135 164 dir74N 3) (addConstCell 135 135 6))))))))))

@[expose] public def bdInsertUnitSetup : Stmt :=
  .seq (bumpCell 129 135 171 2) (.seq (bumpCell 130 164 dir74N 6) (addConstCell 130 130 6))

@[expose] public def bdInsertUnitBody : Stmt :=
  .seq (derefWordCell 129 0 131)
  (.seq (storeWordDeref 131 130 0)
  (.seq (addConstCell 131 131 1)
  (.seq (storeWordDeref 131 130 1)
  (.seq (addConstCell 129 129 1)
  (.seq (addConstCell 130 130 3) (subConstCell 128 128 1))))))

@[expose] public def bdInsertUnitLoop : Stmt := whileCell 128 bdInsertUnitBody

@[expose] public def bdInsertSortRun : Stmt :=
  .seq bdInsertSortSetup (.seq (order74SortProgram 128) (.seq bdInsertUnitSetup bdInsertUnitLoop))

@[expose] public def bdInsertSort : Stmt := iteCell 171 skipStmt bdInsertSortRun

public theorem bdInsertSortSetup_spec {w n ℓ W K : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (KFit : K < 2 ^ w) (nCell : Holds m 193 n) (cCell : Holds m 194 ℓ) (c164 : Holds m 164 W)
    (c171 : Holds m 171 K) :
    MemSpec bdInsertSortSetup m fun k m' ↦
      Holds m' 128 K ∧ Holds m' 129 0 ∧ Holds m' 130 W ∧ Holds m' 131 W ∧
      Holds m' 132 (2 * ℓ) ∧ Holds m' 133 (W + n + 1) ∧ Holds m' 134 (W + 2 * n + 4) ∧
      Holds m' 135 (W + 3 * n + 6) ∧ FrameOn (fun i ↦ 128 ≤ i ∧ i < 136) m m' ∧ k = 71 := by
  unfold bdInsertSortSetup
  rw [show dir74N = 193 from rfl, show dir74Clog = 194 from rfl]
  mstep copyWordCell_spec c171
  mstep subCells_spec (a := K) (b := K) (by vr_read) (by vr_read)
  mstep copyWordCell_spec (by vr_read c164)
  mstep copyWordCell_spec (by vr_read c164)
  mstep order74AddCells_spec (a := ℓ) (b := ℓ) (by vr_read cCell) (by vr_read cCell)
  mstep bumpCell_spec (mult := 1) (a := W) (b := n) (by vr_read c164) (by vr_read nCell)
  mstep addConstCell_spec (k := 1) (a := W + 1 * n) (by vr_read)
  mstep bumpCell_spec (mult := 2) (a := W) (b := n) (by vr_read c164) (by vr_read nCell)
  mstep addConstCell_spec (k := 4) (a := W + 2 * n) (by vr_read)
  mstep bumpCell_spec (mult := 3) (a := W) (b := n) (by vr_read c164) (by vr_read nCell)
  mlast addConstCell_spec (k := 6) (a := W + 3 * n) (by vr_read)
  exact ⟨by vr_read, by vr_val, by vr_read, by vr_read, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_frame, rfl⟩

public theorem bdInsertUnitSetup_spec {w n W out K : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (nCell : Holds m 193 n) (c164 : Holds m 164 W) (c135 : Holds m 135 out)
    (c171 : Holds m 171 K) :
    MemSpec bdInsertUnitSetup m fun k m' ↦
      Holds m' 129 (out + 2 * K) ∧ Holds m' 130 (W + 6 * n + 6) ∧
      FrameOn (fun i ↦ i = 129 ∨ i = 130) m m' ∧ k = 28 := by
  unfold bdInsertUnitSetup
  rw [show dir74N = 193 from rfl]
  mstep bumpCell_spec (mult := 2) c135 c171
  mstep bumpCell_spec (mult := 6) (a := W) (b := n) (by vr_read c164) (by vr_read nCell)
  mlast addConstCell_spec (k := 6) (a := W + 6 * n) (by vr_read)
  exact ⟨by vr_read, by vr_val, by vr_frame, rfl⟩

public theorem bdInsertUnitLoop_spec {w src dst : ℕ} {ps : List ℕ} {m : Mem w}
    (big : 256 ≤ 2 ^ w) (srcLo : 132 ≤ src) (sep : src + ps.length ≤ dst)
    (fit : dst + 3 * ps.length < 2 ^ w) (vals : ∀ x ∈ ps, x + 1 < 2 ^ w)
    (c128 : Holds m 128 ps.length) (c129 : Holds m 129 src) (c130 : Holds m 130 dst)
    (data : ∀ r (h : r < ps.length), Holds m (src + r) ps[r]) :
    MemSpec bdInsertUnitLoop m fun k m' ↦
      RunPairWords m' dst (unitRuns ps) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 132) ∨ (dst ≤ i ∧ i < dst + 3 * ps.length)) m m' ∧
      k ≤ 49 * ps.length + 3 := by
  let Inv : ℕ → Mem w → Prop := fun i m' ↦ i ≤ ps.length ∧ Holds m' 128 i ∧
    Holds m' 129 (src + (ps.length - i)) ∧ Holds m' 130 (dst + 3 * (ps.length - i)) ∧
    RunPairWords m' dst (unitRuns (ps.take (ps.length - i))) ∧
    FrameOn (fun i ↦ (128 ≤ i ∧ i < 132) ∨ (dst ≤ i ∧ i < dst + 3 * ps.length)) m m'
  refine MemSpec.mono (MemSpec.countdown_const (c := 45) Inv (slot := 128) (by omega) ?_ ?_
    (N := ps.length) ?_) ?_
  · rintro i m' ⟨hi, c, -⟩
    exact ⟨by omega, c⟩
  · rintro i m₀ ⟨hi, c0, c1, c2, runs, fr⟩
    obtain ⟨d, hd⟩ : ∃ d, d = ps.length - (i + 1) := ⟨_, rfl⟩
    rw [← hd] at c1 c2 runs
    have dK : d < ps.length := by omega
    have e1 : ps.length - i = d + 1 := by omega
    have vd := vals _ (List.getElem_mem dK)
    have hv : Holds m₀ (src + d) ps[d] :=
      (fr.read (by omega) (by omega)).trans (data d dK)
    unfold bdInsertUnitBody
    mstep derefWordCell_spec (off := 0) (p := src + d) c1 (by rw [Nat.add_zero]; exact hv)
    mstep storeWordDeref_spec (off := 0) (p := dst + 3 * d) (v := BitVec.ofNat w ps[d])
      (by vr_read) (by vr_read c2)
    mstep addConstCell_spec (k := 1) (a := ps[d]) (by vr_read)
    mstep storeWordDeref_spec (off := 1) (p := dst + 3 * d) (v := BitVec.ofNat w (ps[d] + 1))
      (by vr_read) (by vr_read c2)
    mstep addConstCell_spec (k := 1) (a := src + d) (by vr_read c1)
    mstep addConstCell_spec (k := 3) (a := dst + 3 * d) (by vr_read c2)
    mlast subConstCell_spec (k := 1) (a := i + 1) (by vr_read c0)
    have lenD : (unitRuns (ps.take d)).length = d := by
      simp [unitRuns, List.length_take]
      omega
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, by vr_frame⟩, by omega⟩
    rw [e1, List.take_succ_eq_append_getElem dK, unitRuns, List.map_append,
      runPairWords_append_iff]
    refine ⟨runPairWords_of_same runs ?_
      (by simp only [List.length_map, List.length_take]; omega), ?_⟩
    · change Same dst (dst + 3 * (unitRuns (ps.take d)).length) _ _
      rw [lenD]
      bi_same
    · have e2 : (List.map (fun p ↦ (p, p + 1)) (List.take d ps)).length = d := lenD
      rw [e2]
      refine ⟨by omega, vd, ?_, ?_, trivial⟩
      · simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero]
      · simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero]
  · refine ⟨le_rfl, c128, by simpa using c129, by simpa using c130, by simp [unitRuns,
      RunPairWords], FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, runs, fr⟩, hk⟩
    refine ⟨by simpa using runs, fr, by omega⟩

public theorem bdInsertSortRun_spec {w n W : ℕ} {xs : List ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (wLo : 256 ≤ W) (fit : W + 9 * n + 6 < 2 ^ w) (digits : 2 * Nat.clog 2 (n + 2) ≤ w)
    (nd : xs.Nodup) (len : xs.length ≤ n) (vals : ∀ x ∈ xs, x < n)
    (nCell : Holds m 193 n) (cCell : Holds m 194 (Nat.clog 2 (n + 2)))
    (c164 : Holds m 164 W) (c171 : Holds m 171 xs.length) (words : PositionWords W xs m) :
    MemSpec bdInsertSortRun m fun k m' ↦
      RunPairWords m' (W + 6 * n + 6) (unitRuns xs.toFinset.sort) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 142) ∨ (W + n ≤ i ∧ i < W + 9 * n + 6)) m m' ∧
      k ≤ 40 * (xs.length * Nat.clog 2 (n + 2)) + 46 * Nat.clog 2 (n + 2) +
        235 * xs.length + 143 := by
  set ℓ := Nat.clog 2 (n + 2) with hℓ
  set K := xs.length with hK
  unfold bdInsertSortRun
  refine MemSpec.bind (bdInsertSortSetup_spec big (by omega) nCell cCell c164 c171) ?_
  rintro k₁ m₁ ⟨h128, h129, h130, h131, h132, h133, h134, h135, f₁, rfl⟩
  have rd₁ : ∀ i, i < 2 ^ w → 136 ≤ i → m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i fi hi ↦ f₁.read fi (by omega)
  have hiVals : ∀ i, i < K → m₁ (BitVec.ofNat w (W + i)) =
      some (.word (BitVec.ofNat w (xs.getD i 0))) := fun i hi ↦ by
    rw [rd₁ _ (by omega) (by omega), List.getD_eq_getElem _ _ hi]
    exact words i hi
  have hn : n < 2 ^ ℓ := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) (n + 2)
    rw [← hℓ] at this
    omega
  have keysFit : ∀ i, i < K → (xs.getD i 0 * 0 + xs.getD i 0) * K + i < 2 ^ (2 * ℓ) := by
    intro i hi
    have hl : xs.getD i 0 < n := by
      rw [List.getD_eq_getElem _ _ hi]
      exact vals _ (List.getElem_mem hi)
    have h1 : (xs.getD i 0 + 1) * K ≤ n * n := Nat.mul_le_mul hl len
    have h2 : n * n ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul hn.le hn.le
    rw [show 2 * ℓ = ℓ + ℓ by omega, pow_add, Nat.mul_zero, Nat.zero_add]
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  refine MemSpec.bind (order74Sort_spec (C := 128) (k := K) (s := 0) (A := W) (B := W)
    (R := 2 * ℓ) (a := W + n + 1) (b := W + 2 * n + 4) (out := W + 3 * n + 6)
    (hi := fun i ↦ xs.getD i 0) (lo := fun i ↦ xs.getD i 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) digits keysFit
    h128 h129 h130 h131 h132 h133 h134 h135 hiVals hiVals) ?_
  rintro k₂ m₂ ⟨ord, so, outs, same₂, frame₂, cost₂⟩
  have hps := bdInsert_sorted nd so
  have ordLen : ord.length = K := so.length
  have f₂ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 142) ∨ (W + n ≤ i ∧ i < W + 9 * n + 6)) m₁ m₂ := by
    intro i fi hi
    by_cases lo : i < 136
    · exact same₂.read fi (by omega) lo
    · exact frame₂ i fi (by omega) (by omega) (by omega)
  have rd₂ : ∀ i, i < 2 ^ w → 142 ≤ i → i < W + n → m₂ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i fi hi hw ↦ (f₂.read fi (by omega)).trans (rd₁ i fi (by omega))
  have c135 : Holds m₂ 135 (W + 3 * n + 6) := (same₂.read (by omega) (by omega) (by omega)).trans h135
  refine MemSpec.bind (bdInsertUnitSetup_spec big ((rd₂ _ (by omega) (by omega) (by omega)).trans
    nCell) ((rd₂ _ (by omega) (by omega) (by omega)).trans c164) c135
    ((rd₂ _ (by omega) (by omega) (by omega)).trans c171)) ?_
  rintro k₃ m₃ ⟨u129, u130, f₃, rfl⟩
  have c128 : Holds m₃ 128 (ord.map (fun i ↦ xs.getD i 0)).length := by
    rw [List.length_map, ordLen]
    exact (f₃.read (by omega) (by omega)).trans
      ((same₂.read (by omega) (by omega) (by omega)).trans h128)
  have data : ∀ r (h : r < (ord.map (fun i ↦ xs.getD i 0)).length),
      Holds m₃ (W + 3 * n + 6 + 2 * K + r) (ord.map (fun i ↦ xs.getD i 0))[r] := by
    intro r h
    have hr : r < ord.length := by simpa using h
    have := (outs r hr).2.2
    simp only [Nat.mul_zero, Nat.zero_add] at this
    rw [List.getElem_map]
    exact (f₃.read (by omega) (by omega)).trans this
  have vals' : ∀ x ∈ ord.map (fun i ↦ xs.getD i 0), x + 1 < 2 ^ w := by
    intro x hx
    rw [hps, Finset.mem_sort, List.mem_toFinset] at hx
    have := vals x hx
    omega
  refine MemSpec.mono (bdInsertUnitLoop_spec big (by omega) (by simp only [List.length_map]; omega)
    (by simp only [List.length_map]; omega) vals' c128 u129 u130 data) ?_
  rintro k₄ m₄ ⟨runs, f₄, cost₄⟩
  simp only [List.length_map, ordLen] at f₄ cost₄
  refine ⟨hps ▸ runs, ((f₁.mono fun i hi ↦ Or.inl (by omega)).trans f₂).trans
    ((f₃.mono fun i hi ↦ Or.inl (by omega)).trans (f₄.mono fun i hi ↦ by omega)), ?_⟩
  have e : (20 * K + 23) * (2 * ℓ) = 40 * (K * ℓ) + 46 * ℓ := by ring
  omega

public theorem bdInsertSort_spec {w n W : ℕ} {xs : List ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (wLo : 256 ≤ W) (fit : W + 9 * n + 6 < 2 ^ w) (digits : 2 * Nat.clog 2 (n + 2) ≤ w)
    (nd : xs.Nodup) (len : xs.length ≤ n) (vals : ∀ x ∈ xs, x < n)
    (nCell : Holds m 193 n) (cCell : Holds m 194 (Nat.clog 2 (n + 2)))
    (c164 : Holds m 164 W) (c171 : Holds m 171 xs.length) (words : PositionWords W xs m) :
    MemSpec bdInsertSort m fun k m' ↦
      RunPairWords m' (W + 6 * n + 6) (unitRuns xs.toFinset.sort) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 142) ∨ (W + n ≤ i ∧ i < W + 9 * n + 6)) m m' ∧
      k ≤ 400 * (xs.length * (Nat.clog 2 (n + 2) + 1)) + 5 := by
  unfold bdInsertSort
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hx
    refine MemSpec.iteCell_zero (by rw [c171]; simp) ?_ (by omega)
    refine MemSpec.mono (skipStmt_spec m) ?_
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by simp [unitRuns, RunPairWords], FrameOn.refl _ _, by omega⟩
  · refine MemSpec.iteCell_nonzero c171 (ofNat_word_ne_zero hpos (by omega)) ?_ (by omega)
    refine MemSpec.mono (bdInsertSortRun_spec big wLo fit digits nd len vals nCell cCell c164
      c171 words) ?_
    rintro k m' ⟨runs, f, cost⟩
    refine ⟨runs, f, ?_⟩
    have l1 : Nat.clog 2 (n + 2) ≤ xs.length * Nat.clog 2 (n + 2) :=
      Nat.le_mul_of_pos_left _ hpos
    have e : xs.length * (Nat.clog 2 (n + 2) + 1) =
        xs.length * Nat.clog 2 (n + 2) + xs.length := by ring
    omega

@[expose] public def bdInsertReadSetup : Stmt :=
  .seq (copyWordCell 165 132) (.seq (copyWordCell 166 133) (.seq (copyWordCell 167 134)
    (.seq (bumpCell 135 164 dir74N 9) (addConstCell 135 135 6))))

@[expose] public def bdInsertRead : Stmt := .seq bdInsertReadSetup (rowListRead 128)

public theorem bdInsertReadSetup_spec {w n W bS kS iS : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (nCell : Holds m 193 n) (c164 : Holds m 164 W) (c165 : Holds m 165 bS)
    (c166 : Holds m 166 kS) (c167 : Holds m 167 iS) :
    MemSpec bdInsertReadSetup m fun k m' ↦
      Holds m' 132 bS ∧ Holds m' 133 kS ∧ Holds m' 134 iS ∧ Holds m' 135 (W + 9 * n + 6) ∧
      FrameOn (fun i ↦ 132 ≤ i ∧ i < 136) m m' ∧ k = 34 := by
  unfold bdInsertReadSetup
  rw [show dir74N = 193 from rfl]
  mstep copyWordCell_spec c165
  mstep copyWordCell_spec (by vr_read c166)
  mstep copyWordCell_spec (by vr_read c167)
  mstep bumpCell_spec (mult := 9) (a := W) (b := n) (by vr_read c164) (by vr_read nCell)
  mlast addConstCell_spec (k := 6) (a := W + 9 * n) (by vr_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_val, by vr_frame, rfl⟩

public theorem bdInsertRead_spec {w n W bS kS iS : ℕ} {rowsS : List (List (ℕ × ℕ))}
    {as : List (ℕ × ℕ)} {m : Mem w}
    (big : 256 ≤ 2 ^ w) (wLo : 256 ≤ W) (listS : RowListBuild74 m bS kS rowsS)
    (hi : iS < rowsS.length) (has : rowsS[iS]? = some as) (srcLo : 140 ≤ bS)
    (sep : bS + kS + 1 + 3 * runsBefore rowsS rowsS.length ≤ W ∨
      W + 9 * n + 6 + 3 * as.length ≤ bS)
    (fit : W + 9 * n + 6 + 3 * as.length < 2 ^ w)
    (nCell : Holds m 193 n) (c164 : Holds m 164 W) (c165 : Holds m 165 bS)
    (c166 : Holds m 166 kS) (c167 : Holds m 167 iS) :
    MemSpec bdInsertRead m fun k m' ↦
      RunPairWords m' (W + 9 * n + 6) as ∧ Holds m' 135 (W + 9 * n + 6) ∧
      Holds m' 136 as.length ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 140) ∨
        (W + 9 * n + 6 ≤ i ∧ i < W + 9 * n + 6 + 3 * as.length)) m m' ∧
      k ≤ 50 * as.length + 98 := by
  have e : rowsS[iS] = as := by
    rw [List.getElem?_eq_getElem hi] at has
    exact Option.some.inj has
  have fitL := listS.2.1
  unfold bdInsertRead
  refine MemSpec.bind (bdInsertReadSetup_spec big nCell c164 c165 c166 c167) ?_
  rintro k₁ m₁ ⟨h132, h133, h134, h135, f₁, rfl⟩
  have list₁ : RowListBuild74 m₁ bS kS rowsS := listS.of_same (f₁.same fun i l u ↦ by omega)
  have read : MemSpec (rowListRead 128) m₁ fun c m' ↦
      RunPairWords m' (W + 9 * n + 6) rowsS[iS] ∧
      m' (BitVec.ofNat w (128 + 8)) = some (.word (BitVec.ofNat w rowsS[iS].length)) ∧
      RowListBuild74 m' bS kS rowsS ∧
      m' (BitVec.ofNat w (128 + 4)) = some (.word (BitVec.ofNat w bS)) ∧
      m' (BitVec.ofNat w (128 + 5)) = some (.word (BitVec.ofNat w kS)) ∧
      m' (BitVec.ofNat w (128 + 6)) = some (.word (BitVec.ofNat w iS)) ∧
      m' (BitVec.ofNat w (128 + 7)) = some (.word (BitVec.ofNat w (W + 9 * n + 6))) ∧
      Keeps (128 + 12) (W + 9 * n + 6) (W + 9 * n + 6 + 3 * rowsS[iS].length) m₁ m' ∧
      Same 0 128 m₁ m' ∧ c ≤ 50 * rowsS[iS].length + 64 := by
    rcases sep with below | above
    · exact rowListRead_spec_above (C := 128) (by omega) list₁ hi (by omega) (by rw [e]; omega)
        h132 h133 h134 h135
    · exact rowListRead_spec_below (C := 128) (by omega) list₁ hi (by rw [e]; omega)
        h132 h133 h134 h135
  refine MemSpec.mono read ?_
  rintro c m' ⟨words, c136, -, -, -, -, c135, keep, same, cost⟩
  rw [e] at words c136 keep cost
  have f₂ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 140) ∨
      (W + 9 * n + 6 ≤ i ∧ i < W + 9 * n + 6 + 3 * as.length)) m₁ m' := by
    intro i fi hi
    by_cases lo : i < 128
    · exact same.read fi (by omega) lo
    · exact keep.read fi (by omega) (by omega)
  exact ⟨words, c135, c136, (f₁.mono fun i hi ↦ Or.inl (by omega)).trans f₂, by omega⟩

@[expose] public def bdInsertUnionSetup : Stmt :=
  .seq (copyWordCell 136 129) (.seq (copyWordCell 135 130) (.seq (copyWordCell 171 131)
  (.seq (bumpCell 132 164 dir74N 6) (.seq (addConstCell 132 132 6)
  (.seq (bumpCell 133 135 136 3) (copyWordCell 133 172))))))

@[expose] public def bdInsertUnion : Stmt := .seq bdInsertUnionSetup (unionRunsProgram 128)

public theorem bdInsertUnionSetup_spec {w n W O a b : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (nCell : Holds m 193 n) (c164 : Holds m 164 W) (c135 : Holds m 135 O)
    (c136 : Holds m 136 a) (c171 : Holds m 171 b) :
    MemSpec bdInsertUnionSetup m fun k m' ↦
      Holds m' 129 a ∧ Holds m' 130 O ∧ Holds m' 131 b ∧ Holds m' 132 (W + 6 * n + 6) ∧
      Holds m' 133 (O + 3 * a) ∧ Holds m' 172 (O + 3 * a) ∧
      FrameOn (fun i ↦ (129 ≤ i ∧ i < 134) ∨ i = 172) m m' ∧ k = 45 := by
  unfold bdInsertUnionSetup
  rw [show dir74N = 193 from rfl]
  mstep copyWordCell_spec c136
  mstep copyWordCell_spec (by vr_read c135)
  mstep copyWordCell_spec (by vr_read c171)
  mstep bumpCell_spec (mult := 6) (a := W) (b := n) (by vr_read c164) (by vr_read nCell)
  mstep addConstCell_spec (k := 6) (a := W + 6 * n) (by vr_read)
  mstep bumpCell_spec (mult := 3) (a := O) (b := a) (by vr_read c135) (by vr_read c136)
  mlast copyWordCell_spec (src := 133) (dst := 172) (by vr_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_val, by vr_read, by vr_read, by vr_frame, rfl⟩

public theorem bdInsertUnion_spec {w n W : ℕ} {as bs : List (ℕ × ℕ)} {m : Mem w}
    (big : 256 ≤ 2 ^ w) (wLo : 256 ≤ W) (bsLen : bs.length ≤ n)
    (fit : W + 9 * n + 6 + 6 * as.length + 3 * bs.length < 2 ^ w)
    (nCell : Holds m 193 n) (c164 : Holds m 164 W) (c135 : Holds m 135 (W + 9 * n + 6))
    (c136 : Holds m 136 as.length) (c171 : Holds m 171 bs.length)
    (wa : RunPairWords m (W + 9 * n + 6) as) (wb : RunPairWords m (W + 6 * n + 6) bs) :
    MemSpec bdInsertUnion m fun k m' ↦
      RunPairWords m' (W + 9 * n + 6 + 3 * as.length) (unionRuns as bs) ∧
      Holds m' 134 (unionRuns as bs).length ∧ Holds m' 172 (W + 9 * n + 6 + 3 * as.length) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 142) ∨ i = 172 ∨
        (W + 9 * n + 6 + 3 * as.length ≤ i ∧
          i < W + 9 * n + 6 + 3 * as.length + 3 * (as.length + bs.length))) m m' ∧
      k ≤ 120 * (as.length + bs.length) + 63 := by
  unfold bdInsertUnion
  refine MemSpec.bind (bdInsertUnionSetup_spec big nCell c164 c135 c136 c171) ?_
  rintro k₁ m₁ ⟨h129, h130, h131, h132, h133, h172, f₁, rfl⟩
  refine MemSpec.mono (unionRunsProgram_spec (C := 128) (a := W + 9 * n + 6)
    (b := W + 6 * n + 6) (p := W + 9 * n + 6 + 3 * as.length) (by omega) (by omega) (by omega)
    (by omega) (by omega) h129 h130 h131 h132 h133
    (runPairWords_of_same wa (f₁.same fun i l u ↦ by omega) (by omega))
    (runPairWords_of_same wb (f₁.same fun i l u ↦ by omega) (by omega))) ?_
  rintro c m' ⟨words, -, c134, -, -, keep, same, cost⟩
  have f₂ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 142) ∨ i = 172 ∨
      (W + 9 * n + 6 + 3 * as.length ≤ i ∧
        i < W + 9 * n + 6 + 3 * as.length + 3 * (as.length + bs.length))) m₁ m' := by
    intro i fi hi
    by_cases lo : i < 128
    · exact same.read fi (by omega) lo
    · exact keep.read fi (by omega) (by omega)
  refine ⟨words, c134, (keep.read (by omega) (by omega) (by omega)).trans h172,
    (f₁.mono fun i hi ↦ by omega).trans f₂, by omega⟩

@[expose] public def bdInsertAppendSetup : Stmt :=
  .seq (copyWordCell 134 136) (.seq (copyWordCell 168 132) (.seq (copyWordCell 169 133)
  (.seq (copyWordCell 170 134) (copyWordCell 172 135))))

@[expose] public def bdInsertAppend : Stmt := .seq bdInsertAppendSetup (rowListAppend 128)

public theorem bdInsertAppendSetup_spec {w P bC kC iC r : ℕ} {m : Mem w} (big : 256 ≤ 2 ^ w)
    (c134 : Holds m 134 r) (c168 : Holds m 168 bC) (c169 : Holds m 169 kC)
    (c170 : Holds m 170 iC) (c172 : Holds m 172 P) :
    MemSpec bdInsertAppendSetup m fun k m' ↦
      Holds m' 132 bC ∧ Holds m' 133 kC ∧ Holds m' 134 iC ∧ Holds m' 135 P ∧ Holds m' 136 r ∧
      FrameOn (fun i ↦ 132 ≤ i ∧ i < 137) m m' ∧ k = 20 := by
  unfold bdInsertAppendSetup
  mstep copyWordCell_spec c134
  mstep copyWordCell_spec (by vr_read c168)
  mstep copyWordCell_spec (by vr_read c169)
  mstep copyWordCell_spec (by vr_read c170)
  mlast copyWordCell_spec (by vr_read c172)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

public theorem bdInsertAppend_spec {w P bC kC : ℕ} {rowsC : List (List (ℕ × ℕ))}
    {row : List (ℕ × ℕ)} {m : Mem w} (big : 256 ≤ 2 ^ w) (pLo : 140 ≤ P)
    (below : P + 3 * row.length ≤ bC) (room : rowsC.length < kC)
    (fit : bC + kC + 1 + 3 * (runsBefore rowsC rowsC.length + row.length) < 2 ^ w)
    (listC : RowListBuild74 m bC kC rowsC) (src : RunPairWords m P row)
    (c134 : Holds m 134 row.length) (c168 : Holds m 168 bC) (c169 : Holds m 169 kC)
    (c170 : Holds m 170 rowsC.length) (c172 : Holds m 172 P) :
    MemSpec bdInsertAppend m fun k m' ↦
      RowListBuild74 m' bC kC (rowsC ++ [row]) ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 140) ∨ (bC + rowsC.length + 1 ≤ i ∧
        i < bC + kC + 1 + 3 * (runsBefore rowsC rowsC.length + row.length))) m m' ∧
      k ≤ 50 * row.length + 91 := by
  have fitL := listC.2.1
  unfold bdInsertAppend
  refine MemSpec.bind (bdInsertAppendSetup_spec big c134 c168 c169 c170 c172) ?_
  rintro k₁ m₁ ⟨h132, h133, h134, h135, h136, f₁, rfl⟩
  refine MemSpec.mono (rowListAppend_spec_below (C := 128) (by omega) below room fit
    (listC.of_same (f₁.same fun i l u ↦ by omega))
    (runPairWords_of_same src (f₁.same fun i l u ↦ by omega) (by omega))
    h132 h133 h134 h135 h136) ?_
  rintro c m' ⟨list', -, -, -, -, -, -, keep, same, cost⟩
  have f₂ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 140) ∨ (bC + rowsC.length + 1 ≤ i ∧
      i < bC + kC + 1 + 3 * (runsBefore rowsC rowsC.length + row.length))) m₁ m' := by
    intro i fi hi
    by_cases lo : i < 128
    · exact same.read fi (by omega) lo
    · exact keep.read fi (by omega) (by omega)
  exact ⟨list', (f₁.mono fun i hi ↦ Or.inl (by omega)).trans f₂, by omega⟩

@[expose] public def boundary74Insert : Stmt :=
  .seq bdInsertLayer (.seq bdInsertSort (.seq bdInsertRead (.seq bdInsertUnion bdInsertAppend)))

public theorem bdInsert_radius {n : ℕ} (ctx : Section74Context n) (j : ℕ) :
    ((ctx.E - 4 * ctx.Δ + j + 1 : ℕ) : ℤ) = ctx.radius j := by
  unfold Section74Context.radius Section74Context.r0
  omega

public theorem boundary74Insert_spec {w n j memBase rankBase W bS kS iS bC kC : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem w} (h : Static74 m ctx L)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {s : Fin n} (hs : s ∈ L.bd)
    {rowsS rowsC : List (List (ℕ × ℕ))} (hiS : iS < rowsS.length)
    (posA : ∀ x ∈ rowsS[iS]'hiS, x.1 < x.2)
    (sortA : (rowsS[iS]'hiS).Pairwise (fun a b ↦ a.1 ≤ b.1))
    (fits : regionBase n .bfsWork ≤ 2 ^ w) (digits : 2 * Nat.clog 2 (n + 2) ≤ w)
    (rFits : ctx.E - 4 * ctx.Δ + j + 1 < 2 ^ w)
    (memLo : regionBase n .bfsWork ≤ memBase) (memHi : memBase + n ≤ W)
    (rankLo : regionBase n .bfsWork ≤ rankBase) (rankHi : rankBase + n ≤ W)
    (srcLo : 176 ≤ bS)
    (srcSep : bS + kS + 1 + 3 * runsBefore rowsS rowsS.length ≤ W ∨
      W + 12 * n + 6 + 6 * (rowsS[iS]'hiS).length ≤ bS)
    (srcCum : bS + kS + 1 + 3 * runsBefore rowsS rowsS.length ≤ bC)
    (scratchCum : W + 12 * n + 6 + 6 * (rowsS[iS]'hiS).length ≤ bC)
    (room : rowsC.length < kC)
    (cumFit : bC + kC + 1 +
      3 * (runsBefore rowsC rowsC.length + (rowsS[iS]'hiS).length + n) < 2 ^ w)
    (listS : RowListBuild74 m bS kS rowsS) (listC : RowListBuild74 m bC kC rowsC)
    (c160 : Holds m 160 s) (c161 : Holds m 161 j) (c162 : Holds m 162 memBase)
    (c163 : Holds m 163 rankBase) (c164 : Holds m 164 W) (c165 : Holds m 165 bS)
    (c166 : Holds m 166 kS) (c167 : Holds m 167 iS) (c168 : Holds m 168 bC)
    (c169 : Holds m 169 kC) (c170 : Holds m 170 rowsC.length)
    (memWords : ∀ x : Fin n, Holds m (memBase + x) (if x ∈ ground then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (rankBase + x) (localRank order ground x)) :
    MemSpec boundary74Insert m fun k m' ↦
      RowListBuild74 m' bC kC
        (rowsC ++ [bdInsertRow (rowsS[iS]'hiS) ctx.graph (ctx.radius j) s order ground]) ∧
      RowListBuild74 m' bS kS rowsS ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ (128 ≤ i ∧ i < 150) ∨ i = 171 ∨ i = 172 ∨
        (W ≤ i ∧ i < W + 12 * n + 6 + 6 * (rowsS[iS]'hiS).length) ∨
        (bC + rowsC.length + 1 ≤ i ∧
          i < bC + kC + 1 + 3 * (runsBefore rowsC rowsC.length + (rowsS[iS]'hiS).length + n))) m m' ∧
      Same 0 128 m m' ∧ Same 176 256 m m' ∧
      k ≤ 76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
        220 * (rowsS[iS]'hiS).length +
        570 * ((boundaryInsertions ctx.graph (ctx.radius j) s ground).card *
          (Nat.clog 2 (n + 2) + 1)) + 510 := by
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have big : 256 ≤ 2 ^ w := by omega
  have wLo : 256 ≤ W := by omega
  have hrad := bdInsert_radius ctx j
  have conn : ctx.graph.Connected := h.valid.connected
  set r := ctx.E - 4 * ctx.Δ + j + 1 with hr
  obtain ⟨as, has⟩ : ∃ as, rowsS[iS]'hiS = as := ⟨_, rfl⟩
  have has' : rowsS[iS]? = some as := by rw [List.getElem?_eq_getElem hiS, has]
  rw [has] at posA sortA srcSep scratchCum cumFit ⊢
  obtain ⟨nd, tf, lenEq, lt⟩ := layerRankList_spec conn s r order ground
  set xs := layerRankList ctx.graph s r order ground with hxs
  set K := (boundaryInsertions ctx.graph (ctx.radius j) s ground).card with hK
  have hKx : xs.length = K := by rw [lenEq, hrad]
  have cardN : ground.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have Kn : K ≤ n := by
    rw [hK]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have vals : ∀ x ∈ xs, x < n := fun x hx ↦ (lt x hx).trans_le cardN
  have nCell : Holds m 193 n := h.dirs.dir.1
  have cCell : Holds m 194 (Nat.clog 2 (n + 2)) := h.dirs.dir.2.1
  have c202 : Holds m 202 (ctx.E - 4 * ctx.Δ) := h.dirs.r0

  obtain ⟨posB, sortB, coverB, lenB⟩ := bdInsert_unitRuns xs.toFinset
  have lenBs : (unitRuns xs.toFinset.sort).length = xs.length := by
    rw [lenB, List.toFinset_card_of_nodup nd]
  have hrow : unionRuns as (unitRuns xs.toFinset.sort) =
      bdInsertRow as ctx.graph (ctx.radius j) s order ground := by
    unfold bdInsertRow
    rw [tf, hrad]
  have outLen : (unionRuns as (unitRuns xs.toFinset.sort)).length ≤ as.length + K := by
    have := (unionRuns_correct posA posB sortA sortB).2.2.2
    omega

  set T4 : ℕ → Prop := fun i ↦ (128 ≤ i ∧ i < 150) ∨ i = 171 ∨ i = 172 ∨
    (W ≤ i ∧ i < W + 12 * n + 6 + 6 * as.length) with hT4
  have hold : ∀ {m' : Mem w}, FrameOn T4 m m' → ∀ a v, 160 ≤ a → a < 171 ∨ (192 ≤ a ∧ a < 256) →
      Holds m a v → Holds m' a v := fun f a v l u hv ↦ (f.read (by omega) (by omega)).trans hv
  unfold boundary74Insert

  refine MemSpec.bind (bdInsertLayer_spec h order ground hs hr.symm fits memLo memHi rankLo rankHi
    (by omega) rFits c160 c161 c202 c162 c163 c164 memWords rankWords) ?_
  rintro k₁ m₁ ⟨pw, h171, st₁, f₁, cost₁⟩
  have F₁ : FrameOn T4 m m₁ := f₁.mono fun i hi ↦ by omega

  refine MemSpec.bind (bdInsertSort_spec big wLo (by omega) digits nd (by omega) vals
    (hold F₁ _ _ (by omega) (by omega) nCell) (hold F₁ _ _ (by omega) (by omega) cCell)
    (hold F₁ _ _ (by omega) (by omega) c164) h171 pw) ?_
  rintro k₂ m₂ ⟨wb, f₂, cost₂⟩
  have F₂ : FrameOn T4 m m₂ := F₁.trans (f₂.mono fun i hi ↦ by omega)

  have srcSame : ∀ {m' : Mem w}, FrameOn T4 m m' → RowListBuild74 m' bS kS rowsS := by
    intro m' f
    refine listS.of_same (f.same fun i l u hi ↦ ?_)
    rcases srcSep with e | e <;> omega
  refine MemSpec.bind (bdInsertRead_spec big wLo (srcSame F₂) hiS has' (by omega)
    (by rcases srcSep with e | e; exact Or.inl e; exact Or.inr (by omega)) (by omega)
    (hold F₂ _ _ (by omega) (by omega) nCell) (hold F₂ _ _ (by omega) (by omega) c164)
    (hold F₂ _ _ (by omega) (by omega) c165) (hold F₂ _ _ (by omega) (by omega) c166)
    (hold F₂ _ _ (by omega) (by omega) c167)) ?_
  rintro k₃ m₃ ⟨wa, h135, h136, f₃, cost₃⟩
  have F₃ : FrameOn T4 m m₃ := F₂.trans (f₃.mono fun i hi ↦ by omega)

  have h171' : Holds m₃ 171 (unitRuns xs.toFinset.sort).length := by
    rw [lenBs]
    exact (f₃.read (by omega) (by omega)).trans ((f₂.read (by omega) (by omega)).trans h171)
  have wb₃ : RunPairWords m₃ (W + 6 * n + 6) (unitRuns xs.toFinset.sort) :=
    runPairWords_of_same wb (f₃.same fun i l u ↦ by omega) (by omega)
  refine MemSpec.bind (bdInsertUnion_spec big wLo (by omega) (by omega)
    (hold F₃ _ _ (by omega) (by omega) nCell) (hold F₃ _ _ (by omega) (by omega) c164)
    h135 h136 h171' wa wb₃) ?_
  rintro k₄ m₄ ⟨wo, h134, h172, f₄, cost₄⟩
  have F₄ : FrameOn T4 m m₄ := F₃.trans (f₄.mono fun i hi ↦ by omega)

  refine MemSpec.mono (bdInsertAppend_spec big (by omega) (by omega) room (by omega)
    (listC.of_same (F₄.same fun i l u ↦ by omega)) wo h134
    (hold F₄ _ _ (by omega) (by omega) c168) (hold F₄ _ _ (by omega) (by omega) c169)
    (hold F₄ _ _ (by omega) (by omega) c170) h172) ?_
  rintro k₅ m₅ ⟨listC', f₅, cost₅⟩
  have F₅ : FrameOn (fun i ↦ (128 ≤ i ∧ i < 150) ∨ i = 171 ∨ i = 172 ∨
      (W ≤ i ∧ i < W + 12 * n + 6 + 6 * as.length) ∨
      (bC + rowsC.length + 1 ≤ i ∧
        i < bC + kC + 1 + 3 * (runsBefore rowsC rowsC.length + as.length + n))) m m₅ :=
    (F₄.mono fun i hi ↦ by omega).trans (f₅.mono fun i hi ↦ by omega)
  have srcFinal : RowListBuild74 m₅ bS kS rowsS := by
    refine listS.of_same (F₅.same fun i l u hi ↦ ?_)
    rcases srcSep with e | e <;> omega
  refine ⟨hrow ▸ listC', srcFinal, bdInsert_static h fits F₅ fun i hi ↦ by omega,
    F₅, F₅.same fun i l u ↦ by omega, F₅.same fun i l u ↦ by omega, ?_⟩
  rw [← hrad]
  have e : K * (Nat.clog 2 (n + 2) + 1) = K * Nat.clog 2 (n + 2) + K := by ring
  rw [hKx] at cost₂
  omega

public theorem bdInsertRow_pieceRows {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) (init : Fin n → Set (Fin n)) (j : ℕ) {s : Fin n} (hs : s ∈ L.bd)
    (order : Fin n ≃ Fin n) {as : List (ℕ × ℕ)}
    (posA : ∀ x ∈ as, x.1 < x.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (old : LocalRuns order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
      (pieceRows ctx.graph ctx.kind ctx.σ
        (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
        ctx.r0 init j s) as) :
    LocalRuns order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)
        (pieceRows ctx.graph ctx.kind ctx.σ
          (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
          ctx.r0 init (j + 1) s)
        (bdInsertRow as ctx.graph (ctx.radius j) s order
          (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)) ∧
      CanonicalRuns (bdInsertRow as ctx.graph (ctx.radius j) s order
          (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)) ∧
      (bdInsertRow as ctx.graph (ctx.radius j) s order
          (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)).length ≤
        as.length + (boundaryInsertions ctx.graph (ctx.radius j) s
          (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ)).card := by
  obtain ⟨posB, sortB, cover, len⟩ := bdInsert_unitRuns (layerPositions ctx.graph (ctx.radius j)
    s order (relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ))
  obtain ⟨rep, can, hl⟩ := pieceRows_boundary_localRuns ctx L p init j hs order posA sortA posB
    sortB old cover
  refine ⟨rep, can, hl.trans ?_⟩
  rw [len, layerPositions_card]

public theorem bdInsert_width (n : ℕ) :
    regionBase n .bfsWork ≤ 2 ^ wordWidth 96 n ∧ 2 * Nat.clog 2 (n + 2) ≤ wordWidth 96 n := by
  refine ⟨le_trans (Nat.le_add_right _ _) (static74_fits n), ?_⟩
  unfold wordWidth
  omega

#print axioms bdInsert_width
#print axioms bdInsert_sorted
#print axioms bdInsert_unitRuns
#print axioms bdInsertRow_spec
#print axioms bdInsert_static
#print axioms bdInsertLayerSetup_spec
#print axioms bdInsertLayer_spec
#print axioms bdInsertSortSetup_spec
#print axioms bdInsertUnitSetup_spec
#print axioms bdInsertUnitLoop_spec
#print axioms bdInsertSortRun_spec
#print axioms bdInsertSort_spec
#print axioms bdInsertReadSetup_spec
#print axioms bdInsertRead_spec
#print axioms bdInsertUnionSetup_spec
#print axioms bdInsertUnion_spec
#print axioms bdInsertAppendSetup_spec
#print axioms bdInsertAppend_spec
#print axioms bdInsert_radius
#print axioms boundary74Insert_spec
#print axioms bdInsertRow_pieceRows

end BaselineAudit
