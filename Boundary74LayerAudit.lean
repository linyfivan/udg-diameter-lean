module

public import Boundary74LogicAudit
public import Piece74GroundAudit

namespace BaselineAudit
open UDG.Ram

macro "bl_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "bl_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

section stable
variable {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}

@[expose] public def bdLayerCount (key : ℕ → ℕ) (k r : ℕ) : ℕ :=
  ((Finset.range k).filter (fun t ↦ key t < r)).card

public theorem bdLayer_stable_lt (h : IsStableOrder key k ord) {x : ℕ} (hx : x ∈ ord) : x < k :=
  List.mem_range.mp (h.1.subset hx)

public theorem bdLayer_stable_nodup (h : IsStableOrder key k ord) : ord.Nodup :=
  h.1.nodup_iff.mpr List.nodup_range

public theorem bdLayer_stable_mono (h : IsStableOrder key k ord) {a b : ℕ} (hab : a ≤ b)
    (hb : b < ord.length) : key (ord[a]'(Nat.lt_of_le_of_lt hab hb)) ≤ key ord[b] := by
  rcases Nat.lt_or_eq_of_le hab with lt | rfl
  · rcases List.pairwise_iff_getElem.mp h.2 a b (by omega) hb lt with c | ⟨c, _⟩
    · exact c.le
    · exact c.le
  · exact le_rfl

public theorem bdLayer_pos_card (h : IsStableOrder key k ord) (r : ℕ) :
    ((Finset.range k).filter (fun q ↦ key (ord.getD q 0) < r)).card = bdLayerCount key k r := by
  have len := h.length
  have g : ∀ a (ha : a < ord.length), ord.getD a 0 = ord[a] := fun a ha ↦ by
    simp [List.getD_eq_getElem?_getD, ha]
  refine Finset.card_bij (fun q _ ↦ ord.getD q 0) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    rw [g q (by omega)] at hq ⊢
    exact ⟨bdLayer_stable_lt h (List.getElem_mem _), hq.2⟩
  · intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    rw [g a (by omega), g b (by omega)] at e
    exact (List.Nodup.getElem_inj_iff (bdLayer_stable_nodup h)).mp e
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp (h.1.mem_iff.mpr (List.mem_range.mpr ht.1))
    refine ⟨q, ?_, g q hq⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [g q hq]
    exact ⟨by omega, ht.2⟩

public theorem bdLayer_stable_lt_iff (h : IsStableOrder key k ord) {q : ℕ} (hq : q < ord.length)
    (r : ℕ) : key ord[q] < r ↔ q < bdLayerCount key k r := by
  have len := h.length
  have g : ∀ a (ha : a < ord.length), ord.getD a 0 = ord[a] := fun a ha ↦ by
    simp [List.getD_eq_getElem?_getD, ha]
  rw [← bdLayer_pos_card h r]
  constructor
  · intro lt
    have sub : Finset.range (q + 1) ⊆
        (Finset.range k).filter (fun a ↦ key (ord.getD a 0) < r) := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [Finset.mem_filter, Finset.mem_range, g a (by omega)]
      exact ⟨by omega, lt_of_le_of_lt (bdLayer_stable_mono h (by omega) hq) lt⟩
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    omega
  · intro lt
    by_contra ge
    have sub : (Finset.range k).filter (fun a ↦ key (ord.getD a 0) < r) ⊆ Finset.range q := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      by_contra qa
      rw [g a (by omega)] at ha
      have := bdLayer_stable_mono h (a := q) (b := a) (by omega) (by omega)
      omega
    have := Finset.card_le_card sub
    rw [Finset.card_range] at this
    omega

public theorem bdLayerCount_succ (key : ℕ → ℕ) (k r : ℕ) :
    bdLayerCount key k (r + 1) =
      bdLayerCount key k r + ((Finset.range k).filter (fun t ↦ key t = r)).card := by
  unfold bdLayerCount
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ a b ↦ by omega)]
  congr 1
  ext t
  by_cases hm : t ∈ Finset.range k <;> simp only [Finset.mem_filter, Finset.mem_union, hm,
    true_and, false_and, or_false]
  omega

public theorem bdLayerCount_le (key : ℕ → ℕ) (k r : ℕ) : bdLayerCount key k r ≤ k := by
  unfold bdLayerCount
  exact (Finset.card_filter_le _ _).trans (by simp)

public theorem bdLayer_stable_segment (h : IsStableOrder key k ord) (r : ℕ) :
    (ord.drop (bdLayerCount key k r)).take (bdLayerCount key k (r + 1) - bdLayerCount key k r) =
      (List.range k).filter (fun t ↦ key t = r) := by
  have len := h.length
  have succ := bdLayerCount_succ key k r
  have hik := bdLayerCount_le key k (r + 1)
  have keyAt : ∀ j (hj : bdLayerCount key k r + j < bdLayerCount key k (r + 1)),
      key (ord[bdLayerCount key k r + j]'(by omega)) = r := by
    intro j hj
    have a := bdLayer_stable_lt_iff h (q := bdLayerCount key k r + j) (by omega) r
    have b := bdLayer_stable_lt_iff h (q := bdLayerCount key k r + j) (by omega) (r + 1)
    omega
  have sl : List.Sublist ((ord.drop (bdLayerCount key k r)).take
      (bdLayerCount key k (r + 1) - bdLayerCount key k r)) ord :=
    (List.take_sublist _ _).trans (List.drop_sublist _ _)
  have sub : (ord.drop (bdLayerCount key k r)).take
      (bdLayerCount key k (r + 1) - bdLayerCount key k r) ⊆
        (List.range k).filter (fun t ↦ key t = r) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_drop] at hj
    simp only [List.getElem_take, List.getElem_drop, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    exact ⟨bdLayer_stable_lt h (List.getElem_mem _), keyAt j (by omega)⟩
  have ndS := (bdLayer_stable_nodup h).sublist sl
  have ndF : ((List.range k).filter (fun t ↦ key t = r)).Nodup := List.nodup_range.filter _
  have lenF : ((List.range k).filter (fun t ↦ key t = r)).length =
      bdLayerCount key k (r + 1) - bdLayerCount key k r := by
    rw [← List.toFinset_card_of_nodup ndF]
    have : ((List.range k).filter (fun t ↦ key t = r)).toFinset =
        (Finset.range k).filter (fun t ↦ key t = r) := by
      ext t
      simp
    rw [this]
    omega
  have pairS : ((ord.drop (bdLayerCount key k r)).take
      (bdLayerCount key k (r + 1) - bdLayerCount key k r)).Pairwise (· < ·) :=
    (h.2.sublist sl).imp_of_mem fun {a b} ha hb ab ↦ by
      have ka := sub ha
      have kb := sub hb
      simp only [List.mem_filter, decide_eq_true_eq] at ka kb
      rcases ab with c | ⟨_, c⟩
      · omega
      · exact c
  have pairF : ((List.range k).filter (fun t ↦ key t = r)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have perm := (List.subperm_of_subset ndS sub).perm_of_length_le (by simp; omega)
  exact perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega) pairS pairF

end stable

section layer
variable {n : ℕ}

@[expose] public noncomputable def bdLayerKey (G : SimpleGraph (Fin n)) (s : Fin n) (t : ℕ) : ℕ :=
  if h : t < n then G.dist s ⟨t, h⟩ else 0

@[expose] public def bdLayerBit (ground : Finset (Fin n)) (t : ℕ) : ℕ :=
  if h : t < n then (if (⟨t, h⟩ : Fin n) ∈ ground then 1 else 0) else 0

@[expose] public def bdLayerRank (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (t : ℕ) : ℕ :=
  if h : t < n then localRank order ground ⟨t, h⟩ else 0

@[expose] public noncomputable def layerRankList (G : SimpleGraph (Fin n)) (s : Fin n) (r : ℕ)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) : List ℕ :=
  ((List.finRange n).filter (fun t ↦ decide (G.dist s t = r ∧ t ∈ ground))).map
    (localRank order ground)

public theorem bdLayer_fin_card (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun t : Fin n ↦ P t.val).card = ((Finset.range n).filter P).card := by
  refine Finset.card_bij (fun t _ ↦ t.val) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp [ht, t.isLt]
  · intro a _ b _ e
    exact Fin.ext e
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨⟨t, ht.1⟩, by simpa using ht.2, rfl⟩

public theorem bdLayer_O_eq (G : SimpleGraph (Fin n)) (s : Fin n) (r : ℕ) :
    (Finset.univ.filter fun t ↦ G.dist s t < r).card = bdLayerCount (bdLayerKey G s) n r := by
  unfold bdLayerCount
  rw [← bdLayer_fin_card]
  congr 1
  ext t
  simp [bdLayerKey]

public theorem bdLayer_mem_signedDistanceLayer {G : SimpleGraph (Fin n)} (conn : G.Connected)
    (s t : Fin n) (r : ℕ) : t ∈ signedDistanceLayer G (r : ℤ) s ↔ G.dist s t = r := by
  change 0 ≤ (r : ℤ) ∧ G.edist s t = ((r : ℤ).toNat : ℕ∞) ↔ _
  rw [Int.toNat_natCast, ← (conn.preconnected s t).coe_dist_eq_edist, Nat.cast_inj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

public theorem bdLayer_univ_card {G : SimpleGraph (Fin n)} (conn : G.Connected) (s : Fin n)
    (r : ℕ) : (boundaryInsertions G (r : ℤ) s Finset.univ).card =
      ((Finset.range n).filter (fun t ↦ bdLayerKey G s t = r)).card := by
  rw [← bdLayer_fin_card (fun t ↦ bdLayerKey G s t = r)]
  congr 1
  ext t
  simp [mem_boundaryInsertions, bdLayer_mem_signedDistanceLayer conn, bdLayerKey]

public theorem layerRankList_spec {G : SimpleGraph (Fin n)} (conn : G.Connected) (s : Fin n)
    (r : ℕ) (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    (layerRankList G s r order ground).Nodup ∧
      (layerRankList G s r order ground).toFinset = layerPositions G (r : ℤ) s order ground ∧
      (layerRankList G s r order ground).length =
        (boundaryInsertions G (r : ℤ) s ground).card ∧
      ∀ q ∈ layerRankList G s r order ground, q < ground.card := by
  have memL : ∀ q, q ∈ layerRankList G s r order ground ↔
      q ∈ layerPositions G (r : ℤ) s order ground := by
    intro q
    simp only [layerRankList, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, layerPositions, Finset.mem_image, mem_boundaryInsertions,
      bdLayer_mem_signedDistanceLayer conn]
    constructor <;> rintro ⟨t, ⟨a, b⟩, e⟩ <;> exact ⟨t, ⟨b, a⟩, e⟩
  have nd : (layerRankList G s r order ground).Nodup := by
    refine List.Nodup.map_on ?_ ((List.nodup_finRange n).filter _)
    intro x hx y hy e
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
    exact localRank_injOn order ground (Finset.mem_coe.mpr hx.2) (Finset.mem_coe.mpr hy.2) e
  have tf : (layerRankList G s r order ground).toFinset =
      layerPositions G (r : ℤ) s order ground := by
    ext q
    rw [List.mem_toFinset, memL]
  refine ⟨nd, tf, ?_, fun q hq ↦ layerPositions_lt G (r : ℤ) s order ground ((memL q).mp hq)⟩
  rw [← List.toFinset_card_of_nodup nd, tf, layerPositions_card]

public theorem bdLayer_map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp

public theorem bdLayer_list_eq (G : SimpleGraph (Fin n)) (s : Fin n) (r : ℕ)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    (((List.range n).filter (fun t ↦ bdLayerKey G s t = r)).filter
      (fun t ↦ bdLayerBit ground t = 1)).map (bdLayerRank order ground) =
      layerRankList G s r order ground := by
  rw [← bdLayer_map_val_finRange, List.filter_map, List.filter_map, List.map_map,
    List.filter_filter]
  unfold layerRankList
  congr 1
  · funext t
    simp [bdLayerRank, t.isLt]
  · apply List.filter_congr
    intro t _
    by_cases hg : t ∈ ground <;> simp [bdLayerKey, bdLayerBit, t.isLt, hg]

public theorem layerRankList_eq_nil {G : SimpleGraph (Fin n)} (conn : G.Connected) (s : Fin n)
    {r : ℕ} (hr : n ≤ r) (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) :
    layerRankList G s r order ground = [] := by
  unfold layerRankList
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro t _
  have := piece74_dist_lt conn s t
  simp only [decide_eq_true_eq, not_and]
  intro e
  omega

end layer

@[expose] public def boundary74LayerBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 12) 0 (C + 19))
  (.seq (bumpCell (C + 20) (C + 2) (C + 19) 1)
  (.seq (derefWordCell (C + 20) 0 (C + 20))
  (.seq (bumpCell (C + 21) (C + 3) (C + 19) 1)
  (.seq (derefWordCell (C + 21) 0 (C + 21))
  (.seq (storeWordDeref (C + 21) (C + 17) 0)
  (.seq (bumpCell (C + 17) (C + 17) (C + 20) 1)
  (.seq (bumpCell (C + 18) (C + 18) (C + 20) 1)
  (.seq (addConstCell (C + 12) (C + 12) 1) (subConstCell (C + 16) (C + 16) 1)))))))))

@[expose] public def boundary74LayerLoop (C : ℕ) : Stmt :=
  whileCell (C + 16) (boundary74LayerBody C)

@[expose] public def boundary74LayerRows (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 7) (dir74Base .staticData) 16)
  (.seq (addConstCell (C + 8) (C + 5) 1)
  (.seq (bumpCell (C + 9) (C + 7) (C + 8) 2)
  (.seq (order74OpCells .add (C + 9) (C + 9) C)
  (.seq (derefWordCell (C + 9) 0 (C + 10))
  (.seq (subConstCell (C + 10) (C + 10) 1)
  (.seq (bumpCell (C + 9) (C + 7) (C + 8) 44)
  (.seq (order74OpCells .mul (C + 11) (C + 5) (C + 5))
  (.seq (bumpCell (C + 12) (C + 9) (C + 11) 1)
  (.seq (bumpCell (C + 13) (C + 12) (C + 11) 1)
  (.seq (order74OpCells .mul (C + 14) (C + 10) (C + 8))
  (.seq (order74OpCells .add (C + 13) (C + 13) (C + 14))
  (order74OpCells .add (C + 13) (C + 13) (C + 1)))))))))))))

@[expose] public def boundary74LayerBounds (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 13) 0 (C + 14))
  (.seq (derefWordCell (C + 13) 1 (C + 15))
  (.seq (order74OpCells .mul (C + 11) (C + 10) (C + 5))
  (.seq (order74OpCells .add (C + 12) (C + 12) (C + 11))
  (.seq (order74OpCells .add (C + 12) (C + 12) (C + 14))
  (.seq (subCells (C + 16) (C + 15) (C + 14))
  (.seq (copyWordCell (C + 4) (C + 17)) (subCells (C + 18) (C + 5) (C + 5))))))))

@[expose] public def boundary74LayerMain (C : ℕ) : Stmt :=
  .seq (boundary74LayerRows C) (.seq (boundary74LayerBounds C) (boundary74LayerLoop C))

@[expose] public def boundary74Layer (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 5))
  (.seq (order74OpCells .le (C + 6) (C + 5) (C + 1))
  (iteCell (C + 6) (boundary74LayerMain C) (subCells (C + 18) (C + 5) (C + 5))))

public theorem boundary74LayerLoop_spec {w C len rowp memBase rankBase outBase : ℕ}
    {sl : List ℕ} {bit rank : ℕ → ℕ} {m : Mem w}
    (hlen : sl.length = len) (rowAbove : C + 22 ≤ rowp) (rowBelow : rowp + len ≤ outBase)
    (memAbove : C + 22 ≤ memBase) (rankAbove : C + 22 ≤ rankBase)
    (memBelow : ∀ t ∈ sl, memBase + t < outBase) (rankBelow : ∀ t ∈ sl, rankBase + t < outBase)
    (fits : outBase + len < 2 ^ w) (bitLe : ∀ t ∈ sl, bit t ≤ 1)
    (memCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w memBase)))
    (rankCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w rankBase)))
    (rowCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w rowp)))
    (lenCell : m (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w len)))
    (outCell : m (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w outBase)))
    (zeroCell : m (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w 0)))
    (rowWords : ∀ q (hq : q < sl.length),
      m (BitVec.ofNat w (rowp + q)) = some (.word (BitVec.ofNat w sl[q])))
    (bitWords : ∀ t ∈ sl,
      m (BitVec.ofNat w (memBase + t)) = some (.word (BitVec.ofNat w (bit t))))
    (rankWords : ∀ t ∈ sl,
      m (BitVec.ofNat w (rankBase + t)) = some (.word (BitVec.ofNat w (rank t)))) :
    MemSpec (boundary74LayerLoop C) m fun k m' ↦
      PositionWords outBase ((sl.filter (fun t ↦ bit t = 1)).map rank) m' ∧
      m' (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w
        ((sl.filter (fun t ↦ bit t = 1)).map rank).length)) ∧
      Keeps (C + 22) outBase (outBase + len) m m' ∧ Same 0 (C + 12) m m' ∧
      k ≤ 76 * len + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 72)
    (fun j m' ↦ j ≤ len ∧ m' (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w (rowp + (len - j)))) ∧
      m' (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w (outBase +
        (((sl.take (len - j)).filter (fun t ↦ bit t = 1)).map rank).length))) ∧
      m' (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w
        (((sl.take (len - j)).filter (fun t ↦ bit t = 1)).map rank).length)) ∧
      PositionWords outBase (((sl.take (len - j)).filter (fun t ↦ bit t = 1)).map rank) m' ∧
      (((sl.take (len - j)).filter (fun t ↦ bit t = 1)).map rank).length ≤ len - j ∧
      Keeps (C + 22) outBase (outBase + len) m m' ∧ Same 0 (C + 12) m m')
    (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hrow, hout, hcnt, pw, olen, f, same⟩
    have hp : len - (j + 1) < sl.length := by omega
    have hpj : len - j = len - (j + 1) + 1 := by omega
    generalize hpdef : len - (j + 1) = p at hrow hout hcnt pw olen hp hpj
    obtain ⟨o, ho⟩ : ∃ o, o = ((sl.take p).filter (fun t ↦ bit t = 1)).map rank := ⟨_, rfl⟩
    rw [← ho] at hout hcnt pw olen
    obtain ⟨t, ht⟩ : ∃ t, t = sl[p] := ⟨_, rfl⟩
    have tmem : t ∈ sl := ht ▸ List.getElem_mem hp
    have next : ((sl.take (p + 1)).filter (fun t ↦ bit t = 1)).map rank =
        o ++ (if bit t = 1 then [rank t] else []) := by
      rw [ho, ht, List.take_add_one, List.getElem?_eq_getElem hp, List.filter_append,
        List.map_append]
      by_cases hb : bit sl[p] = 1 <;> simp [hb]
    have bt := bitLe t tmem
    have nlen : (o ++ (if bit t = 1 then [rank t] else [])).length = o.length + bit t := by
      rcases (by omega : bit t = 0 ∨ bit t = 1) with hb | hb <;> simp [hb]
    have mb := memBelow t tmem
    have rb := rankBelow t tmem
    have rowRead : m₁ (BitVec.ofNat w (rowp + p + 0)) = some (.word (BitVec.ofNat w t)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega)), ht]
      exact rowWords p hp
    have bitRead : m₁ (BitVec.ofNat w (memBase + t)) = some (.word (BitVec.ofNat w (bit t))) := by
      rw [f.read (by omega) (by omega) (Or.inl mb)]
      exact bitWords t tmem
    have rankRead : m₁ (BitVec.ofNat w (rankBase + t)) =
        some (.word (BitVec.ofNat w (rank t))) := by
      rw [f.read (by omega) (by omega) (Or.inl rb)]
      exact rankWords t tmem
    have m2 := memCell
    have r2 : m₁ (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w memBase)) :=
      (same.read (by omega) (by omega) (by omega)).trans memCell
    have r3 : m₁ (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w rankBase)) :=
      (same.read (by omega) (by omega) (by omega)).trans rankCell
    unfold boundary74LayerBody
    mstep derefWordCell_spec hrow rowRead
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [hpj, ← Nat.add_assoc]
      cell_read
    · rw [hpj, next, nlen, ← Nat.add_assoc]
      cell_read
    · rw [hpj, next, nlen]
      cell_read
    · rw [hpj, next]
      intro idx hidx
      by_cases hi : idx < o.length
      · rw [List.getElem_append_left hi]
        have := pw idx hi
        cell_read
      · have hb : bit t = 1 := by
          by_contra hb
          simp only [hb, ite_false, List.append_nil] at hidx
          omega
        have hidx' : idx = o.length := by
          simp only [hb, ite_true, List.length_append, List.length_singleton] at hidx
          omega
        subst hidx'
        have e : (o ++ (if bit t = 1 then [rank t] else []))[o.length]'hidx = rank t := by
          simp [hb]
        rw [e]
        cell_read
    · rw [hpj, next, nlen]
      omega
    · bl_keeps
    · bl_same
  · simp only [Nat.sub_self, List.take_zero, List.filter_nil, List.map_nil, List.length_nil,
      Nat.add_zero]
    exact ⟨le_rfl, lenCell, rowCell, outCell, zeroCell, fun j hj ↦ by simp at hj, le_rfl,
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, cnt, pw, -, f, same⟩, hk⟩
    simp only [Nat.sub_zero, List.take_of_length_le (le_of_eq hlen)] at cnt pw
    exact ⟨pw, cnt, f, same, by omega⟩

public theorem bdLayer_keeps_widen {w c c' lo hi : ℕ} {m m' : Mem w} (h : Keeps c 0 0 m m')
    (hc : c ≤ c') : Keeps c' lo hi m m' :=
  fun a fa ca _ ↦ h a fa (by omega) (Or.inr (Nat.zero_le _))

public theorem boundary74LayerRows_spec {w C n S s i r : ℕ} {m : Mem w}
    (ctrl : C + 22 ≤ 192) (wide : 256 ≤ 2 ^ w) (hS : 256 ≤ S)
    (idxFits : S + 16 + 2 * (n + 1) + s < 2 ^ w)
    (sCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w s)))
    (rCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w r)))
    (nCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w n)))
    (SCell : m (BitVec.ofNat w (dir74Base .staticData)) = some (.word (BitVec.ofNat w S)))
    (idxCell : m (BitVec.ofNat w (S + 16 + 2 * (n + 1) + s)) =
      some (.word (BitVec.ofNat w (i + 1)))) :
    MemSpec (boundary74LayerRows C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 12)) =
        some (.word (BitVec.ofNat w (S + 16 + 44 * (n + 1) + n * n))) ∧
      m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w
        (S + 16 + 44 * (n + 1) + n * n + n * n + i * (n + 1) + r))) ∧
      Same 0 (C + 7) m m' ∧ Keeps (C + 15) 0 0 m m' ∧ k = 136 := by
  have SCell' : m (BitVec.ofNat w 227) = some (.word (BitVec.ofNat w S)) := SCell
  unfold boundary74LayerRows
  rw [show dir74Base .staticData = 227 from rfl]
  mstep addConstCell_spec (k := 16) SCell'
  mstep addConstCell_spec (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 2) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := S + 16 + 2 * (n + 1) + s) (by cell_read) (by cell_read)
  mstep subConstCell_spec (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 44) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (a := i) (by cell_read [Nat.add_sub_cancel]) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mlast order74AddCells_spec (by cell_read) (by cell_read)
  refine ⟨by cell_read [Nat.add_sub_cancel], by cell_read, by cell_read, ?_, ?_, rfl⟩
  · bl_same
  · bl_keeps

public theorem boundary74LayerBounds_spec {w C n i Lb Op lo hi outBase : ℕ} {m : Mem w}
    (ctrl : C + 22 ≤ 192) (wide : 256 ≤ 2 ^ w) (hl : lo ≤ hi) (hiLt : hi < 2 ^ w)
    (nLt : n < 2 ^ w) (opFar : C + 22 ≤ Op) (opFits : Op + 1 < 2 ^ w)
    (outCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w outBase)))
    (nCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w n)))
    (iCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w i)))
    (lCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w Lb)))
    (oCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w Op)))
    (loCell : m (BitVec.ofNat w Op) = some (.word (BitVec.ofNat w lo)))
    (hiCell : m (BitVec.ofNat w (Op + 1)) = some (.word (BitVec.ofNat w hi))) :
    MemSpec (boundary74LayerBounds C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w (Lb + i * n + lo))) ∧
      m' (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w (hi - lo))) ∧
      m' (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w outBase)) ∧
      m' (BitVec.ofNat w (C + 18)) = some (.word (BitVec.ofNat w 0)) ∧
      Same 0 (C + 11) m m' ∧ Keeps (C + 19) 0 0 m m' ∧ k = 53 := by
  unfold boundary74LayerBounds
  mstep derefWordCell_spec (p := Op) oCell (by cell_read)
  mstep derefWordCell_spec (p := Op) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep subCells_spec (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast subCells_spec (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read [Nat.sub_self], ?_, ?_, rfl⟩
  · bl_same
  · bl_keeps

public theorem boundary74Layer_spec {w C n r memBase rankBase outBase : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem w} (h : Static74 m ctx L)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {s : Fin n} (hs : s ∈ L.bd)
    (ctrl : C + 22 ≤ low74Dir) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (memLo : regionBase n .bfsWork ≤ memBase) (memHi : memBase + n ≤ outBase)
    (rankLo : regionBase n .bfsWork ≤ rankBase) (rankHi : rankBase + n ≤ outBase)
    (outFits : outBase + n < 2 ^ w) (rFits : r < 2 ^ w)
    (sCell : Holds m C s) (rCell : Holds m (C + 1) r) (memCell : Holds m (C + 2) memBase)
    (rankCell : Holds m (C + 3) rankBase) (outCell : Holds m (C + 4) outBase)
    (memWords : ∀ x : Fin n, Holds m (memBase + x) (if x ∈ ground then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (rankBase + x) (localRank order ground x)) :
    MemSpec (boundary74Layer C) m fun k m' ↦
      PositionWords outBase (layerRankList ctx.graph s r order ground) m' ∧
      Holds m' (C + 18) (layerRankList ctx.graph s r order ground).length ∧
      Same 0 (C + 5) m m' ∧ Keeps (C + 22) outBase (outBase + n) m m' ∧
      Static74 m' ctx L ∧
      k ≤ 76 * (boundaryInsertions ctx.graph (r : ℤ) s Finset.univ).card + 210 := by
  obtain ⟨i, rfl⟩ := (L.mem_bd).mp hs
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have ctrl' := ctrl
  unfold low74Dir at ctrl'
  obtain ⟨dN, -, -, -, dB⟩ := h.dirs.dir
  have dN' : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := dN
  have dS' : m (BitVec.ofNat w 227) =
      some (.word (BitVec.ofNat w (regionBase n .staticData))) := dB .staticData
  obtain ⟨cN, bN, -⟩ := h.sizes
  have iB : (i : ℕ) < L.B := i.isLt
  have iN : (i : ℕ) < n := by omega
  have sN : (L.bdAt i : ℕ) < n := (L.bdAt i).isLt
  have conn : ctx.graph.Connected := h.valid.connected
  have cap := static74Cells_le_seg n
  unfold static74Cells stO stL stD at cap
  have h1 : ((i : ℕ) + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((i : ℕ) + 1) * n = i * n + n := by ring
  have h3 : ((i : ℕ) + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have h4 : ((i : ℕ) + 1) * (n + 1) = i * (n + 1) + (n + 1) := by ring
  have h5 : n * (n + 1) = n * n + n := by ring

  have rIdx : m (BitVec.ofNat w (regionBase n .staticData + 16 + 2 * (n + 1) + (L.bdAt i : ℕ))) =
      some (.word (BitVec.ofNat w ((i : ℕ) + 1))) := by
    have := h.bdIdx (L.bdAt i)
    rw [L.bdIndexSucc_bdAt h.valid.bd_inj i] at this
    unfold stVec at this
    rw [show regionBase n .staticData + 16 + 2 * (n + 1) + (L.bdAt i : ℕ) =
      regionBase n .staticData + (16 + 2 * (n + 1)) + (L.bdAt i : ℕ) by omega]
    exact this
  have rO : ∀ r', r' ≤ n → m (BitVec.ofNat w (regionBase n .staticData + 16 + 44 * (n + 1) +
      n * n + n * n + i * (n + 1) + r')) = some (.word (BitVec.ofNat w
        (bdLayerCount (bdLayerKey ctx.graph (L.bdAt i)) n r'))) := by
    intro r' hr'
    have h0 := h.layer i r' hr'
    rw [bdLayer_O_eq] at h0
    unfold stO stL stD at h0
    rw [show regionBase n .staticData + 16 + 44 * (n + 1) + n * n + n * n + (i : ℕ) * (n + 1) +
      r' = regionBase n .staticData + (16 + 44 * (n + 1) + n * n + n * n) + i * (n + 1) + r'
      by omega]
    exact h0
  obtain ⟨ord, so, rowL⟩ := h.byDist i
  have so' : IsStableOrder (bdLayerKey ctx.graph (L.bdAt i)) n ord := so
  have olen := so'.length
  unfold boundary74Layer
  rw [show dir74N = 193 from rfl]
  mstep copyWordCell_spec (dst := C + 5) dN'
  mstep piece74LeCells_spec (a := n) (b := r) (by cell_read) (by cell_read)
  by_cases hrn : r < n
  ·
    have flag : (if n ≤ r then 1 else 0) = 0 := by split_ifs <;> omega
    refine MemSpec.iteCell_zero (by cell_read [flag]) ?_
    set key := bdLayerKey ctx.graph (L.bdAt i) with hkey
    have loLe := bdLayerCount_le key n r
    have hiLe := bdLayerCount_le key n (r + 1)
    have succ := bdLayerCount_succ key n r
    have rLo := rO r (by omega)
    have rHi := rO (r + 1) (by omega)
    rw [← Nat.add_assoc] at rHi
    have hseg := bdLayer_stable_segment so' r
    unfold boundary74LayerMain
    refine MemSpec.bind (boundary74LayerRows_spec (S := regionBase n .staticData)
      (n := n) (s := L.bdAt i) (i := i) (r := r) (by omega) (by omega) (by omega) (by omega)
      (by cell_read) (by cell_read) (by cell_read)
      (by rw [show dir74Base .staticData = 227 from rfl]; cell_read) (by cell_read)) ?_
    rintro k₁ m₁ ⟨c10, c12, c13, same₁, keep₁, hk₁⟩
    have far₁ : ∀ a, a < 2 ^ w → C + 22 ≤ a → m₁ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := by
      intro a fa ha
      rw [keep₁.read fa (by omega) (Or.inr (Nat.zero_le _))]
      cell_read
    have low₁ : ∀ a, a < C + 5 → m₁ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := by
      intro a ha
      rw [same₁.read (i := a) (by omega) (by omega) (by omega)]
      cell_read
    refine MemSpec.bind (boundary74LayerBounds_spec (n := n)
      (Op := regionBase n .staticData + 16 + 44 * (n + 1) + n * n + n * n + i * (n + 1) + r)
      (lo := bdLayerCount key n r) (hi := bdLayerCount key n (r + 1)) (outBase := outBase)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ((low₁ _ (by omega)).trans outCell) ((same₁.read (i := C + 5) (by omega) (by omega) (by omega)).trans
        (by cell_read)) c10 c12 c13
      ((far₁ _ (by omega) (by omega)).trans rLo) ((far₁ _ (by omega) (by omega)).trans rHi)) ?_
    rintro k₂ m₂ ⟨c12', c16, c17, c18, same₂, keep₂, hk₂⟩
    have far : ∀ a, a < 2 ^ w → C + 22 ≤ a → m₂ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := by
      intro a fa ha
      rw [keep₂.read fa (by omega) (Or.inr (Nat.zero_le _))]
      exact far₁ a fa ha
    have low₂ : ∀ a, a < C + 5 → m₂ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := by
      intro a ha
      rw [same₂.read (i := a) (by omega) (by omega) (by omega)]
      exact low₁ a ha
    have tlt : ∀ t ∈ (ord.drop (bdLayerCount key n r)).take
        (bdLayerCount key n (r + 1) - bdLayerCount key n r), t < n := fun t ht ↦
      bdLayer_stable_lt so' (((List.take_sublist _ _).trans (List.drop_sublist _ _)).subset ht)
    refine MemSpec.mono (boundary74LayerLoop_spec (len := bdLayerCount key n (r + 1) -
        bdLayerCount key n r)
      (sl := (ord.drop (bdLayerCount key n r)).take
        (bdLayerCount key n (r + 1) - bdLayerCount key n r))
      (rowp := regionBase n .staticData + 16 + 44 * (n + 1) + n * n + i * n +
        bdLayerCount key n r)
      (memBase := memBase) (rankBase := rankBase) (outBase := outBase)
      (bit := bdLayerBit ground) (rank := bdLayerRank order ground)
      (by simp [olen]; omega) (by omega) (by omega) (by omega) (by omega)
      (fun t ht ↦ by have := tlt t ht; omega) (fun t ht ↦ by have := tlt t ht; omega)
      (by omega) ?_ ((low₂ _ (by omega)).trans memCell) ((low₂ _ (by omega)).trans rankCell)
      c12' c16 c17 c18 ?_ ?_ ?_) ?_
    · intro t _
      unfold bdLayerBit
      split_ifs <;> omega
    · intro q hq
      simp only [List.length_take, List.length_drop] at hq
      have hq' : bdLayerCount key n r + q < ord.length := by omega
      have := rowL (bdLayerCount key n r + q) hq'
      have e : ((ord.drop (bdLayerCount key n r)).take
          (bdLayerCount key n (r + 1) - bdLayerCount key n r))[q]'(by simp [olen]; omega) =
            ord[bdLayerCount key n r + q] := by simp
      rw [e]
      refine (far _ ?_ ?_).trans ?_
      · omega
      · omega
      unfold stL stD at this
      rw [show regionBase n .staticData + 16 + 44 * (n + 1) + n * n + (i : ℕ) * n +
        bdLayerCount key n r + q = regionBase n .staticData + (16 + 44 * (n + 1) + n * n) +
          i * n + (bdLayerCount key n r + q) by omega]
      exact this
    · intro t ht
      have tl := tlt t ht
      have e : bdLayerBit ground t = if (⟨t, tl⟩ : Fin n) ∈ ground then 1 else 0 := by
        simp [bdLayerBit, tl]
      rw [e]
      refine (far _ ?_ ?_).trans ?_
      · omega
      · omega
      exact memWords ⟨t, tl⟩
    · intro t ht
      have tl := tlt t ht
      have e : bdLayerRank order ground t = localRank order ground ⟨t, tl⟩ := by
        simp [bdLayerRank, tl]
      rw [e]
      refine (far _ ?_ ?_).trans ?_
      · omega
      · omega
      exact rankWords ⟨t, tl⟩
    · rintro k m' ⟨pw, cnt, f, same, hk⟩
      rw [hseg, bdLayer_list_eq] at pw cnt
      have k₀ : Keeps (C + 22) outBase (outBase + n) m
          (cellUpdate (cellUpdate m (C + 5) (.word (BitVec.ofNat w n))) (C + 6)
            (.word (BitVec.ofNat w (if n ≤ r then 1 else 0)))) := by
        bl_keeps
      have kAll : Keeps (C + 22) outBase (outBase + n) m m' :=
        ((k₀.trans (bdLayer_keeps_widen keep₁ (by omega))).trans
          (bdLayer_keeps_widen keep₂ (by omega))).trans (f.mono le_rfl le_rfl (by omega))
      have s₀ : Same 0 (C + 5) m
          (cellUpdate (cellUpdate m (C + 5) (.word (BitVec.ofNat w n))) (C + 6)
            (.word (BitVec.ofNat w (if n ≤ r then 1 else 0)))) := by
        bl_same
      have sAll : Same 0 (C + 5) m m' :=
        ((s₀.trans (same₁.mono le_rfl (by omega))).trans (same₂.mono le_rfl (by omega))).trans
          (same.mono le_rfl (by omega))
      have card : bdLayerCount key n (r + 1) - bdLayerCount key n r =
          (boundaryInsertions ctx.graph (r : ℤ) (L.bdAt i) Finset.univ).card := by
        rw [bdLayer_univ_card conn, ← hkey]
        omega
      refine ⟨pw, cnt, sAll, kAll, h.of_keeps_above fits kAll (by omega) (by omega), ?_⟩
      rw [← card]
      clear * - hk hk₁ hk₂
      omega
  ·
    have flag : (if n ≤ r then 1 else 0) = 1 := by split_ifs <;> omega
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by cell_read [flag])
      (ofNat_word_ne_zero (by omega) (by omega)) ?_
    mlast subCells_spec (by cell_read) (by cell_read)
    have empty := layerRankList_eq_nil conn (L.bdAt i) (r := r) (by omega) order ground
    rw [empty]
    have kAll : Keeps (C + 22) outBase (outBase + n) m
        (cellUpdate (cellUpdate (cellUpdate m (C + 5) (.word (BitVec.ofNat w n))) (C + 6)
          (.word (BitVec.ofNat w (if n ≤ r then 1 else 0)))) (C + 18)
          (.word (BitVec.ofNat w (n - n)))) := by
      bl_keeps
    refine ⟨fun j hj ↦ absurd hj (by simp), by simp only [Holds, List.length_nil]; cell_read [Nat.sub_self], ?_, kAll,
      h.of_keeps_above fits kAll (by omega) (by omega), by omega⟩
    bl_same

public theorem boundary74Layer_pieceRegion {C n r a b c : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L)
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) {s : Fin n} (hs : s ∈ L.bd)
    (ctrl : C + 22 ≤ low74Dir) (ac : a + n ≤ c) (bc : b + n ≤ c) (cFit : c + n < seg n)
    (rFits : r < 2 ^ wordWidth 96 n)
    (sCell : Holds m C s) (rCell : Holds m (C + 1) r)
    (memCell : Holds m (C + 2) (regionBase n .piece + a))
    (rankCell : Holds m (C + 3) (regionBase n .piece + b))
    (outCell : Holds m (C + 4) (regionBase n .piece + c))
    (memWords : ∀ x : Fin n, Holds m (regionBase n .piece + a + x) (if x ∈ ground then 1 else 0))
    (rankWords : ∀ x : Fin n, Holds m (regionBase n .piece + b + x) (localRank order ground x)) :
    MemSpec (boundary74Layer C) m fun k m' ↦
      PositionWords (regionBase n .piece + c) (layerRankList ctx.graph s r order ground) m' ∧
      Holds m' (C + 18) (layerRankList ctx.graph s r order ground).length ∧
      Same 0 (C + 5) m m' ∧
      Keeps (C + 22) (regionBase n .piece + c) (regionBase n .piece + c + n) m m' ∧
      Static74 m' ctx L ∧
      k ≤ 76 * (boundaryInsertions ctx.graph (r : ℤ) s Finset.univ).card + 210 := by
  have fit := static74_fits n
  have pl : regionBase n .bfsWork + seg n ≤ regionBase n .piece :=
    regionBase_le (by simp [Region74.index])
  have outFits : regionBase n .piece + (c + n) < 2 ^ wordWidth 96 n :=
    regionBase_add_lt .piece cFit
  exact boundary74Layer_spec h order ground hs ctrl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) rFits sCell rCell memCell rankCell outCell memWords rankWords

#print axioms bdLayer_stable_lt
#print axioms bdLayer_stable_nodup
#print axioms bdLayer_stable_mono
#print axioms bdLayer_pos_card
#print axioms bdLayer_stable_lt_iff
#print axioms bdLayerCount_succ
#print axioms bdLayerCount_le
#print axioms bdLayer_stable_segment
#print axioms bdLayer_fin_card
#print axioms bdLayer_O_eq
#print axioms bdLayer_mem_signedDistanceLayer
#print axioms bdLayer_univ_card
#print axioms layerRankList_spec
#print axioms bdLayer_map_val_finRange
#print axioms bdLayer_list_eq
#print axioms layerRankList_eq_nil
#print axioms boundary74LayerLoop_spec
#print axioms bdLayer_keeps_widen
#print axioms boundary74LayerRows_spec
#print axioms boundary74LayerBounds_spec
#print axioms boundary74Layer_spec
#print axioms boundary74Layer_pieceRegion

end BaselineAudit
