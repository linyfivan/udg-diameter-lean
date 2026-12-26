module

public import ArcEndCoalesceAudit
public import LowerEnvelopeMergeAudit

namespace BaselineAudit

open Set

@[expose] public def lowerEnvelopeCenterKey (wantMin : Bool) (p : ℝ × ℝ) : ℝ :=
  if wantMin then p.1 else -p.1

private theorem minWinnerAbscissa {R x y : ℝ} {a b : ℝ × ℝ}
    (xy : x < y) (distinct : a ≠ b)
    (ax : 0 ≤ R - (x - a.1)^2) (by' : 0 ≤ R - (y - b.1)^2)
    (wx : lowerCircularArc R a.1 a.2 x ≤ lowerCircularArc R b.1 b.2 x)
    (wy : lowerCircularArc R b.1 b.2 y ≤ lowerCircularArc R a.1 a.2 y) :
    a.1 < b.1 := by
  rcases lt_trichotomy a.1 b.1 with lt | eq | gt
  · exact lt
  · rw [← eq] at wx wy
    have dx := lowerCircularArc_sameAbscissa R a.1 a.2 b.2 x
    have dy := lowerCircularArc_sameAbscissa R a.1 a.2 b.2 y
    exact False.elim (distinct (Prod.ext eq (by linarith only [wx, wy, dx, dy])))
  · have order := strictLowerCircularArcDifference (b := b.2) (e := a.2) gt xy ax by'
    linarith only [order, wx, wy]

private theorem winnerKey_lt {R x y : ℝ} {a b : ℝ × ℝ} (wantMin : Bool)
    (xy : x < y) (distinct : a ≠ b)
    (ax : 0 ≤ R - (x - a.1)^2) (bx : 0 ≤ R - (x - b.1)^2)
    (ay : 0 ≤ R - (y - a.1)^2) (by' : 0 ≤ R - (y - b.1)^2)
    (wx : arcHeightCombine wantMin (lowerCircularArc R a.1 a.2 x)
      (lowerCircularArc R b.1 b.2 x) = lowerCircularArc R a.1 a.2 x)
    (wy : arcHeightCombine wantMin (lowerCircularArc R b.1 b.2 y)
      (lowerCircularArc R a.1 a.2 y) = lowerCircularArc R b.1 b.2 y) :
    lowerEnvelopeCenterKey wantMin a < lowerEnvelopeCenterKey wantMin b := by
  cases wantMin
  · change max _ _ = _ at wx wy
    change -a.1 < -b.1
    exact neg_lt_neg (minWinnerAbscissa xy distinct.symm bx ay
      (wx ▸ le_max_right _ _) (wy ▸ le_max_right _ _))
  · change min _ _ = _ at wx wy
    change a.1 < b.1
    exact minWinnerAbscissa xy distinct ax by'
      (wx ▸ min_le_right _ _) (wy ▸ min_le_right _ _)

private theorem commonLowerEnvelope_keyChain (wantMin : Bool) (R rootLo hi : ℝ)
    (family : Finset (ℝ × ℝ)) (f : ℝ → ℝ)
    (full : ∀ p ∈ family, ∀ x ∈ Icc rootLo hi, 0 ≤ R - (x - p.1)^2)
    (optimal : ∀ x ∈ Icc rootLo hi, ∀ p ∈ family,
      arcHeightCombine wantMin (f x) (lowerCircularArc R p.1 p.2 x) = f x)
    (lo : ℝ) (pieces : List (ℝ × (ℝ × ℝ)))
    (start : rootLo ≤ lo)
    (valid : arcEndListValid (representsLowerHeight R f) lo hi pieces)
    (supports : ∀ p ∈ pieces, p.2 ∈ family)
    (distinct : pieces.IsChain (fun a b ↦ a.2 ≠ b.2)) :
    pieces.IsChain (fun a b ↦ lowerEnvelopeCenterKey wantMin a.2 < lowerEnvelopeCenterKey wantMin b.2) := by
  induction pieces generalizing lo with
  | nil => simp
  | cons first rest ih =>
    have h := List.isChain_cons.mp distinct
    refine List.isChain_cons.mpr ⟨?_, ih first.1 (start.trans valid.1.le) valid.2.2.2
      (fun p mem ↦ supports p (List.mem_cons_of_mem _ mem)) h.2⟩
    cases rest with
    | nil => simp
    | cons next suffix =>
      intro p head
      have eq : next = p := by simpa using head
      subst p
      have firstMem := supports first (by simp)
      have nextMem := supports next (by simp)
      have sx : lo ∈ Icc rootLo hi := ⟨start, valid.1.le.trans valid.2.1⟩
      have sy : first.1 ∈ Icc rootLo hi := ⟨start.trans valid.1.le, valid.2.1⟩
      have fx := (valid.2.2.1 lo ⟨le_rfl, valid.1.le⟩).2
      have fy := (valid.2.2.2.2.2.1 first.1 ⟨le_rfl, valid.2.2.2.1.le⟩).2
      have wx := optimal lo sx next.2 nextMem
      have wy := optimal first.1 sy first.2 firstMem
      rw [← fx] at wx
      rw [← fy] at wy
      exact winnerKey_lt wantMin valid.1 (h.1 next (by simp))
        (full _ firstMem _ sx) (full _ nextMem _ sx)
        (full _ firstMem _ sy) (full _ nextMem _ sy) wx wy

public theorem coalescedCommonLowerEnvelope_length (wantMin : Bool) (R lo hi : ℝ)
    (family : Finset (ℝ × ℝ)) (f : ℝ → ℝ)
    (full : ∀ p ∈ family, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2)
    (optimal : ∀ x ∈ Icc lo hi, ∀ p ∈ family,
      arcHeightCombine wantMin (f x) (lowerCircularArc R p.1 p.2 x) = f x)
    (pieces : List (ℝ × (ℝ × ℝ)))
    (valid : arcEndListValid (representsLowerHeight R f) lo hi pieces)
    (supports : ∀ p ∈ pieces, p.2 ∈ family) :
    (coalesceArcEnds pieces).length ≤ family.card := by
  classical
  obtain ⟨meaning, sublist, distinct⟩ := coalesceArcEnds_spec _ _ _ _ valid
  have kept : ∀ p ∈ coalesceArcEnds pieces, p.2 ∈ family :=
    fun p mem ↦ supports p (sublist.subset mem)
  have keyChain := commonLowerEnvelope_keyChain wantMin R lo hi family f full optimal
    lo _ le_rfl meaning kept distinct
  let centers := (coalesceArcEnds pieces).map Prod.snd
  have keyOrder : centers.Pairwise (fun a b ↦
      lowerEnvelopeCenterKey wantMin a < lowerEnvelopeCenterKey wantMin b) := by
    rw [List.pairwise_map]
    exact keyChain.pairwise
  have unique : centers.Nodup := by
    change centers.Pairwise (· ≠ ·)
    apply keyOrder.imp
    intro a b order eq
    subst b
    exact (lt_irrefl _) order
  have subset : centers.toFinset ⊆ family := by
    intro p mem
    obtain ⟨record, belongs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact kept record belongs
  have bound := Finset.card_le_card subset
  rwa [List.toFinset_card_of_nodup unique, List.length_map] at bound

#print axioms coalescedCommonLowerEnvelope_length

end BaselineAudit
