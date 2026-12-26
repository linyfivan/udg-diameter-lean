module

public import Section74ConvOverheadAudit
public import Piece74RanksAudit

namespace BaselineAudit

open scoped BigOperators

section restrict

variable {m n k : ℕ}

public theorem sameSignature_refl (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (x : Fin n) : SameSignature sample row x x :=
  (sampleSignature_eq_iff sample row x x).mp rfl

public theorem sameSignature_comp_iff (sample : Fin m → Bool) (matrix : Fin m → Fin n → Bool)
    (idx : Fin k → Fin n) (j j' : Fin k) :
    SameSignature sample (fun i j ↦ matrix i (idx j)) j j' ↔
      SameSignature sample matrix (idx j) (idx j') := by
  rw [← sampleSignature_eq_iff, ← sampleSignature_eq_iff]
  exact Iff.rfl

public theorem mem_class_iff_of_mem {sample : Fin m → Bool} {row : Fin m → Fin n → Bool}
    {S : Finset (Fin n)} {a y : Fin n} (h : ∀ x, x ∈ S ↔ SameSignature sample row x a)
    (hy : y ∈ S) : ∀ x, x ∈ S ↔ SameSignature sample row x y := by
  have ya := (sampleSignature_eq_iff sample row y a).mpr ((h y).mp hy)
  intro x
  rw [h x, ← sampleSignature_eq_iff, ← sampleSignature_eq_iff, ya]

public theorem RowBlockPartition.pairwise_disjoint {X : Type*} {source target : X ≃ Fin n}
    {blocks : List RowBlock} {members : RowBlock → Finset X}
    (partition : RowBlockPartition source target blocks members) :
    blocks.Pairwise (fun a b ↦ Disjoint (members a) (members b)) := by
  refine partition.ordered.imp_of_mem ?_
  intro a b ha hb gap
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  have inA := (partition.targetBlock a ha x).mp hxa
  have inB := (partition.targetBlock b hb x).mp hxb
  omega

private theorem nodup_of_pairwise_disjoint {α : Type*} {l : List (Finset α)}
    (disjoint : l.Pairwise Disjoint) (nonempty : ∀ A ∈ l, A.Nonempty) : l.Nodup := by
  unfold List.Nodup
  refine disjoint.imp_of_mem ?_
  intro A B hA _ apart same
  subst same
  obtain ⟨x, hx⟩ := nonempty A hA
  exact Finset.disjoint_left.mp apart hx hx

private theorem sum_map_filter_nonempty {α : Type*} (l : List (Finset α)) (g : Finset α → ℕ)
    (zero : ∀ A : Finset α, ¬ A.Nonempty → g A = 0) :
    ((l.filter (fun A ↦ decide A.Nonempty)).map g).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.Nonempty
    · simp [h, ih]
    · simp [h, ih, zero a h]

public structure RestrictedDescriptors (sample : Fin m → Bool) (matrix : Fin m → Fin n → Bool)
    (R : Finset (Fin n)) (idx : Fin k → Fin n) (blocks : List RowBlock)
    (members : RowBlock → Finset (Fin k)) : Prop where
  injective : Function.Injective idx
  range : ∀ y, y ∈ R ↔ ∃ j, idx j = y
  partition : ∃ source target : Fin k ≃ Fin k, RowBlockPartition source target blocks members
  classes : ∀ b ∈ blocks, ∃ a : Fin k, ∀ j : Fin k, j ∈ members b ↔
    SameSignature sample (fun i j ↦ matrix i (idx j)) j a

@[expose] public def restrictedRegions (blocks : List RowBlock) (members : RowBlock → Finset (Fin n))
    (R : Finset (Fin n)) : List (Finset (Fin n)) :=
  (blocks.map fun b ↦ members b ∩ R).filter (fun A ↦ decide A.Nonempty)

@[expose] public def localRegions (idx : Fin k → Fin n) (blocks : List RowBlock)
    (members : RowBlock → Finset (Fin k)) : List (Finset (Fin n)) :=
  blocks.map fun b ↦ (members b).image idx

private theorem image_eq_inter {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {R : Finset (Fin n)} {idx : Fin k → Fin n} (range : ∀ y, y ∈ R ↔ ∃ j, idx j = y)
    {L : Finset (Fin k)} {M : Finset (Fin n)} {j : Fin k}
    (local' : ∀ j', j' ∈ L ↔ SameSignature sample matrix (idx j') (idx j))
    (global : ∀ x, x ∈ M ↔ SameSignature sample matrix x (idx j)) :
    L.image idx = M ∩ R := by
  ext z
  simp only [Finset.mem_image, Finset.mem_inter, range z, global z, local']
  constructor
  · rintro ⟨j', h, rfl⟩
    exact ⟨h, j', rfl⟩
  · rintro ⟨h, j', rfl⟩
    exact ⟨j', h, rfl⟩

public theorem mem_localRegions_iff {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    {R : Finset (Fin n)} {idx : Fin k → Fin n} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin k)}
    (restricted : RestrictedDescriptors sample matrix R idx lblocks lmembers) (A : Finset (Fin n)) :
    A ∈ localRegions idx lblocks lmembers ↔ A ∈ restrictedRegions blocks members R := by
  obtain ⟨_, range, ⟨lsource, ltarget, lpartition⟩, lclasses⟩ := restricted
  have globalClass (b : RowBlock) (hb : b ∈ blocks) (y : Fin n) (hy : y ∈ members b) :
      ∀ x, x ∈ members b ↔ SameSignature sample matrix x y := by
    obtain ⟨a, ha⟩ := classes b hb
    exact mem_class_iff_of_mem ha hy
  have localClass (lb : RowBlock) (hlb : lb ∈ lblocks) (j : Fin k) (hj : j ∈ lmembers lb) :
      ∀ j', j' ∈ lmembers lb ↔ SameSignature sample matrix (idx j') (idx j) := by
    obtain ⟨a, ha⟩ := lclasses lb hlb
    intro j'
    rw [mem_class_iff_of_mem (row := fun i j ↦ matrix i (idx j)) ha hj j']
    exact sameSignature_comp_iff sample matrix idx j' j
  unfold localRegions restrictedRegions
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨lb, hlb, rfl⟩
    obtain ⟨a, ha⟩ := lclasses lb hlb
    have self : a ∈ lmembers lb := (ha a).mpr (sameSignature_refl _ _ a)
    obtain ⟨b, hb, hy⟩ := partition.covers (idx a)
    have eq := image_eq_inter range (localClass lb hlb a self) (globalClass b hb _ hy)
    refine ⟨⟨b, hb, eq.symm⟩, ?_⟩
    rw [eq]
    exact ⟨idx a, Finset.mem_inter.mpr ⟨hy, (range _).mpr ⟨a, rfl⟩⟩⟩
  · rintro ⟨⟨b, hb, rfl⟩, ⟨z, hz⟩⟩
    obtain ⟨hzb, hzR⟩ := Finset.mem_inter.mp hz
    obtain ⟨j, rfl⟩ := (range z).mp hzR
    obtain ⟨lb, hlb, hj⟩ := lpartition.covers j
    exact ⟨lb, hlb, image_eq_inter range (localClass lb hlb j hj) (globalClass b hb _ hzb)⟩

private theorem localRegions_nodup {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {R : Finset (Fin n)} {idx : Fin k → Fin n} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin k)}
    (restricted : RestrictedDescriptors sample matrix R idx lblocks lmembers) :
    (localRegions idx lblocks lmembers).Nodup := by
  obtain ⟨inj, _, ⟨_, _, lpartition⟩, lclasses⟩ := restricted
  apply nodup_of_pairwise_disjoint
  · exact List.pairwise_map.mpr (lpartition.pairwise_disjoint.imp fun h ↦
      (Finset.disjoint_image inj).mpr h)
  · intro A hA
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hA
    obtain ⟨a, ha⟩ := lclasses lb hlb
    exact ⟨idx a, Finset.mem_image_of_mem _ ((ha a).mpr (sameSignature_refl _ _ a))⟩

private theorem restrictedRegions_nodup {source target : Fin n ≃ Fin n} {blocks : List RowBlock}
    {members : RowBlock → Finset (Fin n)} (partition : RowBlockPartition source target blocks members)
    (R : Finset (Fin n)) : (restrictedRegions blocks members R).Nodup := by
  apply nodup_of_pairwise_disjoint
  · exact (List.pairwise_map.mpr (partition.pairwise_disjoint.imp fun h ↦
      h.mono Finset.inter_subset_left Finset.inter_subset_left)).filter _
  · intro A hA
    exact of_decide_eq_true (List.mem_filter.mp hA).2

public theorem restrictedBlocks_perm {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    {R : Finset (Fin n)} {idx : Fin k → Fin n} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin k)}
    (restricted : RestrictedDescriptors sample matrix R idx lblocks lmembers) :
    (localRegions idx lblocks lmembers).Perm (restrictedRegions blocks members R) :=
  (List.perm_ext_iff_of_nodup (localRegions_nodup restricted)
    (restrictedRegions_nodup partition R)).mpr
    (mem_localRegions_iff partition classes restricted)

public theorem restrictedBlocks_eq {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    {R : Finset (Fin n)} {idx : Fin k → Fin n} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin k)}
    (restricted : RestrictedDescriptors sample matrix R idx lblocks lmembers)
    {lsource ltarget : Fin k ≃ Fin k}
    (lpartition : RowBlockPartition lsource ltarget lblocks lmembers)
    (monotone : ∀ j j', ltarget j < ltarget j' → target (idx j) < target (idx j')) :
    localRegions idx lblocks lmembers = restrictedRegions blocks members R := by
  let rel : Finset (Fin n) → Finset (Fin n) → Prop := fun A B ↦
    A.Nonempty ∧ ∀ x ∈ A, ∀ y ∈ B, target x < target y
  have : Std.Irrefl rel := ⟨fun A h ↦ by
    obtain ⟨⟨x, hx⟩, h⟩ := h
    exact lt_irrefl _ (h x hx x hx)⟩
  have : Std.Antisymm rel := ⟨fun A B h1 h2 ↦ by
    obtain ⟨⟨x, hx⟩, h1⟩ := h1
    obtain ⟨⟨y, hy⟩, h2⟩ := h2
    exact absurd ((h1 x hx y hy).trans (h2 y hy x hx)) (lt_irrefl _)⟩
  have lclasses := restricted.classes
  have localSorted : (localRegions idx lblocks lmembers).Pairwise rel := by
    unfold localRegions
    refine List.pairwise_map.mpr (lpartition.ordered.imp_of_mem ?_)
    intro a b ha hb gap
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := lclasses a ha
      exact ⟨idx x, Finset.mem_image_of_mem _ ((hx x).mpr (sameSignature_refl _ _ x))⟩
    · intro x hx y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hy
      have inA := (lpartition.targetBlock a ha j).mp hj
      have inB := (lpartition.targetBlock b hb j').mp hj'
      exact monotone j j' (Fin.lt_def.mpr (by omega))
  have globalSorted : (restrictedRegions blocks members R).Pairwise rel := by
    unfold restrictedRegions
    have mapped : (blocks.map fun b ↦ members b ∩ R).Pairwise
        (fun A B ↦ ∀ x ∈ A, ∀ y ∈ B, target x < target y) := by
      refine List.pairwise_map.mpr (partition.ordered.imp_of_mem ?_)
      intro a b ha hb gap x hx y hy
      have inA := (partition.targetBlock a ha x).mp (Finset.mem_inter.mp hx).1
      have inB := (partition.targetBlock b hb y).mp (Finset.mem_inter.mp hy).1
      exact Fin.lt_def.mpr (by omega)
    refine (mapped.filter _).imp_of_mem ?_
    intro A B hA _ h
    exact ⟨of_decide_eq_true (List.mem_filter.mp hA).2, h⟩
  exact List.Pairwise.eq_of_mem_iff localSorted globalSorted
    (mem_localRegions_iff partition classes restricted)

#print axioms sameSignature_refl
#print axioms sameSignature_comp_iff
#print axioms mem_class_iff_of_mem
#print axioms RowBlockPartition.pairwise_disjoint
#print axioms mem_localRegions_iff
#print axioms restrictedBlocks_perm
#print axioms restrictedBlocks_eq

public theorem blockExceptions_image_card {X Y : Type*} [DecidableEq Y] {f : X → Y}
    (inj : Function.Injective f) (S : Finset X) (row : Y → Bool) (c : Bool) :
    (blockExceptions (S.image f) row c).card = (blockExceptions S (fun x ↦ row (f x)) c).card := by
  unfold blockExceptions
  rw [Finset.filter_image, Finset.card_image_of_injective _ inj]

public theorem blockMinority_image {X Y : Type*} [DecidableEq Y] {f : X → Y}
    (inj : Function.Injective f) (S : Finset X) (row : Y → Bool) :
    (blockExceptions (S.image f) row (blockMajority (S.image f) row)).card =
      (blockExceptions S (fun x ↦ row (f x)) (blockMajority S (fun x ↦ row (f x)))).card := by
  have major : blockMajority (S.image f) row = blockMajority S (fun x ↦ row (f x)) := by
    unfold blockMajority
    rw [blockExceptions_image_card inj, blockExceptions_image_card inj]
  rw [major, blockExceptions_image_card inj]

public theorem restrictedMinority_eq {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    {R : Finset (Fin n)} {idx : Fin k → Fin n} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin k)}
    (restricted : RestrictedDescriptors sample matrix R idx lblocks lmembers) (row : Fin n → Bool) :
    (lblocks.map fun lb ↦ (blockExceptions (lmembers lb) (fun j ↦ row (idx j))
        (blockMajority (lmembers lb) (fun j ↦ row (idx j)))).card).sum =
      (blocks.map fun b ↦ (blockExceptions (members b ∩ R) row
        (blockMajority (members b ∩ R) row)).card).sum := by
  let g : Finset (Fin n) → ℕ := fun A ↦ (blockExceptions A row (blockMajority A row)).card
  have local' : (lblocks.map fun lb ↦ (blockExceptions (lmembers lb) (fun j ↦ row (idx j))
      (blockMajority (lmembers lb) (fun j ↦ row (idx j)))).card) =
      (localRegions idx lblocks lmembers).map g := by
    unfold localRegions
    rw [List.map_map]
    apply List.map_congr_left
    intro lb _
    exact (blockMinority_image restricted.injective (lmembers lb) row).symm
  have global : (blocks.map fun b ↦ (blockExceptions (members b ∩ R) row
      (blockMajority (members b ∩ R) row)).card) = (blocks.map fun b ↦ members b ∩ R).map g := by
    rw [List.map_map]
    rfl
  rw [local', global, ((restrictedBlocks_perm partition classes restricted).map g).sum_eq]
  unfold restrictedRegions
  apply sum_map_filter_nonempty
  intro A h
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  rfl

public theorem restrictedBlocks_length_le {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    {R : Finset (Fin n)} {idx : Fin k → Fin n} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin k)}
    (restricted : RestrictedDescriptors sample matrix R idx lblocks lmembers) :
    lblocks.length ≤ blocks.length := by
  have h := (restrictedBlocks_perm partition classes restricted).length_eq
  unfold localRegions restrictedRegions at h
  rw [List.length_map] at h
  rw [h]
  exact (List.length_filter_le _ _).trans_eq (List.length_map _)

#print axioms blockExceptions_image_card
#print axioms blockMinority_image
#print axioms restrictedMinority_eq
#print axioms restrictedBlocks_length_le

public theorem legMinorityTotal_eq_restricted {P : Type*} {sample : Fin m → Bool}
    {matrix : Fin m → Fin n → Bool} {source target : Fin n ≃ Fin n} {blocks : List RowBlock}
    {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    (pieces : Finset P) (ground : P → Finset (Fin n)) (rows : P → Finset (Fin m))
    (idx : (p : P) → Fin (ground p).card → Fin n) (lblocks : P → List RowBlock)
    (lmembers : (p : P) → RowBlock → Finset (Fin (ground p).card))
    (restricted : ∀ p ∈ pieces,
      RestrictedDescriptors sample matrix (ground p) (idx p) (lblocks p) (lmembers p)) :
    legMinorityTotal matrix blocks pieces (fun b p ↦ members b ∩ ground p) rows =
      ∑ p ∈ pieces, ∑ i ∈ rows p, ((lblocks p).map fun lb ↦
        (blockExceptions (lmembers p lb) (fun j ↦ matrix i (idx p j))
          (blockMajority (lmembers p lb) (fun j ↦ matrix i (idx p j)))).card).sum := by
  unfold legMinorityTotal
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro i _
  exact (restrictedMinority_eq partition classes (restricted p hp) (matrix i)).symm

#print axioms legMinorityTotal_eq_restricted

public theorem restrictAt_injective (order : Fin n ≃ Fin n) (R : Finset (Fin n)) :
    Function.Injective (restrictAt order R) :=
  fun _ _ h ↦ (localEquiv order R).injective (Subtype.ext h)

public theorem mem_iff_exists_restrictAt (order : Fin n ≃ Fin n) (R : Finset (Fin n))
    (y : Fin n) : y ∈ R ↔ ∃ j, restrictAt order R j = y := by
  constructor
  · intro hy
    exact ⟨_, restrictAt_localRank order R hy⟩
  · rintro ⟨j, rfl⟩
    exact restrictAt_mem order R j

public theorem target_lt_of_transferOrder_lt (source target : Fin n ≃ Fin n) (R : Finset (Fin n))
    (j j' : Fin R.card) (h : transferOrder source target R j < transferOrder source target R j') :
    target (restrictAt source R j) < target (restrictAt source R j') := by
  have ranks : localRank target R (restrictAt source R j) <
      localRank target R (restrictAt source R j') := h
  rw [localRank_eq_card, localRank_eq_card] at ranks
  by_contra hle
  have le := not_lt.mp hle
  refine absurd ranks (not_lt.mpr (Finset.card_le_card fun u hu ↦ ?_))
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 le⟩

public theorem restrictAt_exactKey (order : Fin n ≃ Fin n) (R : Finset (Fin n))
    (sample : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (label : Fin n → ℕ)
    (exactKey : ∀ x y, label x = label y ↔ SameSignature sample matrix x y) :
    ∀ x y, (label ∘ restrictAt order R) x = (label ∘ restrictAt order R) y ↔
      SameSignature sample (fun i j ↦ matrix i (restrictAt order R j)) x y :=
  fun x y ↦ (exactKey _ _).trans (sameSignature_comp_iff sample matrix (restrictAt order R) x y).symm

public theorem restrictedDescriptors_of_partition (source : Fin n ≃ Fin n) (R : Finset (Fin n))
    {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool} {lsource ltarget : Fin R.card ≃ Fin R.card}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin R.card)}
    (lpartition : RowBlockPartition lsource ltarget lblocks lmembers)
    (lclasses : ∀ b ∈ lblocks, ∃ a : Fin R.card, ∀ j, j ∈ lmembers b ↔
      SameSignature sample (fun i j ↦ matrix i (restrictAt source R j)) j a) :
    RestrictedDescriptors sample matrix R (restrictAt source R) lblocks lmembers :=
  ⟨restrictAt_injective source R, mem_iff_exists_restrictAt source R, ⟨_, _, lpartition⟩, lclasses⟩

public theorem restrictAt_restrictedBlocks_eq {sample : Fin m → Bool}
    {matrix : Fin m → Fin n → Bool} {source target : Fin n ≃ Fin n} {blocks : List RowBlock}
    {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    (R : Finset (Fin n)) {lsource : Fin R.card ≃ Fin R.card} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin R.card)}
    (lpartition : RowBlockPartition lsource (transferOrder source target R) lblocks lmembers)
    (lclasses : ∀ b ∈ lblocks, ∃ a : Fin R.card, ∀ j, j ∈ lmembers b ↔
      SameSignature sample (fun i j ↦ matrix i (restrictAt source R j)) j a) :
    localRegions (restrictAt source R) lblocks lmembers = restrictedRegions blocks members R :=
  restrictedBlocks_eq partition classes
    (restrictedDescriptors_of_partition source R lpartition lclasses) lpartition
    (target_lt_of_transferOrder_lt source target R)

#print axioms restrictAt_injective
#print axioms mem_iff_exists_restrictAt
#print axioms target_lt_of_transferOrder_lt
#print axioms restrictAt_exactKey
#print axioms restrictedDescriptors_of_partition
#print axioms restrictAt_restrictedBlocks_eq

@[expose] public def localRowCost (w : ℕ) (blocks : List RowBlock)
    (members : RowBlock → Finset (Fin k)) (row : Fin k → Bool) : ℕ :=
  convRowOverhead + convBlockOverhead w * blocks.length +
    convMinorityCost w * (blocks.map fun b ↦
      (blockExceptions (members b) row (blockMajority (members b) row)).card).sum

public theorem restricted_conversionSteps_eq {w : ℕ} {lsource ltarget : Fin k ≃ Fin k}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin k)}
    (lpartition : RowBlockPartition lsource ltarget lblocks lmembers) (row : Fin k → Bool)
    {runs : Array RankedRun} (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((lsource x).val ∈ representedOnes runs) = row x) :
    43 + rowLoopSteps w runs lblocks + 29 * rowFragmentCapacity runs lblocks =
      localRowCost w lblocks lmembers row :=
  lpartition.conversionSteps_eq row valid represented

public theorem localRowCost_le {sample : Fin m → Bool} {matrix : Fin m → Fin n → Bool}
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a)
    {R : Finset (Fin n)} {idx : Fin k → Fin n} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin k)}
    (restricted : RestrictedDescriptors sample matrix R idx lblocks lmembers) (w : ℕ)
    (row : Fin n → Bool) :
    localRowCost w lblocks lmembers (fun j ↦ row (idx j)) ≤
      convRowOverhead + convBlockOverhead w * blocks.length +
        convMinorityCost w * (blocks.map fun b ↦ (blockExceptions (members b ∩ R) row
          (blockMajority (members b ∩ R) row)).card).sum := by
  unfold localRowCost
  rw [restrictedMinority_eq partition classes restricted row]
  have := restrictedBlocks_length_le partition classes restricted
  have := Nat.mul_le_mul_left (convBlockOverhead w) this
  omega

#print axioms restricted_conversionSteps_eq
#print axioms localRowCost_le

end restrict

public theorem legWork_le_roundLegBudget_restricted {ι : Type*} {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (w : ℕ)
    (step : RoundConversion) {d : ConversionLegData n}
    (valid : d.Valid tag draw (unitRoundRow point kind r tag center) step)
    (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) (b : Bool)
    (idx : (p : ι) → Fin (ground p).card → Fin n) (lblocks : ι → List RowBlock)
    (lmembers : (p : ι) → RowBlock → Finset (Fin (ground p).card))
    (restricted : ∀ p ∈ pieces, RestrictedDescriptors (viewSample tag draw (step.legView b))
      (unitRoundRow point kind r tag center) (ground p) (idx p) (lblocks p) (lmembers p)) :
    legWork tag center step pieces piece bd (fun p i ↦ localRowCost w (lblocks p) (lmembers p)
        (fun j ↦ unitRoundRow point kind r tag center i (idx p j))) ≤
      convLegFactor w * roundLegBudget tag draw (unitRoundRow point kind r tag center) step
        (step.legView b) := by
  obtain ⟨_, _, ⟨source, target, partition⟩, classes⟩ := valid.leg b
  exact legWork_le_roundLegBudget point kind r tag center draw w step valid pieces piece bd ground
    disjoint b _ (fun p hp i _ ↦ localRowCost_le partition classes (restricted p hp) w _)

public theorem roundConversionCost_le_roundLegBudgetSum_restricted {ι : Type*} {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (last w : ℕ)
    (data : RoundConversion → ConversionLegData n)
    (valid : ∀ step ∈ roundConversionList last,
      (data step).Valid tag draw (unitRoundRow point kind r tag center) step)
    (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece)
    (idx : RoundConversion → Bool → (p : ι) → Fin (ground p).card → Fin n)
    (lblocks : RoundConversion → Bool → ι → List RowBlock)
    (lmembers : RoundConversion → Bool → (p : ι) → RowBlock → Finset (Fin (ground p).card))
    (restricted : ∀ step ∈ roundConversionList last, ∀ b, ∀ p ∈ pieces,
      RestrictedDescriptors (viewSample tag draw (step.legView b))
        (unitRoundRow point kind r tag center) (ground p) (idx step b p) (lblocks step b p)
        (lmembers step b p)) :
    ((roundConversionList last).map fun step ↦
        legWork tag center step pieces piece bd (fun p i ↦ localRowCost w (lblocks step false p)
          (lmembers step false p)
          (fun j ↦ unitRoundRow point kind r tag center i (idx step false p j))) +
        legWork tag center step pieces piece bd (fun p i ↦ localRowCost w (lblocks step true p)
          (lmembers step true p)
          (fun j ↦ unitRoundRow point kind r tag center i (idx step true p j)))).sum ≤
      convLegFactor w * roundLegBudgetSum tag draw (unitRoundRow point kind r tag center) last := by
  refine roundConversionCost_le_roundLegBudgetSum point kind r tag center draw last w data valid
    pieces piece bd ground disjoint
    (fun step b p i ↦ localRowCost w (lblocks step b p) (lmembers step b p)
      (fun j ↦ unitRoundRow point kind r tag center i (idx step b p j))) ?_
  intro step listed b p hp i _
  obtain ⟨_, _, ⟨source, target, partition⟩, classes⟩ := (valid step listed).leg b
  exact localRowCost_le partition classes (restricted step listed b p hp) w _

#print axioms legWork_le_roundLegBudget_restricted
#print axioms roundConversionCost_le_roundLegBudgetSum_restricted

end BaselineAudit
