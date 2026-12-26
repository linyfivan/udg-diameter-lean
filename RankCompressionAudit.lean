module

public import RankThresholdAudit

namespace BaselineAudit

@[expose] public def rankCuts {R : Type*} (records : Finset R) (domain : ℕ)
    (start stop : R → ℕ) : Finset ℕ :=
  insert 0 (insert domain (records.image start ∪ records.image stop))

public theorem rankCuts_card {R : Type*} (records : Finset R) (domain : ℕ)
    (start stop : R → ℕ) : (rankCuts records domain start stop).card ≤ 2 * records.card + 2 := by
  unfold rankCuts
  have a := Finset.card_insert_le 0 (insert domain (records.image start ∪ records.image stop))
  have b := Finset.card_insert_le domain (records.image start ∪ records.image stop)
  have c := Finset.card_union_le (records.image start) (records.image stop)
  have d : (records.image start).card ≤ records.card := Finset.card_image_le
  have e : (records.image stop).card ≤ records.card := Finset.card_image_le
  omega

@[expose] public def rankAtomLeft (cuts : Finset ℕ) (zero : 0 ∈ cuts) (rank : ℕ) : ℕ :=
  (cuts.filter (· ≤ rank)).max' ⟨0, Finset.mem_filter.mpr ⟨zero, Nat.zero_le _⟩⟩

public theorem rankAtomLeft_mem_le (cuts : Finset ℕ) (zero : 0 ∈ cuts) (rank : ℕ) :
    rankAtomLeft cuts zero rank ∈ cuts ∧ rankAtomLeft cuts zero rank ≤ rank := by
  exact Finset.mem_filter.mp (Finset.max'_mem _ _)

public theorem rankAtomLeft_cut_iff (cuts : Finset ℕ) (zero : 0 ∈ cuts) (rank : ℕ)
    {cut : ℕ} (present : cut ∈ cuts) : cut ≤ rankAtomLeft cuts zero rank ↔ cut ≤ rank := by
  constructor
  · exact fun h ↦ h.trans (rankAtomLeft_mem_le cuts zero rank).2
  · intro h
    exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨present, h⟩)

public theorem rankAtomLeft_mono (cuts : Finset ℕ) (zero : 0 ∈ cuts) :
    Monotone (rankAtomLeft cuts zero) := by
  intro x y xy
  obtain ⟨mem, le⟩ := rankAtomLeft_mem_le cuts zero x
  exact (rankAtomLeft_cut_iff cuts zero y mem).mpr (le.trans xy)

public theorem rankCuts_fragment_mem_iff {R : Type*} (records : Finset R) (domain : ℕ)
    (start stop : R → ℕ) {disk : R} (present : disk ∈ records) (rank : ℕ) :
    let cuts := rankCuts records domain start stop
    let left := rankAtomLeft cuts (Finset.mem_insert_self _ _) rank
    start disk ≤ left ∧ left < stop disk ↔ start disk ≤ rank ∧ rank < stop disk := by
  let cuts := rankCuts records domain start stop
  have zero : 0 ∈ cuts := Finset.mem_insert_self _ _
  have s : start disk ∈ cuts :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ present)))
  have t : stop disk ∈ cuts :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ present)))
  change start disk ≤ rankAtomLeft cuts zero rank ∧ rankAtomLeft cuts zero rank < stop disk ↔ _
  exact and_congr (rankAtomLeft_cut_iff cuts zero rank s)
    (by simpa only [not_le] using not_congr (rankAtomLeft_cut_iff cuts zero rank t))

public theorem rankCuts_atom_card {R : Type*} (records : Finset R) (domain : ℕ)
    (start stop : R → ℕ) :
    let cuts := rankCuts records domain start stop
    let reps := (Finset.range domain).image (rankAtomLeft cuts (Finset.mem_insert_self _ _))
    reps.card ≤ 2 * records.card + 1 := by
  let cuts := rankCuts records domain start stop
  have zero : 0 ∈ cuts := Finset.mem_insert_self _ _
  have terminal : domain ∈ cuts := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub : (Finset.range domain).image (rankAtomLeft cuts zero) ⊆ cuts.erase domain := by
    intro left h
    obtain ⟨rank, mem, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨cut, le⟩ := rankAtomLeft_mem_le cuts zero rank
    exact Finset.mem_erase.mpr ⟨(le.trans_lt (Finset.mem_range.mp mem)).ne, cut⟩
  have c := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem terminal] at c
  have count := rankCuts_card records domain start stop
  change cuts.card ≤ _ at count
  exact c.trans (by omega)

public theorem rankAtomLeft_eq_self {cuts : Finset ℕ} (zero : 0 ∈ cuts) {cut : ℕ}
    (present : cut ∈ cuts) : rankAtomLeft cuts zero cut = cut :=
  le_antisymm (rankAtomLeft_mem_le cuts zero cut).2
    ((rankAtomLeft_cut_iff cuts zero cut present).mpr le_rfl)

public theorem rankAtomLeft_fiber {cuts : Finset ℕ} (zero : 0 ∈ cuts) {left right rank : ℕ}
    (hasLeft : left ∈ cuts) (hasRight : right ∈ cuts) (ordered : left < right)
    (adjacent : ∀ c ∈ cuts, left < c → right ≤ c) :
    rankAtomLeft cuts zero rank = left ↔ left ≤ rank ∧ rank < right := by
  constructor
  · intro eq
    have le := rankAtomLeft_mem_le cuts zero rank
    have no : ¬right ≤ rank := by
      intro h
      have bad := (rankAtomLeft_cut_iff cuts zero rank hasRight).mpr h
      rw [eq] at bad
      omega
    exact ⟨eq ▸ le.2, Nat.lt_of_not_ge no⟩
  · rintro ⟨lower, upper⟩
    have le := (rankAtomLeft_cut_iff cuts zero rank hasLeft).mpr lower
    obtain ⟨isCut, before⟩ := rankAtomLeft_mem_le cuts zero rank
    refine le_antisymm ?_ le
    by_contra! later
    exact (not_le_of_gt upper) ((adjacent _ isCut later).trans before)

public theorem exists_rankAtomRight {cuts : Finset ℕ} (zero : 0 ∈ cuts) {domain rank : ℕ}
    (terminal : domain ∈ cuts) (inDomain : rank < domain) :
    let left := rankAtomLeft cuts zero rank
    ∃ right ∈ cuts, rank < right ∧ ∀ k, rankAtomLeft cuts zero k = left ↔ left ≤ k ∧ k < right := by
  let left := rankAtomLeft cuts zero rank
  obtain ⟨inCuts, le⟩ := rankAtomLeft_mem_le cuts zero rank
  let later := cuts.filter (left < ·)
  have nonempty : later.Nonempty := ⟨domain, Finset.mem_filter.mpr ⟨terminal, le.trans_lt inDomain⟩⟩
  let right := later.min' nonempty
  have rightIn : right ∈ later := Finset.min'_mem _ _
  have pair := Finset.mem_filter.mp rightIn
  have adjacent (c : ℕ) (inCuts : c ∈ cuts) (lt : left < c) : right ≤ c :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨inCuts, lt⟩)
  have fiber := rankAtomLeft_fiber (rank := rank) zero inCuts pair.1 pair.2 adjacent
  exact ⟨right, pair.1, (fiber.mp rfl).2, fun _ ↦ rankAtomLeft_fiber zero inCuts pair.1 pair.2 adjacent⟩

#print axioms exists_rankAtomRight

#print axioms rankAtomLeft_eq_self
#print axioms rankAtomLeft_fiber

#print axioms rankCuts_card
#print axioms rankAtomLeft_mono
#print axioms rankCuts_fragment_mem_iff
#print axioms rankCuts_atom_card

end BaselineAudit
