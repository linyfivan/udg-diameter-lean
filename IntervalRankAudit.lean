module

public import GlobalRestrictionAudit

namespace BaselineAudit

open scoped BigOperators

@[expose] public def prefixCut (test : ℕ → Bool) (lo len : ℕ) : ℕ × ℕ :=
  if h : len = 0 then (lo, 0)
  else
    let mid := len / 2
    let hit := if test (lo + mid) then
      prefixCut test (lo + mid + 1) (len - mid - 1)
    else
      prefixCut test lo mid
    (hit.1, hit.2 + 1)
termination_by len
decreasing_by all_goals omega

public theorem prefixCut_eq (test : ℕ → Bool) (lo len cut : ℕ)
    (lower : lo ≤ cut) (upper : cut ≤ lo + len)
    (spec : ∀ i, lo ≤ i → i < lo + len → test i = decide (i < cut)) :
    (prefixCut test lo len).1 = cut := by
  rw [prefixCut]
  split
  · omega
  · rename_i nonempty
    dsimp only
    have mid_lt : len / 2 < len := by omega
    rw [spec (lo + len / 2) (by omega) (by omega)]
    by_cases h : lo + len / 2 < cut
    · simp only [h, decide_true]
      exact prefixCut_eq test (lo + len / 2 + 1) (len - len / 2 - 1) cut
        (by omega) (by omega) (fun i a b ↦ spec i (by omega) (by omega))
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact prefixCut_eq test lo (len / 2) cut lower (by omega)
        (fun i a b ↦ spec i a (by omega))
termination_by len
decreasing_by all_goals omega

public theorem prefixCut_probes_le (test : ℕ → Bool) (lo len fuel : ℕ)
    (size : len < 2 ^ fuel) : (prefixCut test lo len).2 ≤ fuel := by
  induction fuel generalizing lo len with
  | zero =>
    have zero : len = 0 := by simpa using size
    subst len
    rw [prefixCut]
    simp
  | succ fuel ih =>
    rw [Nat.pow_succ] at size
    rw [prefixCut]
    split
    · simp
    · rename_i nonempty
      dsimp only
      have leftSize : len / 2 < 2 ^ fuel := by omega
      have rightSize : len - len / 2 - 1 < 2 ^ fuel := by omega
      split
      · exact Nat.succ_le_succ (ih _ _ rightSize)
      · exact Nat.succ_le_succ (ih _ _ leftSize)

public structure RankedRun where
  start : ℕ
  stop : ℕ
  before : ℕ
  deriving Inhabited

@[expose] public def rankedRunAt (runs : Array RankedRun) (i : ℕ) : RankedRun :=
  runs[i]?.getD default

@[expose] public def runPrefixRank (runs : Array RankedRun) (endpoint : ℕ) : ℕ :=
  let cut := (prefixCut (fun i ↦ decide ((rankedRunAt runs i).start < endpoint)) 0 runs.size).1
  if cut = 0 then 0
  else
    let r := rankedRunAt runs (cut - 1)
    r.before + (min r.stop endpoint - r.start)

public structure RankedRunsValid (runs : Array RankedRun) : Prop where
  positive : ∀ i < runs.size, (rankedRunAt runs i).start < (rankedRunAt runs i).stop
  separated : ∀ i j, i < j → j < runs.size →
    (rankedRunAt runs i).stop ≤ (rankedRunAt runs j).start
  cumulative : ∀ i < runs.size, (rankedRunAt runs i).before =
    ∑ j ∈ Finset.range i, ((rankedRunAt runs j).stop - (rankedRunAt runs j).start)

private theorem run_cut_exists (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (endpoint : ℕ) :
    ∃ cut ≤ runs.size, ∀ i < runs.size, (rankedRunAt runs i).start < endpoint ↔ i < cut := by
  classical
  let boundary (i : ℕ) : Prop := runs.size ≤ i ∨ endpoint ≤ (rankedRunAt runs i).start
  have existsBoundary : ∃ i, boundary i := ⟨runs.size, Or.inl le_rfl⟩
  let cut := Nat.find existsBoundary
  have cut_le : cut ≤ runs.size := Nat.find_min' existsBoundary (Or.inl le_rfl)
  refine ⟨cut, cut_le, ?_⟩
  intro i hi
  constructor
  · intro hr
    by_contra! ge
    have cut_lt : cut < runs.size := lt_of_le_of_lt ge hi
    have start_ge : endpoint ≤ (rankedRunAt runs cut).start := by
      rcases Nat.find_spec existsBoundary with outside | h
      · exact False.elim (Nat.not_le_of_lt cut_lt outside)
      · exact h
    rcases lt_or_eq_of_le ge with lt | equal
    · exact (not_le_of_gt hr) (start_ge.trans
        ((valid.positive cut cut_lt).le.trans (valid.separated cut i lt hi)))
    · exact (not_le_of_gt hr) (equal ▸ start_ge)
  · intro h
    exact lt_of_not_ge (fun ge ↦ Nat.find_min existsBoundary h (Or.inr ge))

public theorem runPrefixCut_spec (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (endpoint : ℕ) :
    let cut := (prefixCut (fun i ↦ decide ((rankedRunAt runs i).start < endpoint)) 0 runs.size).1
    cut ≤ runs.size ∧ ∀ i < runs.size, (rankedRunAt runs i).start < endpoint ↔ i < cut := by
  obtain ⟨cut, le, spec⟩ := run_cut_exists runs valid endpoint
  have search : (prefixCut (fun i ↦ decide ((rankedRunAt runs i).start < endpoint)) 0 runs.size).1 =
        cut :=
    prefixCut_eq _ _ _ _ (Nat.zero_le _) (by simpa using le)
      (fun i _ hi ↦ by
        simp only [Nat.zero_add] at hi
        by_cases h : i < cut
        · rw [decide_eq_true ((spec i hi).mpr h), decide_eq_true h]
        · rw [decide_eq_false (fun hh ↦ h ((spec i hi).mp hh)), decide_eq_false h])
  dsimp only
  rw [search]
  exact ⟨le, spec⟩

public theorem runPrefixRank_eq_card (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (endpoint : ℕ) :
    runPrefixRank runs endpoint =
      (((Finset.range runs.size).biUnion fun i ↦
        Finset.Ico (rankedRunAt runs i).start (rankedRunAt runs i).stop).filter
          (fun i ↦ i < endpoint)).card := by
  classical
  let start (i : ℕ) := (rankedRunAt runs i).start
  let stop (i : ℕ) := (rankedRunAt runs i).stop
  let ones := (Finset.range runs.size).biUnion (fun i ↦ Finset.Ico (start i) (stop i))
  have disjoint : Set.PairwiseDisjoint (↑(Finset.range runs.size) : Set ℕ)
      (fun i ↦ Finset.Ico (start i) (stop i)) := by
    intro i hi j hj distinct
    have hi' : i < runs.size := Finset.mem_range.mp hi
    have hj' : j < runs.size := Finset.mem_range.mp hj
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨il, ir⟩ := Finset.mem_Ico.mp hx
    obtain ⟨jl, jr⟩ := Finset.mem_Ico.mp hy
    rcases lt_or_gt_of_ne distinct with h | h
    · exact (not_le_of_gt ir) ((valid.separated i j h hj').trans jl)
    · exact (not_le_of_gt jr) ((valid.separated j i h hi').trans il)
  have count : (ones.filter (fun i ↦ i < endpoint)).card =
      ∑ i ∈ Finset.range runs.size, (min (stop i) endpoint - start i) := by
    have filterEq : ones.filter (fun i ↦ i < endpoint) = ones ∩ Finset.Ico 0 endpoint := by
      ext i
      simp
    rw [filterEq, card_clipped_runs _ start stop disjoint]
    simp
  obtain ⟨cut, cut_le, cut_spec⟩ := run_cut_exists runs valid endpoint
  have search : (prefixCut (fun i ↦ decide (start i < endpoint)) 0 runs.size).1 = cut :=
    prefixCut_eq _ _ _ _ (Nat.zero_le _) (by simpa using cut_le)
      (fun i _ hi ↦ by
        simp only [Nat.zero_add] at hi
        have h := cut_spec i hi
        by_cases lt : i < cut
        · simp only [show start i < endpoint from h.mpr lt, lt, decide_true]
        · simp only [show ¬ start i < endpoint from fun ha ↦ lt (h.mp ha), lt, decide_false])
  have clipSum :
      (∑ i ∈ Finset.range runs.size, (min (stop i) endpoint - start i)) =
        ∑ i ∈ Finset.range cut, (min (stop i) endpoint - start i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono cut_le)
    intro i hi notin
    have ge : endpoint ≤ start i :=
      not_lt.mp (fun h ↦ notin (Finset.mem_range.mpr ((cut_spec i (Finset.mem_range.mp hi)).mp h)))
    exact Nat.sub_eq_zero_of_le ((min_le_right _ _).trans ge)
  change runPrefixRank runs endpoint = (ones.filter (fun i ↦ i < endpoint)).card
  rw [count, clipSum]
  unfold runPrefixRank
  rw [show (prefixCut (fun i ↦ decide ((rankedRunAt runs i).start < endpoint)) 0 runs.size).1 =
    cut from search]
  by_cases zero : cut = 0
  · simp [zero]
  · rw [ite_eq_right zero]
    dsimp only
    have cut_succ : cut - 1 + 1 = cut := by omega
    have prev_lt : cut - 1 < runs.size := by omega
    have start_lt : start (cut - 1) < endpoint :=
      (cut_spec _ prev_lt).mpr (by omega)
    conv_rhs =>
      rw [← cut_succ, Finset.sum_range_succ]
    rw [valid.cumulative _ prev_lt]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have stop_le : stop i ≤ endpoint :=
      (valid.separated i (cut - 1) (Finset.mem_range.mp hi) prev_lt).trans start_lt.le
    rw [min_eq_left stop_le]

public theorem runPrefixRank_sub_eq_card (runs : Array RankedRun) (valid : RankedRunsValid runs)
    {lo hi : ℕ} (ordered : lo ≤ hi) :
    runPrefixRank runs hi - runPrefixRank runs lo =
      (((Finset.range runs.size).biUnion fun i ↦
        Finset.Ico (rankedRunAt runs i).start (rankedRunAt runs i).stop) ∩
        Finset.Ico lo hi).card := by
  rw [runPrefixRank_eq_card runs valid, runPrefixRank_eq_card runs valid,
    card_block_eq_prefix_difference _ ordered]
  have filterEq (ones : Finset ℕ) (t : ℕ) :
      ones.filter (fun i ↦ i < t) = ones ∩ Finset.range t := by
    ext i
    simp
  simp only [filterEq]

#print axioms prefixCut_eq
#print axioms prefixCut_probes_le
#print axioms runPrefixCut_spec
#print axioms runPrefixRank_eq_card
#print axioms runPrefixRank_sub_eq_card

end BaselineAudit
