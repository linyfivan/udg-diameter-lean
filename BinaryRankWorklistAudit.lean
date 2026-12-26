module

public import BinaryRankReportLengthAudit

namespace BaselineAudit

public structure ReportFrame where
  lo : ℕ
  hi : ℕ
  height : ℕ

@[expose] public def frameReport (classify : ℕ → ℕ → Option Bool) (f : ReportFrame) :
    List (ℕ × ℕ) :=
  (binaryRankReport classify f.height f.lo f.hi).1

@[expose] public def reportFrames (classify : ℕ → ℕ → Option Bool) (frames : List ReportFrame) :
    List (ℕ × ℕ) :=
  frames.flatMap (frameReport classify)

@[expose] public def binaryRankVisits (classify : ℕ → ℕ → Option Bool) :
    ℕ → ℕ → ℕ → ℕ
  | height, lo, hi =>
    if hi ≤ lo then 1
    else match classify lo hi with
    | some _ => 1
    | none => match height with
      | 0 => 1
      | h + 1 =>
        let mid := lo + (hi - lo) / 2
        1 + binaryRankVisits classify h lo mid + binaryRankVisits classify h mid hi

@[expose] public def frameVisits (classify : ℕ → ℕ → Option Bool) (frames : List ReportFrame) : ℕ :=
  (frames.map fun f ↦ binaryRankVisits classify f.height f.lo f.hi).sum

@[expose] public def reportStep (classify : ℕ → ℕ → Option Bool) (f : ReportFrame)
    (tail : List ReportFrame) : List ReportFrame × Option (ℕ × ℕ) :=
  if f.hi ≤ f.lo then (tail, none)
  else match classify f.lo f.hi with
  | some true => (tail, some (f.lo, f.hi))
  | some false => (tail, none)
  | none => match f.height with
    | 0 => (tail, none)
    | g + 1 =>
      let mid := f.lo + (f.hi - f.lo) / 2
      (⟨f.lo, mid, g⟩ :: ⟨mid, f.hi, g⟩ :: tail, none)

public theorem reportStep_output (classify : ℕ → ℕ → Option Bool) (f : ReportFrame)
    (tail : List ReportFrame) :
    reportFrames classify (f :: tail) =
      (reportStep classify f tail).2.toList ++ reportFrames classify (reportStep classify f tail).1 := by
  rcases f with ⟨lo, hi, height⟩
  simp only [reportFrames, List.flatMap_cons, frameReport]
  rw [binaryRankReport.eq_def]
  by_cases empty : hi ≤ lo
  · simp [reportStep, empty]
  cases tag : classify lo hi with
  | some full =>
    cases full <;> simp [reportStep, empty, tag]
  | none =>
    cases height with
    | zero => simp [reportStep, empty, tag]
    | succ g =>
      simp [reportStep, frameReport, empty, tag]

public theorem reportStep_visits (classify : ℕ → ℕ → Option Bool) (f : ReportFrame)
    (tail : List ReportFrame) :
    frameVisits classify (f :: tail) = 1 + frameVisits classify (reportStep classify f tail).1 := by
  rcases f with ⟨lo, hi, height⟩
  simp only [frameVisits, List.map_cons, List.sum_cons]
  rw [binaryRankVisits.eq_def]
  by_cases empty : hi ≤ lo
  · simp [reportStep, empty]
  cases tag : classify lo hi with
  | some full =>
    cases full <;> simp [reportStep, empty, tag]
  | none =>
    cases height with
    | zero => simp [reportStep, empty, tag]
    | succ g =>
      simp only [reportStep, empty, tag, ite_false,
        List.map_cons, List.sum_cons]
      omega

public theorem binaryRankVisits_le (classify : ℕ → ℕ → Option Bool) (height lo hi : ℕ) :
    binaryRankVisits classify height lo hi ≤ 2 * (binaryRankReport classify height lo hi).2 + 1 := by
  induction height generalizing lo hi with
  | zero =>
    by_cases empty : hi ≤ lo
    · simp [binaryRankVisits, empty]
    cases tag : classify lo hi <;> simp [binaryRankVisits, binaryRankReport, empty, tag]
  | succ g ih =>
    by_cases empty : hi ≤ lo
    · simp [binaryRankVisits, empty]
    cases tag : classify lo hi with
    | some full => simp [binaryRankVisits, binaryRankReport, empty, tag]
    | none =>
      have left := ih lo (lo + (hi - lo) / 2)
      have right := ih (lo + (hi - lo) / 2) hi
      simp only [binaryRankVisits, binaryRankReport, empty, tag, ite_false]
      omega

@[expose] public def FramesFit (H : ℕ) : List ReportFrame → Prop
  | [] => True
  | f :: tail => tail.length + f.height ≤ H ∧ FramesFit H tail

public theorem FramesFit.length_le {H : ℕ} {frames : List ReportFrame}
    (fit : FramesFit H frames) : frames.length ≤ H + 1 := by
  cases frames with
  | nil => simp
  | cons f tail => simp only [FramesFit] at fit; simp only [List.length_cons]; omega

public theorem reportStep_fit {H : ℕ} (classify : ℕ → ℕ → Option Bool) (f : ReportFrame)
    (tail : List ReportFrame) (fit : FramesFit H (f :: tail)) :
    FramesFit H (reportStep classify f tail).1 := by
  rcases f with ⟨lo, hi, height⟩
  simp only [FramesFit] at fit
  by_cases empty : hi ≤ lo
  · simpa [reportStep, empty] using fit.2
  cases tag : classify lo hi with
  | some full => cases full <;> simpa [reportStep, empty, tag] using fit.2
  | none =>
    cases height with
    | zero => simpa [reportStep, empty, tag] using fit.2
    | succ g =>
      simp only [reportStep, empty, tag, ite_false, FramesFit, List.length_cons]
      exact ⟨by omega, by omega, fit.2⟩

@[expose] public def FramesWithin (bound : ℕ) (frames : List ReportFrame) : Prop :=
  ∀ f ∈ frames, f.lo ≤ bound ∧ f.hi ≤ bound

public theorem reportStep_within {bound : ℕ} (classify : ℕ → ℕ → Option Bool) (f : ReportFrame)
    (tail : List ReportFrame) (inside : FramesWithin bound (f :: tail)) :
    FramesWithin bound (reportStep classify f tail).1 := by
  have head := inside f (by simp)
  have rest : FramesWithin bound tail := fun g hg ↦ inside g (by simp [hg])
  rcases f with ⟨lo, hi, height⟩
  by_cases empty : hi ≤ lo
  · simpa [reportStep, empty] using rest
  cases tag : classify lo hi with
  | some full => cases full <;> simpa [reportStep, empty, tag] using rest
  | none =>
    cases height with
    | zero => simpa [reportStep, empty, tag] using rest
    | succ g =>
      simp only [reportStep, empty, tag, ite_false]
      intro e he
      simp only [List.mem_cons] at he
      dsimp only at head
      rcases he with rfl | rfl | he
      · exact ⟨head.1, by dsimp only; omega⟩
      · exact ⟨by dsimp only; omega, head.2⟩
      · exact rest e he

#print axioms reportStep_output
#print axioms reportStep_visits
#print axioms binaryRankVisits_le
#print axioms FramesFit.length_le
#print axioms reportStep_fit
#print axioms reportStep_within

end BaselineAudit
