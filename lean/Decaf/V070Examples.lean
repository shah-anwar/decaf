/-
  Decaf/V070Examples.lean
  Concrete non-vacuity witnesses for DeCAF v0.7.0:
    1. KCl hemolysis dormant-and-revive & mid-timeline rank backfill (3.8 -> 3.1 -> 6.4)
    2. Blood Glucose MISSING gap isolation (requireComplete = false vs true)
    3. Open Inquiry confirmation / refutation refinement
-/

import Decaf.InquiryRefinement
import Decaf.SupersedeDung

namespace Decaf.V070Examples

/-- KCl Record with 3 ranked readings (50: 3.8, 100: 3.1, 150: 6.4) and 2 supersede bars (75, 125). -/
def kclRecord : RecordSpec 3 2 where
  entries := fun
    | ⟨0, _⟩ => { rank := 50, isMissing := false }   -- 3.8 mmol/L
    | ⟨1, _⟩ => { rank := 100, isMissing := false }  -- 3.1 mmol/L (triggers KCl)
    | ⟨2, _⟩ => { rank := 150, isMissing := false }  -- 6.4 mmol/L (hemolyzed!)
  bars := fun
    | ⟨0, _⟩ => { rank := 75 }
    | ⟨1, _⟩ => { rank := 125 }
  disjointRanks := by decide

/-- Classifier for K < 3.5 mmol/L: only entry 1 (3.1) satisfies it. -/
def kLowPhi : Fin 3 → Label
  | ⟨0, _⟩ => .out
  | ⟨1, _⟩ => .in_
  | ⟨2, _⟩ => .out

/-- Before catching hemolysis (all 3 entries IN, both bars IN): rg_k_low = OUT! -/
theorem kcl_before_hemolysis_attack :
    kclRecord.activeGateLabel .all (fun _ => .in_) (fun _ => .in_) kLowPhi = .out := by
  decide

/-- After attacking hemolyzed 6.4 (entry 2 = OUT): bar 1 goes dormant,
    3.1 wakes back up automatically, and rg_k_low flips to IN! -/
theorem kcl_after_hemolysis_attack_dormant_revive :
    kclRecord.activeGateLabel .all
      (fun | ⟨0, _⟩ => .in_ | ⟨1, _⟩ => .in_ | ⟨2, _⟩ => .out)
      (fun _ => .in_)
      kLowPhi = .in_ := by
  decide

/-- Blood Glucose Record with 2 normal readings (110, 140) and 1 live MISSING gap at rank 200. -/
def bgRecord : RecordSpec 3 1 where
  entries := fun
    | ⟨0, _⟩ => { rank := 100, isMissing := false }  -- 110 mg/dL
    | ⟨1, _⟩ => { rank := 200, isMissing := true }   -- MISSING 02:00 AM
    | ⟨2, _⟩ => { rank := 300, isMissing := false }  -- 140 mg/dL
  bars := fun _ => { rank := 250 }
  disjointRanks := by decide

def bgUnder180 : Fin 3 → Label := fun _ => .in_

/-- Active and gap-tolerant History ignore MISSING (IN), while strict History pauses (UNDEC)! -/
theorem bg_missing_isolation :
    bgRecord.activeGateLabel .all (fun _ => .in_) (fun _ => .in_) bgUnder180 = .in_ ∧
    bgRecord.historyGateLabel .all false (fun _ => .in_) bgUnder180 = .in_ ∧
    bgRecord.historyGateLabel .all true (fun _ => .in_) bgUnder180 = .undec := by
  decide

/-- Attacking MISSING as irrelevant (entry 1 = OUT) restores strict History to IN! -/
theorem bg_missing_attacked_restores_strict :
    bgRecord.historyGateLabel .all true
      (fun | ⟨0, _⟩ => .in_ | ⟨1, _⟩ => .out | ⟨2, _⟩ => .in_)
      bgUnder180 = .in_ := by
  decide

end Decaf.V070Examples
